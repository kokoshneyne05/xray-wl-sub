#!/usr/bin/env python3
"""
Xray whitelist subscription tester.

Fetches public key lists, dedupes them, runs each key through xray-core
(the core used by Happ) with a local SOCKS inbound and checks:
  - real connectivity (HTTPS 204 through the proxy)
  - latency (median of several HTTPS requests through the proxy)
  - download speed (Cloudflare speed test)
Then writes the top-N keys as a Happ-compatible subscription.

NOTE: the machine running this is not in Russia, so it can verify that a key
works, its latency and speed, but NOT that it passes a mobile whitelist.
Whitelist-labelled keys are detected heuristically and ranked first.
"""
import argparse, base64, concurrent.futures as cf, datetime as dt, ipaddress
import json, os, re, shutil, socket, statistics, subprocess, sys, tempfile, threading
import time, urllib.parse, urllib.request

SOURCES = [
    # name, url, repo (for freshness), whitelist-oriented source?
    ("zieng2/wl universal", "https://raw.githubusercontent.com/zieng2/wl/main/vless_universal.txt", "zieng2/wl", True),
    ("zieng2/wl lite", "https://raw.githubusercontent.com/zieng2/wl/main/vless_lite.txt", "zieng2/wl", True),
    ("igareck white lists mobile", "https://raw.githubusercontent.com/igareck/vpn-configs-for-russia/main/Vless-Reality-White-Lists-Rus-Mobile.txt", "igareck/vpn-configs-for-russia", True),
    ("hussaroff lte-universal-checked", "https://raw.githubusercontent.com/hussaroff/lte-universal-checked/main/whitelist.txt", "hussaroff/lte-universal-checked", True),
    ("qubertuwu/whitelist", "https://raw.githubusercontent.com/qubertuwu/whitelist/main/list.txt", "qubertuwu/whitelist", True),
    ("ChaiVPN white", "https://raw.githubusercontent.com/OlenniyPenis/ChaiVPN/main/sub-white.txt", "OlenniyPenis/ChaiVPN", True),
    ("coloramamoe whitelist-vless", "https://raw.githubusercontent.com/coloramamoe/vless-parser/main/githubmirror/whitelist-vless.txt", "coloramamoe/vless-parser", True),
    ("coloramamoe ru-sni-best", "https://raw.githubusercontent.com/coloramamoe/vless-parser/main/githubmirror/ru-sni-best-vless.txt", "coloramamoe/vless-parser", True),
    ("Sabkivpnfree", "https://raw.githubusercontent.com/kilib1k/Sabkivpnfree/main/subscription.txt", "kilib1k/Sabkivpnfree", True),
]

SUPPORTED = ("vless", "vmess", "trojan", "ss")

# Domains commonly present in Russian mobile whitelists (heuristic only).
WL_DOMAIN_SUFFIXES = [
    "vk.com", "vk.ru", "vk.me", "userapi.com", "vkuservideo.net", "yandex.ru", "yandex.net", "ya.ru",
    "yastatic.net", "dzen.ru", "ozon.ru", "ozone.ru", "wildberries.ru", "wb.ru", "gosuslugi.ru",
    "sberbank.ru", "sber.ru", "mail.ru", "ok.ru", "avito.ru", "rutube.ru", "mos.ru", "nalog.gov.ru",
    "nalog.ru", "mts.ru", "megafon.ru", "beeline.ru", "tele2.ru", "t2.ru", "max.ru", "rbc.ru",
    "kinopoisk.ru", "tbank.ru", "tinkoff.ru", "alfabank.ru", "vtb.ru", "2gis.ru", "hh.ru", "lenta.ru",
    "ria.ru", "gazprombank.ru", "pochta.ru", "x5.ru", "magnit.ru", "samokat.ru", "ivi.ru", "rambler.ru",
]
WL_LABEL_RE = re.compile(r"(\bwl\b|white|бел\w*\s*спис|\bбс\b|cidr|whitelist|обход)", re.I)

_port_lock = threading.Lock()
_next_port = [21000]


def log(*a):
    print(*a, file=sys.stderr, flush=True)


def fetch(url, timeout=30):
    req = urllib.request.Request(url, headers={"User-Agent": "xray-wl-sub/1.0"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        return r.read().decode("utf-8", "ignore")


def decode_sub(text):
    if "://" in text:
        return text
    t = re.sub(r"\s+", "", text)
    try:
        return b64decode(t).decode("utf-8", "ignore")
    except Exception:
        return text


def b64decode(s):
    s = s.strip().replace("-", "+").replace("_", "/")
    s += "=" * (-len(s) % 4)
    return base64.b64decode(s)


def extract_links(text):
    out = []
    for line in decode_sub(text).splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        for tok in re.split(r"\s+", line):
            if re.match(r"^[a-z0-9]+://", tok, re.I):
                out.append(tok)
    return out


def split_hostport(hp):
    hp = hp.strip()
    if hp.startswith("["):
        h, _, p = hp[1:].partition("]")
        return h, int(p.lstrip(":"))
    h, _, p = hp.rpartition(":")
    return h, int(p)


def q(params, *names, default=""):
    for n in names:
        if n in params and params[n] != "":
            return params[n]
    return default


def parse_uri(uri):
    """Return dict with normalized fields or None if unsupported/invalid."""
    scheme = uri.split("://", 1)[0].lower()
    if scheme not in SUPPORTED:
        return None
    body, _, frag = uri.partition("#")
    remark = urllib.parse.unquote(frag) if frag else ""
    try:
        if scheme == "vmess":
            d = json.loads(b64decode(body[8:]).decode("utf-8", "ignore"))
            p = {
                "proto": "vmess", "host": str(d.get("add", "")).strip(), "port": int(d.get("port")),
                "id": str(d.get("id", "")), "aid": int(d.get("aid") or 0), "scy": d.get("scy") or "auto",
                "net": (d.get("net") or "tcp").lower(), "type": d.get("type") or "none",
                "host_hdr": d.get("host") or "", "path": d.get("path") or "",
                "security": (d.get("tls") or "none").lower() or "none", "sni": d.get("sni") or "",
                "alpn": d.get("alpn") or "", "fp": d.get("fp") or "",
            }
            remark = remark or d.get("ps", "")
        elif scheme == "ss":
            rest = body[5:]
            main = rest.split("?", 1)[0]
            query = rest.split("?", 1)[1] if "?" in rest else ""
            if "@" in main:
                userinfo, hp = main.rsplit("@", 1)
                try:
                    userinfo = b64decode(urllib.parse.unquote(userinfo)).decode()
                except Exception:
                    userinfo = urllib.parse.unquote(userinfo)
            else:
                dec = b64decode(main).decode()
                userinfo, hp = dec.rsplit("@", 1)
            method, _, password = userinfo.partition(":")
            host, port = split_hostport(hp)
            params = dict(urllib.parse.parse_qsl(query))
            p = {"proto": "ss", "host": host, "port": port, "method": method, "password": password,
                 "plugin": params.get("plugin", ""), "net": "tcp", "security": "none", "sni": ""}
            if p["plugin"]:
                return None  # plugins (obfs, v2ray-plugin) not handled
        else:
            u = urllib.parse.urlsplit(body)
            params = dict(urllib.parse.parse_qsl(u.query, keep_blank_values=True))
            host = u.hostname or ""
            port = u.port
            cred = urllib.parse.unquote(u.username or "")
            p = {
                "proto": scheme, "host": host, "port": port, "id": cred,
                "net": q(params, "type", default="tcp").lower(),
                "security": q(params, "security", default="none").lower(),
                "sni": q(params, "sni", "peer", "serverName"),
                "fp": q(params, "fp"), "alpn": q(params, "alpn"),
                "flow": q(params, "flow"), "encryption": q(params, "encryption", default="none"),
                "pbk": q(params, "pbk"), "sid": q(params, "sid"), "spx": q(params, "spx"),
                "host_hdr": q(params, "host"), "path": q(params, "path"),
                "serviceName": q(params, "serviceName"), "mode": q(params, "mode"),
                "headerType": q(params, "headerType", default="none"),
                "seed": q(params, "seed"), "extra": q(params, "extra"),
                "authority": q(params, "authority"),
                "allowInsecure": q(params, "allowInsecure", "insecure"),
                "packetEncoding": q(params, "packetEncoding"),
            }
            if scheme == "trojan" and p["security"] == "none" and "security" not in params:
                p["security"] = "tls"
    except Exception:
        return None
    if not p.get("host") or not p.get("port") or p["host"] in ("0.0.0.0", "127.0.0.1", "localhost"):
        return None
    if p["proto"] in ("vless", "vmess") and not re.fullmatch(r"[0-9a-fA-F-]{32,36}", p.get("id", "")):
        return None
    if p.get("net") in ("raw", "", "none"):
        p["net"] = "tcp"
    if p.get("security") in ("", None):
        p["security"] = "none"
    p["remark"] = remark
    p["uri"] = uri
    return p


def stream_settings(p):
    net = p.get("net", "tcp")
    ss = {"network": net}
    if net == "tcp":
        if p.get("headerType") == "http":
            hosts = [h for h in (p.get("host_hdr") or "").split(",") if h]
            ss["tcpSettings"] = {"header": {"type": "http", "request": {
                "path": [x for x in (p.get("path") or "/").split(",")] or ["/"],
                "headers": {"Host": hosts} if hosts else {}}}}
    elif net == "ws":
        w = {"path": p.get("path") or "/"}
        if p.get("host_hdr"):
            w["host"] = p["host_hdr"]
        ss["wsSettings"] = w
    elif net == "grpc":
        g = {"serviceName": p.get("serviceName") or p.get("path") or ""}
        if p.get("mode") in ("multi", "gun"):
            g["multiMode"] = p["mode"] == "multi"
        if p.get("authority"):
            g["authority"] = p["authority"]
        ss["grpcSettings"] = g
    elif net in ("xhttp", "splithttp"):
        ss["network"] = "xhttp"
        x = {}
        if p.get("path"):
            x["path"] = p["path"]
        if p.get("host_hdr"):
            x["host"] = p["host_hdr"]
        if p.get("mode"):
            x["mode"] = p["mode"]
        if p.get("extra"):
            try:
                x["extra"] = json.loads(p["extra"])
            except Exception:
                pass
        ss["xhttpSettings"] = x
    elif net in ("httpupgrade",):
        h = {"path": p.get("path") or "/"}
        if p.get("host_hdr"):
            h["host"] = p["host_hdr"]
        ss["httpupgradeSettings"] = h
    elif net in ("h2", "http"):
        ss["network"] = "h2"
        h = {"path": p.get("path") or "/"}
        if p.get("host_hdr"):
            h["host"] = [x for x in p["host_hdr"].split(",") if x]
        ss["httpSettings"] = h
    elif net == "kcp":
        k = {"header": {"type": p.get("headerType") or "none"}}
        if p.get("seed"):
            k["seed"] = p["seed"]
        ss["kcpSettings"] = k
    else:
        raise ValueError("unsupported transport " + net)

    sec = p.get("security", "none")
    sni = p.get("sni") or p.get("host_hdr") or p["host"]
    insecure = str(p.get("allowInsecure", "")).lower() in ("1", "true")
    if sec == "tls":
        t = {"serverName": sni}
        if p.get("fp"):
            t["fingerprint"] = p["fp"]
        if p.get("alpn"):
            t["alpn"] = [a for a in p["alpn"].split(",") if a]
        if insecure:
            t["allowInsecure"] = True
        ss["security"] = "tls"
        ss["tlsSettings"] = t
    elif sec == "reality":
        r = {"serverName": p.get("sni") or "", "publicKey": p.get("pbk", ""),
             "shortId": p.get("sid", ""), "fingerprint": p.get("fp") or "chrome"}
        if p.get("spx"):
            r["spiderX"] = p["spx"]
        ss["security"] = "reality"
        ss["realitySettings"] = r
    else:
        ss["security"] = "none"
    return ss


def build_config(p, socks_port):
    proto = p["proto"]
    if proto == "vless":
        st = {"address": p["host"], "port": p["port"], "id": p["id"], "encryption": p.get("encryption") or "none"}
        if p.get("flow"):
            st["flow"] = p["flow"]
        out = {"protocol": "vless", "settings": st}
    elif proto == "vmess":
        out = {"protocol": "vmess", "settings": {"address": p["host"], "port": p["port"], "id": p["id"],
                                                 "security": p.get("scy") or "auto"}}
    elif proto == "trojan":
        out = {"protocol": "trojan", "settings": {"address": p["host"], "port": p["port"], "password": p["id"]}}
    elif proto == "ss":
        out = {"protocol": "shadowsocks", "settings": {"address": p["host"], "port": p["port"],
                                                      "method": p["method"], "password": p["password"]}}
    else:
        raise ValueError(proto)
    if proto != "ss" or p.get("net") != "tcp" or p.get("security") != "none":
        out["streamSettings"] = stream_settings(p)
    out["tag"] = "proxy"
    return {
        "log": {"loglevel": "warning"},
        "inbounds": [{"listen": "127.0.0.1", "port": socks_port, "protocol": "socks",
                      "settings": {"udp": False, "auth": "noauth"}}],
        "outbounds": [out, {"protocol": "freedom", "tag": "direct"}],
    }


def dedupe_key(p):
    keys = ["proto", "host", "port", "id", "password", "method", "net", "security", "sni", "path",
            "serviceName", "pbk", "sid", "flow", "host_hdr", "mode"]
    return tuple(str(p.get(k, "")).lower() if k == "host" else str(p.get(k, "")) for k in keys)


def is_wl_domain(sni):
    s = (sni or "").lower().strip(".")
    return any(s == d or s.endswith("." + d) for d in WL_DOMAIN_SUFFIXES)


_geo_cache = {}
_geo_lock = threading.Lock()


def resolve(host):
    try:
        return socket.gethostbyname(host)
    except Exception:
        return None


def geo_country(ip):
    if not ip:
        return ""
    with _geo_lock:
        if ip in _geo_cache:
            return _geo_cache[ip]
    cc = ""
    try:
        cc = json.loads(fetch(f"https://api.country.is/{ip}", timeout=10)).get("country", "") or ""
    except Exception:
        try:
            cc = json.loads(fetch(f"http://ip-api.com/json/{ip}?fields=countryCode", timeout=10)).get("countryCode", "") or ""
        except Exception:
            cc = ""
    with _geo_lock:
        _geo_cache[ip] = cc
    return cc


def tcp_alive(host, port, timeout=3.0):
    try:
        with socket.create_connection((host, port), timeout=timeout):
            return True
    except Exception:
        return False


def alloc_port():
    with _port_lock:
        for _ in range(5000):
            port = _next_port[0]
            _next_port[0] = 21000 + (_next_port[0] - 21000 + 1) % 20000
            with socket.socket() as s:
                try:
                    s.bind(("127.0.0.1", port))
                    return port
                except OSError:
                    continue
    raise RuntimeError("no free port")


def curl_through(port, url, timeout, extra=None):
    cmd = ["curl", "-sS", "-o", "/dev/null", "--socks5-hostname", f"127.0.0.1:{port}",
           "--max-time", str(timeout), "-w", "%{http_code} %{time_total} %{size_download} %{speed_download}", url]
    if extra:
        cmd[1:1] = extra
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout + 5)
        parts = r.stdout.split()
        if len(parts) == 4:
            return int(parts[0]), float(parts[1]), int(float(parts[2])), float(parts[3])
    except Exception:
        pass
    return 0, 0.0, 0, 0.0


def test_key(p, xray, args):
    res = {"ok": False, "latency_ms": None, "speed_mbps": None, "error": ""}
    if not tcp_alive(p["host"], p["port"], args.tcp_timeout):
        res["error"] = "tcp unreachable"
        return res
    port = alloc_port()
    tmp = tempfile.mkdtemp(prefix="xr_")
    cfg = os.path.join(tmp, "c.json")
    proc = None
    try:
        with open(cfg, "w") as f:
            json.dump(build_config(p, port), f)
        proc = subprocess.Popen([xray, "run", "-c", cfg], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
        deadline = time.time() + 5
        while time.time() < deadline:
            if proc.poll() is not None:
                res["error"] = "xray failed: " + proc.stderr.read().decode("utf-8", "ignore")[-200:]
                return res
            try:
                with socket.create_connection(("127.0.0.1", port), timeout=0.3):
                    break
            except OSError:
                time.sleep(0.1)
        # connectivity
        ok = False
        for url in ("https://www.gstatic.com/generate_204", "https://cp.cloudflare.com/generate_204"):
            code, t, _, _ = curl_through(port, url, args.conn_timeout)
            if code in (204, 200):
                ok = True
                break
        if not ok:
            res["error"] = "no connectivity"
            return res
        # latency
        lat = []
        for i in range(args.latency_samples):
            url = "https://www.gstatic.com/generate_204" if i % 2 == 0 else "https://cp.cloudflare.com/generate_204"
            code, t, _, _ = curl_through(port, url, args.conn_timeout)
            if code in (204, 200):
                lat.append(t * 1000)
        if not lat:
            res["error"] = "unstable"
            return res
        res["latency_ms"] = round(statistics.median(lat), 1)
        res["latency_ok_samples"] = len(lat)
        # speed
        code, t, size, spd = curl_through(port, f"https://speed.cloudflare.com/__down?bytes={args.speed_bytes}",
                                          args.speed_timeout)
        if size > 0 and t > 0:
            res["speed_mbps"] = round(size * 8 / t / 1e6, 2)
            res["speed_bytes"] = size
        else:
            res["speed_mbps"] = 0.0
        res["ok"] = True
        return res
    except Exception as e:
        res["error"] = f"{type(e).__name__}: {e}"[:200]
        return res
    finally:
        if proc and proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(3)
            except Exception:
                proc.kill()
        shutil.rmtree(tmp, ignore_errors=True)


def repo_freshness(repo):
    try:
        d = json.loads(fetch(f"https://api.github.com/repos/{repo}/commits?per_page=1", timeout=20))
        return d[0]["commit"]["committer"]["date"]
    except Exception:
        return ""


def score(r):
    lat = r["latency_ms"] or 9999
    spd = r["speed_mbps"] or 0
    lat_s = 100.0 / (1.0 + lat / 300.0)          # 100 at 0 ms, 50 at 300 ms
    spd_s = min(spd, 100.0)                        # Mbps, capped
    stab = 10.0 * r.get("latency_ok_samples", 0) / max(1, r.get("latency_samples", 1))
    return round(0.5 * lat_s + 0.4 * spd_s + stab, 2)


def subnet_key(p, bits=24):
    ip = p.get("ip") or resolve(p["host"]) or p["host"]
    try:
        a = ipaddress.ip_address(ip)
        if a.version == 4:
            return str(ipaddress.ip_network(f"{ip}/{bits}", strict=False))
        return str(ipaddress.ip_network(f"{ip}/48", strict=False))
    except ValueError:
        return p["host"].lower()


def cred_of(p):
    return p.get("id") or p.get("password") or ""


def diversify(ranked, limit, max_host=1, max_subnet=2, max_cred=3, fill=True):
    """Greedy pick in rank order with caps per host, /24 subnet and credential (UUID/password).
    If fill=True and caps leave fewer than limit, remaining slots are filled by rank."""
    chosen, skipped = [], []
    ch, cs, cc = {}, {}, {}
    for p in ranked:
        h, sn, c = p["host"].lower(), subnet_key(p), cred_of(p)
        if ch.get(h, 0) < max_host and cs.get(sn, 0) < max_subnet and (not c or cc.get(c, 0) < max_cred):
            chosen.append(p)
            ch[h] = ch.get(h, 0) + 1
            cs[sn] = cs.get(sn, 0) + 1
            cc[c] = cc.get(c, 0) + 1
            if len(chosen) >= limit:
                return chosen
        else:
            skipped.append(p)
    if fill:
        for p in skipped:
            if len(chosen) >= limit:
                break
            chosen.append(p)
    return chosen


def is_stable(p, r2, args):
    """Second round must pass, be fast enough, and latency must not blow up."""
    if not r2.get("ok"):
        return False, "round2 failed: " + r2.get("error", "")
    if (p.get("speed_mbps") or 0) < args.min_speed or (r2.get("speed_mbps") or 0) < args.min_speed:
        return False, "too slow"
    if r2.get("latency_ok_samples", 0) < max(2, args.latency_samples - 1):
        return False, "unstable in round2"
    l1, l2 = p["latency_ms"], r2["latency_ms"]
    if l2 > max(l1 * 3.0, l1 + 1000.0) or l2 > args.max_latency:
        return False, "latency unstable"
    return True, ""


def rename(uri, label):
    return uri.split("#", 1)[0] + "#" + urllib.parse.quote(label, safe="")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--xray", default=os.environ.get("XRAY_BIN", "xray"))
    ap.add_argument("--out", default=".")
    ap.add_argument("--top", type=int, default=20)
    ap.add_argument("--workers", type=int, default=12)
    ap.add_argument("--tcp-timeout", type=float, default=3)
    ap.add_argument("--conn-timeout", type=float, default=8)
    ap.add_argument("--latency-samples", type=int, default=3)
    ap.add_argument("--speed-bytes", type=int, default=5_000_000)
    ap.add_argument("--speed-timeout", type=float, default=12)
    ap.add_argument("--max-keys", type=int, default=0, help="limit keys tested (0 = all)")
    ap.add_argument("--no-geo", action="store_true")
    ap.add_argument("--wl-only", action="store_true", help="publish only whitelist-labelled keys")
    ap.add_argument("--retest", type=int, default=60, help="how many top candidates to re-test before publishing")
    ap.add_argument("--min-speed", type=float, default=1.0, help="minimum download speed in Mbps in both rounds")
    ap.add_argument("--max-latency", type=float, default=3000.0, help="maximum median latency in ms")
    ap.add_argument("--max-per-cred", type=int, default=3, help="max keys with the same UUID/password in the top")
    ap.add_argument("--max-per-subnet", type=int, default=2, help="max keys from the same /24 in the top")
    args = ap.parse_args()

    xray = shutil.which(args.xray) or args.xray
    ver = subprocess.run([xray, "version"], capture_output=True, text=True).stdout.splitlines()[0]
    log(ver)

    keys = {}
    sources_report = []
    for name, url, repo, wl_src in SOURCES:
        info = {"name": name, "url": url, "repo": f"https://github.com/{repo}", "last_commit_utc": repo_freshness(repo)}
        try:
            links = extract_links(fetch(url))
        except Exception as e:
            info["error"] = str(e)
            sources_report.append(info)
            continue
        parsed = 0
        for l in links:
            p = parse_uri(l)
            if not p:
                continue
            parsed += 1
            k = dedupe_key(p)
            if k in keys:
                keys[k]["sources"].add(name)
                keys[k]["wl_source"] = keys[k]["wl_source"] or wl_src
            else:
                p["sources"] = {name}
                p["wl_source"] = wl_src
                keys[k] = p
        info.update({"links_total": len(links), "supported_parsed": parsed})
        sources_report.append(info)
        log(f"{name}: {len(links)} links, {parsed} supported")

    allk = list(keys.values())
    log(f"unique supported keys: {len(allk)}")
    if args.max_keys:
        allk = allk[: args.max_keys]

    t0 = time.time()
    results = []
    with cf.ThreadPoolExecutor(args.workers) as ex:
        futs = {ex.submit(test_key, p, xray, args): p for p in allk}
        done = 0
        for f in cf.as_completed(futs):
            p = futs[f]
            r = f.result()
            r["latency_samples"] = args.latency_samples
            p.update(r)
            results.append(p)
            done += 1
            if done % 50 == 0:
                log(f"tested {done}/{len(allk)}, working {sum(1 for x in results if x['ok'])}, {time.time()-t0:.0f}s")

    working = [p for p in results if p["ok"]]
    # geo for working keys (entry IP country) - heuristic whitelist signal
    if not args.no_geo:
        for p in working:
            p["ip"] = resolve(p["host"])
            p["country"] = geo_country(p["ip"])
            time.sleep(0.2)
    for p in results:
        p["wl_sni"] = is_wl_domain(p.get("sni"))
        p["wl_label"] = bool(WL_LABEL_RE.search(p.get("remark", "")))
        p["ru_entry"] = p.get("country") == "RU"
        p["wl"] = p["wl_sni"] or p["ru_entry"] or p["wl_label"]
        if p["ok"]:
            p["score"] = score(p)

    for s in sources_report:
        ks = [p for p in results if s["name"] in p["sources"]]
        s["unique_keys"] = len(ks)
        s["working"] = sum(1 for p in ks if p["ok"])
        s["working_wl"] = sum(1 for p in ks if p["ok"] and p["wl"])

    wl_working = [p for p in working if p["wl"]]

    # quality gate after round 1
    good = [p for p in working if (p.get("speed_mbps") or 0) >= args.min_speed
            and (p.get("latency_ms") or 9999) <= args.max_latency
            and p.get("latency_ok_samples", 0) >= max(2, args.latency_samples - 1)]
    for p in good:
        if "ip" not in p:
            p["ip"] = resolve(p["host"])
    ranked = sorted(good, key=lambda p: (not p["wl"], -p["score"]))
    if args.wl_only:
        ranked = [p for p in ranked if p["wl"]]

    # candidate pool for round 2: diversified, WL first, then best non-WL as fallback
    wl_ranked = [p for p in ranked if p["wl"]]
    nonwl_ranked = [p for p in ranked if not p["wl"]]
    n_wl = max(args.retest - args.top, int(args.retest * 0.7))
    cands = diversify(wl_ranked, n_wl, max_host=2, max_subnet=4, max_cred=6)
    rest = [p for p in wl_ranked if p not in cands] + nonwl_ranked
    for p in diversify(rest, args.retest - len(cands), max_host=2, max_subnet=4, max_cred=6):
        if len(cands) >= args.retest:
            break
        cands.append(p)
    log(f"round 1: working {len(working)}, good {len(good)}; re-testing {len(cands)} candidates")

    with cf.ThreadPoolExecutor(args.workers) as ex:
        r2s = list(ex.map(lambda p: test_key(p, xray, args), cands))
    survivors = []
    retest_log = []
    for p, r2 in zip(cands, r2s):
        ok2, why = is_stable(p, r2, args)
        p["round2"] = {k: r2.get(k) for k in ("ok", "latency_ms", "speed_mbps", "latency_ok_samples", "error")}
        p["round2_pass"] = ok2
        retest_log.append({"host": p["host"], "port": p["port"], "pass": ok2, "reason": why,
                           "r1_latency": p["latency_ms"], "r2_latency": r2.get("latency_ms"),
                           "r1_speed": p["speed_mbps"], "r2_speed": r2.get("speed_mbps")})
        if ok2:
            p["latency_ms"] = round((p["latency_ms"] + r2["latency_ms"]) / 2, 1)
            p["speed_mbps"] = round(min(p["speed_mbps"], r2["speed_mbps"]), 2)
            p["score"] = score(p)
            survivors.append(p)
    log(f"round 2: {len(survivors)}/{len(cands)} passed both rounds")

    surv = sorted(survivors, key=lambda p: (not p["wl"], -p["score"]))
    wl_surv = [p for p in surv if p["wl"]]
    if args.wl_only or len(wl_surv) >= args.top:
        pool = wl_surv
    else:
        pool = surv
    # strict diversity: never the same host twice; at most max_per_subnet per /24 and
    # max_per_cred keys sharing one UUID/password. WL survivors first, then the best
    # non-WL survivors that passed both rounds fill the remaining slots.
    def pick(cands_in, chosen, max_subnet, max_cred):
        ch = {p["host"].lower() for p in chosen}
        cs, cc = {}, {}
        for p in chosen:
            cs[subnet_key(p)] = cs.get(subnet_key(p), 0) + 1
            cc[cred_of(p)] = cc.get(cred_of(p), 0) + 1
        for p in cands_in:
            if len(chosen) >= args.top:
                break
            if p in chosen:
                continue
            h, sn, c = p["host"].lower(), subnet_key(p), cred_of(p)
            if h in ch or cs.get(sn, 0) >= max_subnet or (c and cc.get(c, 0) >= max_cred):
                continue
            chosen.append(p)
            ch.add(h)
            cs[sn] = cs.get(sn, 0) + 1
            cc[c] = cc.get(c, 0) + 1
        return chosen

    order = wl_surv if args.wl_only else wl_surv + [p for p in surv if not p["wl"]]
    top = pick(order, [], args.max_per_subnet, args.max_per_cred)
    if len(top) < args.top:  # slightly relax subnet/credential caps, never the host cap
        top = pick(order, top, args.max_per_subnet + 1, args.max_per_cred + 1)

    top.sort(key=lambda p: (not p["wl"], -p["score"]))

    os.makedirs(args.out, exist_ok=True)
    now = dt.datetime.now(dt.timezone.utc)
    lines = []
    for i, p in enumerate(top, 1):
        tag = "WL " if p["wl"] else ""
        cc = p.get("country") or ""
        label = f"{i:02d} | {tag}{p['proto'].upper()} {cc} | {p['latency_ms']:.0f}ms | {p['speed_mbps']:.1f}Mbps"
        lines.append(rename(p["uri"], label))
    header = [
        "#profile-title: WL Top-20 (auto-tested)",
        "#profile-update-interval: 6",
        f"# updated: {now.strftime('%Y-%m-%d %H:%M')} UTC",
        f"# tested: {len(results)} unique keys, working: {len(working)}, working WL-labelled: {len(wl_working)}",
        f"# re-tested before publish: {len(cands)} candidates, {len(survivors)} passed both rounds",
    ]
    plain = "\n".join(lines) + "\n"
    with open(os.path.join(args.out, "sub.txt"), "w", encoding="utf-8") as f:
        f.write("\n".join(header) + "\n" + plain)
    with open(os.path.join(args.out, "sub_b64.txt"), "w") as f:
        f.write(base64.b64encode(plain.encode()).decode() + "\n")

    def pub(p):
        return {k: (sorted(v) if isinstance(v, set) else v) for k, v in p.items() if k not in ("uri",)} | {
            "uri_short": p["uri"].split("#")[0][:0] + re.sub(r"://[^@]*@", "://***@", p["uri"].split("#")[0])[:160],
            "remark": p.get("remark", "")}

    report = {
        "generated_utc": now.isoformat(timespec="seconds"),
        "xray": ver,
        "sources": sources_report,
        "unique_keys_tested": len(results),
        "working": len(working),
        "working_wl_labelled": len(wl_working),
        "good_round1": len(good),
        "retested": len(cands),
        "passed_both_rounds": len(survivors),
        "retest_log": retest_log,
        "top": [pub(p) for p in top],
        "all_working": [pub(p) for p in sorted(working, key=lambda p: (not p["wl"], -p["score"]))],
        "errors": {},
    }
    for p in results:
        if not p["ok"]:
            e = p["error"].split(":")[0]
            report["errors"][e] = report["errors"].get(e, 0) + 1
    with open(os.path.join(args.out, "report.json"), "w", encoding="utf-8") as f:
        json.dump(report, f, ensure_ascii=False, indent=1)
    log(f"done in {time.time()-t0:.0f}s: tested {len(results)}, working {len(working)}, WL working {len(wl_working)}, retested {len(cands)}, passed both {len(survivors)}, published {len(top)}")
    if not top:
        sys.exit(2)


if __name__ == "__main__":
    main()
