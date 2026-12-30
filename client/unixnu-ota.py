#!/usr/bin/env python3
"""
unixnu-ota client - brick-safe Tier-1 OTA updater for Xiaomi Pad 6S Pro (sheng)
running macOS 27.3 + HyperOS dual-boot.

Pure Python 3 stdlib + native macOS tools (diskutil, mount, osascript, ssh-keygen).

Subcommands: check | update | rollback | diagnose | status

Safety rules enforced here:
  * manifest.json Ed25519 (SSHSIG) signature is verified BEFORE any URL/hash is trusted
  * tarball SHA-256 + every extracted file SHA-256 verified against the signed manifest
  * only the Tier-1 whitelist is ever written; scratch-data.img / sharky-boot.cfg are never touched
  * unixnu.toml must not carry any data-reset token in normal boot args (a data-reset is only
    valid in confirm_args of a confirmed install/reset menu item) and args must be <= 995 bytes
  * required_vroot_sha256 must match the installed kernel.macho.vroot (unless --force-vroot)
  * current files are backed up to Payloads.prev/ + unixnu.toml.prev before writing
  * never reboots by itself; --notify only offers "立即重启" / "稍后重启"
"""
from __future__ import annotations

import argparse
import datetime as _dt
import errno
import fcntl
import hashlib
import io
import json
import os
import struct
import plistlib
import re
import shutil; import stat
import subprocess
import sys
import gzip
import zlib
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import zipfile

VERSION_CLIENT = "1.0.0"
ADT_MAX_BYTES = 16 * 1024 * 1024
TRUSTCACHE_MAX_BYTES = 16 * 1024 * 1024
KERNEL_MAX_BYTES = 256 * 1024 * 1024; VROOT_MAX_BYTES = 128 * 1024 * 1024
VROOT_MAGIC = b"VROOTB01"
_HEX64_RE = re.compile(r"^[0-9a-f]{64}\Z")
VERSION_RE = re.compile(r"^[0-9A-Za-z][0-9A-Za-z._+-]{0,63}\Z")
TARBALL_MAX_BYTES = 512 * 1024 * 1024
NAMESPACE = "unixnu-ota"
IDENTITY = "unixnu-ota"
ARGS_MAX_BYTES = 995
SSH_KEYGEN = "/usr/bin/ssh-keygen"

UNIXNU = "EFI/UniXNU"
PAYLOADS = "EFI/UniXNU/Payloads"
TOML = "EFI/UniXNU/unixnu.toml"
TOML_PREV = "EFI/UniXNU/unixnu.toml.prev"
PREV_DIR = "EFI/UniXNU/Payloads.prev"
VERSION_FILE = "EFI/UniXNU/ota-version.json"
BACKUP_META = "EFI/UniXNU/Payloads.prev/ota-backup.json"
STATE_FILE = "EFI/UniXNU/ota-state.json"
PREV_STAGING_DIR = "EFI/UniXNU/Payloads.prev.staging"
PREV_OLD_DIR = "EFI/UniXNU/Payloads.prev.old"
TOML_PREV_STAGING = "EFI/UniXNU/unixnu.toml.prev.staging"
LICENSES = "THIRD_PARTY_LICENSES.txt"
LICENSES_ESP_REL = "EFI/UniXNU/THIRD_PARTY_LICENSES.txt"
SHARED_LOCK_DIR = "/tmp/unixnu-ota-lock"

WHITELIST = [
    "EFI/UniXNU/Payloads/kernel.macho",
    "EFI/UniXNU/Payloads/kernel.macho.adt",
    "EFI/UniXNU/Payloads/kernel.macho.trustcache",
    "EFI/UniXNU/Payloads/kernel.macho.vroot",
    "EFI/UniXNU/Payloads/kernel.macho.crypto-hmac.json",
    "EFI/UniXNU/Payloads/kernel.macho.gpuaddon",
    "EFI/UniXNU/unixnu.toml",
]
REQUIRED = [w for w in WHITELIST if not w.endswith(".gpuaddon")]
PROTECTED_BASENAMES = {"scratch-data.img", "sharky-boot.cfg"}

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_CONFIG = os.path.join(HERE, "config.json")
LOG_PATH = os.environ.get("UNIXNU_OTA_LOG") or os.path.expanduser("~/Library/Logs/unixnu-ota.log")
STATE_DIR = os.path.expanduser("~/Library/Application Support/UniXNU-OTA")


class OtaError(Exception):
    """User-facing error with a Chinese message."""


# ------------------------------------------------------------------ logging
def log(msg, quiet=False):
    line = "[%s] %s" % (_dt.datetime.now().strftime("%Y-%m-%d %H:%M:%S"), msg)
    if not quiet:
        print(msg, flush=True)
    try:
        os.makedirs(os.path.dirname(LOG_PATH), exist_ok=True)
        with open(LOG_PATH, "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except OSError:
        pass


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def run(cmd, input_bytes=None, timeout=120):
    return subprocess.run(cmd, input=input_bytes, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)


# ------------------------------------------------------------------ config
def load_config(path):
    cfg = {
        "channel": "stable",
        "manifest_urls": [],
        "github_repo": "",
        "mirrors": [],
        "base_url": "",
        "auth_token": "",
        "auth_hosts": [],
        "public_key": "ota_ed25519.pub",
        "timeout_seconds": 30,
        "notify": True,
    }
    if path and os.path.isfile(path):
        with open(path, "r", encoding="utf-8") as f:
            user = json.load(f)
        cfg.update(user)
        cfg["_config_dir"] = os.path.dirname(os.path.abspath(path))
    else:
        cfg["_config_dir"] = HERE
    cfg["_raw_config_token"] = str(cfg.get("auth_token") or "") if isinstance(cfg.get("auth_token"), str) else ""
    env_tok = os.environ.get("UNIXNU_OTA_TOKEN") or os.environ.get("UNIXNU_OTA_AUTH_TOKEN")
    if env_tok:
        cfg["auth_token"] = env_tok
    pk = cfg.get("public_key") or "ota_ed25519.pub"
    if not os.path.isabs(pk):
        pk = os.path.join(cfg["_config_dir"], pk)
    cfg["_public_key_path"] = pk
    return cfg


def manifest_url_candidates(cfg):
    urls = []
    for u in cfg.get("manifest_urls") or []:
        urls.append(u)
    repo = (cfg.get("github_repo") or "").strip()
    if repo:
        base = "https://github.com/%s/releases/latest/download/" % repo
        for m in cfg.get("mirrors") or []:
            urls.append(m.rstrip("/") + "/" + base + "manifest.json")
            urls.append(m.rstrip("/") + "/" + base + "manifest.json.sig")
        urls.append(base + "manifest.json")
    if cfg.get("base_url"):
        urls.append(cfg["base_url"].rstrip("/") + "/manifest.json")
    out = []
    for u in urls:
        if u not in out:
            out.append(u)
    return out


def tarball_url_candidates(cfg, manifest):
    raw_urls = manifest.get("download_urls")
    if raw_urls is None:
        urls = []
    elif isinstance(raw_urls, list):
        urls = []
        for u in raw_urls:
            if not isinstance(u, str) or not u.strip():
                raise OtaError("manifest.download_urls 包含非字符串或空项")
            urls.append(u)
    else:
        raise OtaError("manifest.download_urls 必须为字符串数组")
    tb = manifest.get("tarball")
    if not isinstance(tb, dict) or not isinstance(tb.get("filename"), str) or not tb["filename"].strip():
        raise OtaError("manifest.tarball.filename 必须为非空字符串")
    fname = tb["filename"]
    if cfg.get("base_url"):
        urls.append(cfg["base_url"].rstrip("/") + "/" + fname)
    # add mirror variants for github urls not already mirrored
    mirrors = cfg.get("mirrors") or []
    extra = []
    for u in urls:
        if isinstance(u, str) and u.startswith("https://github.com/"):
            for m in mirrors:
                if isinstance(m, str) and m.strip():
                    mu = m.rstrip("/") + "/" + u
                    if mu not in urls:
                        extra.append(mu)
    urls = extra + urls
    out = []
    for u in urls:
        if u not in out:
            out.append(u)
    return out


# ------------------------------------------------------------------ network
_LOOPBACK_HOSTS = {"127.0.0.1", "localhost", "::1"}


def _parse_origin(url):
    p = urllib.parse.urlparse(url)
    if p.username is not None or p.password is not None:
        return None
    scheme = (p.scheme or "").lower()
    host = (p.hostname or "").lower().rstrip(".")
    if not scheme or not host:
        return None
    try:
        port = p.port
    except ValueError:
        return None
    if port is None:
        port = 443 if scheme == "https" else (80 if scheme == "http" else None)
    if port is None:
        return None
    return (scheme, host, port)


def should_send_auth(url, cfg):
    token = cfg.get("auth_token") or ""
    if not token:
        return False
    origin = _parse_origin(url)
    if not origin:
        return False
    scheme, host, port = origin
    if scheme != "https" and not (scheme == "http" and host in _LOOPBACK_HOSTS):
        return False
    if "auth_hosts" in cfg:
        raw_ah = cfg["auth_hosts"]
        if not isinstance(raw_ah, list) or any(not isinstance(x, str) for x in raw_ah):
            return False
        auth_hosts = raw_ah
    else:
        auth_hosts = []
    base_url = (cfg.get("base_url") or "").strip()
    if not auth_hosts and base_url:
        base_origin = _parse_origin(base_url)
        if base_origin and origin == base_origin:
            return True
    for raw in auth_hosts:
        entry = str(raw).strip()
        if not entry:
            continue
        if "://" in entry:
            eo = _parse_origin(entry)
            if eo and origin == eo:
                return True
        elif ":" in entry and not entry.startswith("["):
            h, _, ps = entry.rpartition(":")
            try:
                ep = int(ps)
            except ValueError:
                continue
            if host == h.lower().rstrip(".") and port == ep:
                return True
        else:
            # Bare hostname restricts to standard HTTPS port 443 only
            if scheme == "https" and host == entry.lower().rstrip(".") and port == 443:
                return True
    return False


class _AuthAwareRedirectHandler(urllib.request.HTTPRedirectHandler):
    def __init__(self, cfg):
        self.cfg = cfg

    def redirect_request(self, req, fp, code, msg, headers, newurl):
        new_req = super().redirect_request(req, fp, code, msg, headers, newurl)
        if new_req is None:
            return None
        new_req.remove_header("Authorization")
        new_req.unredirected_hdrs.pop("Authorization", None)
        if should_send_auth(new_req.full_url, self.cfg):
            new_req.add_unredirected_header("Authorization", "Bearer " + (self.cfg.get("auth_token") or ""))
        return new_req


def http_get(url, cfg, max_bytes=None):
    if url.startswith("file://"):
        p = urllib.request.url2pathname(urllib.parse.urlparse(url).path)
        with open(p, "rb") as f:
            data = f.read()
        if max_bytes is not None and len(data) > max_bytes:
            raise OtaError("下载内容超过预期大小: %s" % url)
        return data
    headers = {"User-Agent": "unixnu-ota/%s" % VERSION_CLIENT}
    req = urllib.request.Request(url, headers=headers)
    if should_send_auth(url, cfg):
        req.add_unredirected_header("Authorization", "Bearer " + (cfg.get("auth_token") or ""))
    timeout = float(cfg.get("timeout_seconds") or 30)
    opener = urllib.request.build_opener(_AuthAwareRedirectHandler(cfg))
    with opener.open(req, timeout=timeout) as resp:
        if max_bytes is None:
            return resp.read()
        data = resp.read(max_bytes + 1)
        if len(data) > max_bytes:
            raise OtaError("下载内容超过预期大小: %s" % url)
        return data


def fetch_first(urls, cfg, label, max_bytes=None):
    errors = []
    for u in urls:
        try:
            log("[i] 下载 %s: %s" % (label, u), quiet=True)
            return http_get(u, cfg, max_bytes), u
        except Exception as e:  # noqa: BLE001
            errors.append("%s -> %s" % (u, e))
    raise OtaError("无法下载 %s，已尝试 %d 个地址：\n  " % (label, len(urls)) + "\n  ".join(errors or ["(未配置任何下载地址)"]))


# ------------------------------------------------------------------ signature
def allowed_signers_line(pubkey_text):
    parts = pubkey_text.strip().split()
    if len(parts) < 2 or parts[0] != "ssh-ed25519":
        raise OtaError("配置的公钥不是 ssh-ed25519 格式")
    return '%s namespaces="%s" %s %s\n' % (IDENTITY, NAMESPACE, parts[0], parts[1])


def verify_signature(pubkey_text, data, sig):
    with tempfile.TemporaryDirectory() as td:
        a = os.path.join(td, "allowed_signers")
        s = os.path.join(td, "manifest.json.sig")
        with open(a, "w") as f:
            f.write(allowed_signers_line(pubkey_text))
        with open(s, "wb") as f:
            f.write(sig)
        r = run([SSH_KEYGEN, "-Y", "verify", "-f", a, "-I", IDENTITY, "-n", NAMESPACE, "-s", s], input_bytes=data)
        return r.returncode == 0


def fetch_verified_manifest(cfg):
    pk = cfg["_public_key_path"]
    if not os.path.isfile(pk):
        raise OtaError("找不到 OTA 公钥: %s" % pk)
    with open(pk, "r") as f:
        pub = f.read()
    cands = manifest_url_candidates(cfg)
    if not cands:
        raise OtaError("config.json 未配置 manifest_urls / github_repo / base_url")
    errors = []
    for mu in cands:
        if mu.endswith("manifest.json.sig"):
            continue
        su = mu + ".sig" if not mu.endswith(".sig") else mu
        try:
            mbytes = http_get(mu, cfg, max_bytes=1 << 20)
            sig = http_get(su, cfg, max_bytes=64 << 10)
        except Exception as e:  # noqa: BLE001
            errors.append("%s -> %s" % (mu, e))
            continue
        if not verify_signature(pub, mbytes, sig):
            # signature failure is fatal: do not fall back silently to another source that may be tampered,
            # but try next source only if it is a mirror of the same content.
            errors.append("%s -> Ed25519 签名验证失败" % mu)
            log("[!] %s 的 manifest 签名验证失败，拒绝信任" % mu)
            continue
        try:
            m = json.loads(mbytes.decode("utf-8"))
        except Exception:
            errors.append("%s -> manifest.json 不是有效 JSON" % mu)
            continue
        validate_manifest_shape(m)
        m["_source_url"] = mu
        m["_manifest_sha256"] = hashlib.sha256(mbytes).hexdigest()
        return m
    sigfail = any("签名验证失败" in e for e in errors)
    raise OtaError(("manifest 签名验证失败，已拒绝更新（可能被篡改或公钥不匹配）" if sigfail else "无法获取更新清单 manifest.json")
                   + "：\n  " + "\n  ".join(errors))


def validate_manifest_shape(m):
    if not isinstance(m, dict):
        raise OtaError("manifest 必须为 JSON 对象")
    for k in ("schema", "version", "tarball", "files", "required_vroot_sha256"):
        if k not in m:
            raise OtaError("manifest 缺少字段: %s" % k)
    if type(m.get("schema")) is not int or m["schema"] != 1:
        raise OtaError("manifest.schema 不受支持（仅支持整数 1）: %r" % (m.get("schema"),))
    prod = m.get("product")
    if (not isinstance(prod, str) or prod != "unixnu-sheng-macos-ota"):
        raise OtaError("manifest 不是本产品的更新清单: %r" % (prod,))
    dev_s = m.get("device")
    if (not isinstance(dev_s, str) or dev_s != "sheng"):
        raise OtaError("manifest.device 与本设备不匹配（需要 sheng）: %r" % (dev_s,))
    if not isinstance(m["required_vroot_sha256"], str) or not _HEX64_RE.fullmatch(m["required_vroot_sha256"]):
        raise OtaError("manifest.required_vroot_sha256 格式非法")
    tb = m.get("tarball")
    if not isinstance(tb, dict):
        raise OtaError("manifest.tarball 必须为 JSON 对象")
    for k in ("filename", "sha256", "size"):
        if k not in tb:
            raise OtaError("manifest.tarball 缺少字段: %s" % k)
    if not isinstance(tb.get("filename"), str) or not tb["filename"].strip():
        raise OtaError("manifest.tarball.filename 必须为非空字符串")
    if not isinstance(tb.get("sha256"), str) or not _HEX64_RE.match(tb["sha256"]):
        raise OtaError("manifest.tarball.sha256 格式非法")
    ver_s = m.get("version")
    if not isinstance(ver_s, str) or not VERSION_RE.match(ver_s) or ver_s.lower() == "factory":
        raise OtaError("manifest version 格式非法或使用了保留名 'factory': %r" % (ver_s,))
    _strict_version_epoch(m, "manifest")
    _strict_base_os(m, "manifest")
    tb_sz = tb.get("size")
    if type(tb_sz) is not int or tb_sz <= 0 or tb_sz > TARBALL_MAX_BYTES:
        raise OtaError("manifest.tarball.size 必须为 1..512 MiB 之间的正整数")
    durls = m.get("download_urls")
    if durls is not None:
        if not isinstance(durls, list) or not all(isinstance(u, str) and u.strip() for u in durls):
            raise OtaError("manifest.download_urls 必须为非空字符串数组")
    mfiles = m.get("files")
    if not isinstance(mfiles, dict):
        raise OtaError("manifest.files 必须为 JSON 对象")
    for name, info in mfiles.items():
        if name not in WHITELIST and name != LICENSES:
            raise OtaError("manifest 包含白名单之外的文件: %s" % name)
        if os.path.basename(name) in PROTECTED_BASENAMES:
            raise OtaError("manifest 包含受保护文件: %s" % name)
        if not isinstance(info, dict) or not isinstance(info.get("sha256"), str) or not _HEX64_RE.fullmatch(info["sha256"]):
            raise OtaError("manifest files 项格式非法: %s" % name)
        fsz = info.get("size")
        if type(fsz) is not int or fsz < 0:
            raise OtaError("manifest files 项 %s 缺少合法非负整数 size 字段" % name)
    if sum(info["size"] for info in mfiles.values()) > TARBALL_MAX_BYTES:
        raise OtaError("OTA 归档展开后超过 512 MiB 上限")
    for name in REQUIRED:
        if name not in m["files"]:
            raise OtaError("manifest 缺少必需文件: %s" % name)


# ---------------------------------------------------------------- strict TOML & boot-args & GPU addon checks
DEFAULT_LOG_RESERVE_MIB = 1024
CONFIRM_ARGS_MAX_BYTES = 1016
GPUADDON_MAGIC = b"NGPUADD2"
GPUADDON_MAX_BYTES = 64 * 1024 * 1024
VALID_ENTRY_TYPES = {"efi", "linux", "xnu", "action"}


class TomlParseError(Exception):
    pass


class _TableArray(list):
    pass


def _decode_basic_escapes(raw: str) -> str:
    out = []
    i = 0
    n = len(raw)
    # EFI Toml.c:352-385 rejects \b and \f
    simple = {"t": "\t", "n": "\n", "r": "\r", '"': '"', "\\": "\\"}
    while i < n:
        ch = raw[i]
        if ch != "\\":
            out.append(ch)
            i += 1
            continue
        i += 1
        if i >= n:
            raise TomlParseError("字符串末尾存在未完成转义")
        esc = raw[i]
        i += 1
        if esc in simple:
            out.append(simple[esc])
        elif esc == "u":
            hx = raw[i:i + 4]
            if len(hx) != 4 or any(c not in "0123456789abcdefABCDEF" for c in hx):
                raise TomlParseError("无效的 \\u 转义: %r" % hx)
            cp = int(hx, 16)
            if 0xD800 <= cp <= 0xDFFF:
                raise TomlParseError("非法的代理码点 \\u%s" % hx)
            if cp == 0:
                raise TomlParseError("解码后的字符串或键名含有 NUL 字节")
            if cp >= 0x80:
                raise TomlParseError("EFI Toml.c 会将非 ASCII 转义 \\u%s 替换为 '?'，为防止与 EFI 语义分歧已拒绝" % hx)
            out.append(chr(cp))
            i += 4
        elif esc == "U":
            hx = raw[i:i + 8]
            if len(hx) != 8 or any(c not in "0123456789abcdefABCDEF" for c in hx):
                raise TomlParseError("无效的 \\U 转义: %r" % hx)
            cp = int(hx, 16)
            if cp > 0x10FFFF or (0xD800 <= cp <= 0xDFFF):
                raise TomlParseError("非法的 Unicode 码点 \\U%s" % hx)
            if cp == 0:
                raise TomlParseError("解码后的字符串或键名含有 NUL 字节")
            if cp >= 0x80:
                raise TomlParseError("EFI Toml.c 会将非 ASCII 转义 \\U%s 替换为 '?'，为防止与 EFI 语义分歧已拒绝" % hx)
            out.append(chr(cp))
            i += 8
        else:
            raise TomlParseError("不支持的字符串转义: \\%s" % esc)
    res = "".join(out)
    if "\x00" in res:
        raise TomlParseError("解码后的字符串或键名含有 NUL 字节")
    return res


def parse_toml_strict(text: str) -> dict:
    """Strict TOML subset parser aligned with EFI Toml.c (decoded escapes, quoted keys, multiline arrays, no duplicate keys/tables)."""
    if "\x00" in text:
        raise TomlParseError("TOML 含有 NUL 字节")
    n = len(text)
    pos = 0

    def skip_ws_inline():
        nonlocal pos
        while pos < n and text[pos] in (" ", "\t"):
            pos += 1

    def skip_ws_and_comments():
        nonlocal pos
        while pos < n:
            if text[pos] in (" ", "\t", "\r", "\n"):
                pos += 1
            elif text[pos] == "#":
                while pos < n and text[pos] != "\n":
                    pos += 1
            else:
                break

    def parse_basic_str(multiline=False):
        nonlocal pos
        if multiline:
            pos += 3
            if pos < n and text[pos] == "\r":
                pos += 1
            if pos < n and text[pos] == "\n":
                pos += 1
            buf = []
            while pos < n:
                if text.startswith('"""', pos):
                    pos += 3
                    return _decode_basic_escapes("".join(buf))
                if text[pos] == "\\" and pos + 1 < n and text[pos + 1] in (" ", "\t", "\r", "\n"):
                    pos += 1
                    while pos < n and text[pos] in (" ", "\t", "\r", "\n"):
                        pos += 1
                    continue
                if text[pos] == "\\":
                    buf.append(text[pos:pos + 2])
                    pos += 2
                    continue
                buf.append(text[pos])
                pos += 1
            raise TomlParseError("未闭合的多行基本字符串")
        pos += 1
        buf = []
        while pos < n:
            ch = text[pos]
            if ch == '"':
                pos += 1
                return _decode_basic_escapes("".join(buf))
            if ch in ("\n", "\r"):
                raise TomlParseError("单行字符串中出现未转义换行")
            if ch == "\\":
                if pos + 1 >= n:
                    raise TomlParseError("字符串转义未闭合")
                buf.append(text[pos:pos + 2])
                pos += 2
                continue
            buf.append(ch)
            pos += 1
        raise TomlParseError("未闭合的基本字符串")

    def parse_literal_str(multiline=False):
        nonlocal pos
        if multiline:
            pos += 3
            if pos < n and text[pos] == "\r":
                pos += 1
            if pos < n and text[pos] == "\n":
                pos += 1
            end = text.find("'''", pos)
            if end < 0:
                raise TomlParseError("未闭合的多行字面量字符串")
            s = text[pos:end]
            pos = end + 3
            return s
        pos += 1
        start = pos
        while pos < n:
            ch = text[pos]
            if ch == "'":
                s = text[start:pos]
                pos += 1
                return s
            if ch in ("\n", "\r"):
                raise TomlParseError("单行字面量字符串中出现换行")
            pos += 1
        raise TomlParseError("未闭合的字面量字符串")

    def parse_key_part():
        nonlocal pos
        skip_ws_inline()
        if pos >= n:
            raise TomlParseError("期望键名")
        if text.startswith('"""', pos) or text.startswith("'''", pos):
            raise TomlParseError("EFI Toml.c 不支持三引号键名")
        if text[pos] == '"':
            return parse_basic_str(False)
        if text[pos] == "'":
            return parse_literal_str(False)
        start = pos
        while pos < n and text[pos].isascii() and (text[pos].isalnum() or text[pos] in ("_", "-")):
            pos += 1
        if pos == start:
            raise TomlParseError("非法键名字符: %r" % text[pos:pos + 16])
        return text[start:pos]

    def parse_key_path():
        nonlocal pos
        parts = [parse_key_part()]
        while True:
            skip_ws_inline()
            if pos < n and text[pos] == ".":
                pos += 1
                parts.append(parse_key_part())
            else:
                break
        return parts

    def parse_value():
        nonlocal pos
        skip_ws_inline()
        if pos >= n:
            raise TomlParseError("缺少值")
        if text.startswith('"""', pos):
            raise TomlParseError("EFI Toml.c 不支持三引号多行基本字符串")
        if text[pos] == '"':
            return parse_basic_str(False)
        if text.startswith("'''", pos):
            raise TomlParseError("EFI Toml.c 不支持三引号多行字面量字符串")
        if text[pos] == "'":
            return parse_literal_str(False)
        if text[pos] == "[":
            pos += 1
            arr = []
            while True:
                skip_ws_and_comments()
                if pos >= n:
                    raise TomlParseError("未闭合的数组")
                if text[pos] == "]":
                    pos += 1
                    return arr
                arr.append(parse_value())
                skip_ws_and_comments()
                if pos < n and text[pos] == ",":
                    pos += 1
                    continue
                if pos < n and text[pos] == "]":
                    pos += 1
                    return arr
                raise TomlParseError("数组元素后缺少逗号或 ]")
        start = pos
        while pos < n and text[pos] not in (" ", "\t", "\r", "\n", "#", ",", "]"):
            pos += 1
        tok = text[start:pos]
        if tok == "true":
            return True
        if tok == "false":
            return False
        # Strict EFI Toml.c:506-542 integer parsing: '_' only allowed after >=1 digit, no floats
        num_idx = 0
        neg = False
        if tok.startswith(("+", "-")):
            neg = tok[0] == "-"
            num_idx = 1
        base = 10
        if num_idx + 1 < len(tok) and tok[num_idx] == "0" and tok[num_idx + 1] in ("x", "o", "b"):
            base = {"x": 16, "o": 8, "b": 2}[tok[num_idx + 1]]
            num_idx += 2
        val = 0
        digits = 0
        ok_int = True
        for ch in tok[num_idx:]:
            if ch == "_" and digits > 0:
                continue
            if "0" <= ch <= "9":
                d = ord(ch) - 48
            elif "a" <= ch <= "f":
                d = ord(ch) - 87
            elif "A" <= ch <= "F":
                d = ord(ch) - 55
            else:
                ok_int = False
                break
            if d >= base:
                ok_int = False
                break
            val = val * base + d
            digits += 1
        if ok_int and digits > 0:
            signed_val = -val if neg else val
            if signed_val < -(1 << 63) or signed_val > (1 << 63) - 1:
                raise TomlParseError("TOML 整数超出 64 位有符号范围: %r" % tok)
            return signed_val
        raise TomlParseError("不支持或非法的 TOML 值: %r" % tok)

    root = {}
    defined_tables = set()
    cur = root

    while True:
        skip_ws_and_comments()
        if pos >= n:
            break
        if text[pos] == "[":
            is_arr = text.startswith("[[", pos)
            pos += 2 if is_arr else 1
            parts = parse_key_path()
            skip_ws_inline()
            if is_arr:
                if not text.startswith("]]", pos):
                    raise TomlParseError("表数组头缺少 ]]")
                pos += 2
            else:
                if pos >= n or text[pos] != "]":
                    raise TomlParseError("表头缺少 ]")
                pos += 1
            skip_ws_inline()
            if pos < n and text[pos] == "#":
                while pos < n and text[pos] != "\n":
                    pos += 1
            if pos < n and text[pos] == "\r":
                pos += 1
                if pos < n and text[pos] != "\n":
                    raise TomlParseError("表头后存在孤立 \\r（必须为 \\r\\n 或文件结束）")
            elif pos < n and text[pos] != "\n":
                raise TomlParseError("表头后存在多余字符")
            if not is_arr:
                target = root
                for p in parts[:-1]:
                    nxt = target.setdefault(p, {})
                    if isinstance(nxt, list):
                        if not isinstance(nxt, _TableArray) or not nxt or not isinstance(nxt[-1], dict):
                            raise TomlParseError("表路径冲突（非表数组）: %s" % ".".join(parts))
                        nxt = nxt[-1]
                    if not isinstance(nxt, dict):
                        raise TomlParseError("表路径冲突: %s" % ".".join(parts))
                    target = nxt
                last = parts[-1]
                tbl_key = (id(target), last)
                if tbl_key in defined_tables:
                    raise TomlParseError("重复定义表 [%s]" % ".".join(parts))
                defined_tables.add(tbl_key)
                if last in target and not isinstance(target[last], dict):
                    raise TomlParseError("表名与已有键冲突: %s" % ".".join(parts))
                target.setdefault(last, {})
                cur = target[last]
            else:
                target = root
                for p in parts[:-1]:
                    nxt = target.setdefault(p, {})
                    if isinstance(nxt, list):
                        if not isinstance(nxt, _TableArray) or not nxt or not isinstance(nxt[-1], dict):
                            raise TomlParseError("表数组路径冲突（非表数组）: %s" % ".".join(parts))
                        nxt = nxt[-1]
                    if not isinstance(nxt, dict):
                        raise TomlParseError("表数组路径冲突: %s" % ".".join(parts))
                    target = nxt
                last = parts[-1]
                if last in target:
                    if not isinstance(target[last], _TableArray):
                        raise TomlParseError("表数组名与已有非表数组键冲突: %s" % ".".join(parts))
                else:
                    target[last] = _TableArray()
                arr = target[last]
                new_tbl = {}
                arr.append(new_tbl)
                cur = new_tbl
        else:
            parts = parse_key_path()
            skip_ws_inline()
            if pos >= n or text[pos] != "=":
                raise TomlParseError("键值对缺少 '='")
            pos += 1
            val = parse_value()
            skip_ws_inline()
            if pos < n and text[pos] == "#":
                while pos < n and text[pos] != "\n":
                    pos += 1
            if pos < n and text[pos] == "\r":
                pos += 1
                if pos < n and text[pos] != "\n":
                    raise TomlParseError("值后存在孤立 \\r（必须为 \\r\\n 或文件结束）")
            elif pos < n and text[pos] != "\n":
                raise TomlParseError("值后存在多余字符: %r" % text[pos:pos + 16])
            target = cur
            for p in parts[:-1]:
                nxt = target.setdefault(p, {})
                if not isinstance(nxt, dict):
                    raise TomlParseError("点分键冲突: %s" % ".".join(parts))
                target = nxt
            last = parts[-1]
            if last in target:
                raise TomlParseError("重复的 TOML 键: %s" % ".".join(parts))
            target[last] = val
    return root


def _parse_xnu_int(raw: str):
    """Parse integer matching XNU PE_parse_boot_argn/getval (0x hex, 0b bin, 0 oct, decimal)."""
    if not raw:
        return None
    s = raw
    neg = False
    if s[0] == "-":
        neg = True
        s = s[1:]
    if not s:
        return None
    if s.startswith(("0x", "0X")):
        digits = s[2:]
        if not digits or any(c not in "0123456789abcdefABCDEF" for c in digits):
            return None
        v = int(digits, 16)
    elif s.startswith(("0b", "0B")):
        digits = s[2:]
        if not digits or any(c not in "01" for c in digits):
            return None
        v = int(digits, 2)
    elif len(s) > 1 and s[0] == "0":
        if any(c not in "01234567" for c in s):
            return None
        v = int(s, 8)
    else:
        if any(c not in "0123456789" for c in s):
            return None
        v = int(s, 10)
    return -v if neg else v


def _split_boot_args(args: str):
    return [t for t in re.split(r"[ \t]+", args) if t]


def _extract_boot_arg_occurrences(args: str, key: str):
    """Return list of (raw_token, parsed_int_or_None) for all occurrences of key in XNU boot-args."""
    hits = []
    for tok in _split_boot_args(args):
        if tok == key:
            hits.append((tok, 1))
        elif tok.startswith(key + "="):
            val_s = tok[len(key) + 1:]
            hits.append((tok, _parse_xnu_int(val_s)))
    return hits


def _effective_store_params_for_args(args: str):
    """Compute effective (data_persist, log_reserve_mib) using XNU last-occurrence-wins + getval semantics."""
    persist = 0
    for _, v in _extract_boot_arg_occurrences(args, "data-persist"):
        if v is not None and 0 <= v <= 2:
            persist = v
        else:
            persist = 0
    reserve = DEFAULT_LOG_RESERVE_MIB
    for _, v in _extract_boot_arg_occurrences(args, "log-reserve"):
        if v is not None and 0 <= v <= 16384:
            reserve = v
        else:
            reserve = DEFAULT_LOG_RESERVE_MIB
    ufs_part = None
    for tok in _split_boot_args(args):
        if tok == "ufs-part":
            ufs_part = None
        elif tok.startswith("ufs-part="):
            raw_p = tok[len("ufs-part="):]
            ufs_part = raw_p[:35] if raw_p else None
    return persist, reserve, ufs_part


def _has_data_reset_token(args: str) -> bool:
    for tok in _split_boot_args(args):
        if tok == "data-reset" or tok.startswith("data-reset="):
            return True
    return False


def validate_gpuaddon_file(path: str):
    """Verify kernel.macho.gpuaddon against EFI DarwinBoot.c:1123-1128 (<=64MiB, NGPUADD2 header + uint64 LE size)."""
    if os.path.islink(path) or not os.path.isfile(path):
        return "kernel.macho.gpuaddon 缺失或不是普通文件"
    size = os.path.getsize(path)
    if size < 24:
        return "kernel.macho.gpuaddon 大小异常（%d B < 24 B）" % size
    if size > GPUADDON_MAX_BYTES:
        return "kernel.macho.gpuaddon 超过 EFI 64 MiB 读取上限（%d B > %d B）" % (size, GPUADDON_MAX_BYTES)
    with open(path, "rb") as f:
        hdr = f.read(24)
    if hdr[:8] != GPUADDON_MAGIC:
        return "kernel.macho.gpuaddon 文件头无效（需要 NGPUADD2）"
    declared = int.from_bytes(hdr[16:24], "little")
    if declared != size:
        return "kernel.macho.gpuaddon 声明长度（%d）与实际文件大小（%d）不符" % (declared, size)
    return None


def validate_vroot_file(path: str):
    """Verify kernel.macho.vroot against EFI DarwinBoot.c:1141-1148 (<=128MiB, VROOTB01 header + uint64 LE size)."""
    if os.path.islink(path) or not os.path.isfile(path):
        return "kernel.macho.vroot 缺失或不是普通文件"
    size = os.path.getsize(path)
    if size < 32:
        return "kernel.macho.vroot 大小异常（%d B < 32 B）" % size
    if size > VROOT_MAX_BYTES:
        return "kernel.macho.vroot 超过 EFI 128 MiB 读取上限（%d B > %d B）" % (size, VROOT_MAX_BYTES)
    with open(path, "rb") as f:
        hdr = f.read(32)
    if hdr[:8] != VROOT_MAGIC:
        return "kernel.macho.vroot 文件头无效（需要 VROOTB01）"
    ver = int.from_bytes(hdr[8:16], "little")
    cnt = int.from_bytes(hdr[16:24], "little")
    declared = int.from_bytes(hdr[24:32], "little")
    if ver != 1 or cnt == 0 or cnt > 16 or declared != size:
        return "kernel.macho.vroot 头部字段无效（ver=%d, cnt=%d, declared=%d, size=%d）" % (ver, cnt, declared, size)
    return None


_DARWIN_WINDOW_SIZE = 256 * 1024 * 1024
_DARWIN_SIZE_2MB = 2 * 1024 * 1024
_DARWIN_PAGE_MASK = 0xFFF
_DARWIN_MAX_SEGMENTS = 64
_DARWIN_MAX_U64 = 0xFFFFFFFFFFFFFFFF


def _parse_kernel_header(data: bytes, size: int, header: int):
    """Exact port of DarwinBoot.c ParseKernelHeader (lines 149-206)."""
    if header > size or (size - header) < 32:
        return None, "kernel.macho 头部越界"
    magic, cputype, cpusubtype, filetype, ncmds, sizeofcmds, flags, _res = struct.unpack_from("<8I", data, header)
    if (magic != 0xFEEDFACF or cputype != 0x0100000C
            or (cpusubtype & 0x00FFFFFF) not in (0, 2)
            or (filetype != 2 and not (header == 0 and filetype == 12))):
        return None, "kernel.macho 不是有效的 ARM64 64-bit Mach-O 内核（magic=0x%x cpu=0x%x type=%d）" % (magic, cputype, filetype)
    if sizeofcmds > size - header - 32:
        return None, "kernel.macho sizeofcmds 超过文件大小"
    end = header + 32 + sizeofcmds
    off = header + 32
    has_entry = False
    entry = 0
    segments = []
    for _ in range(ncmds):
        if end - off < 8:
            return None, "kernel.macho 加载命令截断"
        cmd, cmdsize = struct.unpack_from("<II", data, off)
        if cmdsize < 8 or (cmdsize & 7) != 0 or cmdsize > end - off:
            return None, "kernel.macho 加载命令长度或对齐非法（cmd=0x%x size=%d）" % (cmd, cmdsize)
        if cmd == 0x19:  # LC_SEGMENT_64
            if cmdsize < 72:
                return None, "kernel.macho LC_SEGMENT_64 长度小于 72"
            nsects = struct.unpack_from("<I", data, off + 64)[0]
            if nsects > (cmdsize - 72) // 80 or len(segments) >= _DARWIN_MAX_SEGMENTS:
                return None, "kernel.macho LC_SEGMENT_64 节数量非法或段数超过上限"
            vmaddr, vmsize, fileoff, filesize = struct.unpack_from("<4Q", data, off + 24)
            initprot = struct.unpack_from("<I", data, off + 60)[0]
            if vmsize != 0:
                if (vmsize > _DARWIN_WINDOW_SIZE or vmaddr > _DARWIN_MAX_U64 - vmsize
                        or filesize > vmsize or fileoff > size or filesize > size - fileoff):
                    return None, "kernel.macho LC_SEGMENT_64 地址或文件范围非法"
                segments.append((vmaddr, vmsize, fileoff, filesize, initprot))
        elif cmd == 5:  # LC_UNIXTHREAD
            if has_entry or cmdsize != 288:
                return None, "kernel.macho LC_UNIXTHREAD 重复或长度不为 288"
            flavor, count = struct.unpack_from("<II", data, off + 8)
            if flavor != 6 or count != 68:
                return None, "kernel.macho LC_UNIXTHREAD ARM64 线程状态非法（flavor=%d count=%d）" % (flavor, count)
            entry = struct.unpack_from("<Q", data, off + 272)[0]
            has_entry = True
        off += cmdsize
    if off != end or not has_entry or len(segments) == 0:
        return None, "kernel.macho 缺少有效段、有效入口点或加载命令未精确耗尽（EFI 将拒绝启动）"
    base = _DARWIN_MAX_U64
    end_va = 0
    executable = False
    for idx, (saddr, ssize, sfoff, sfsize, sprot) in enumerate(segments):
        if saddr < base:
            base = saddr
        if saddr + ssize > end_va:
            end_va = saddr + ssize
        if entry >= saddr and (entry - saddr) < sfsize and (sprot & 4) != 0:
            executable = True
        for oidx in range(idx):
            oaddr, osize = segments[oidx][0], segments[oidx][1]
            if saddr < oaddr + osize and oaddr < saddr + ssize:
                return None, "kernel.macho 存在重叠的虚拟地址段"
    if (not executable or (entry & 3) != 0 or (base & _DARWIN_PAGE_MASK) != 0
            or base > _DARWIN_MAX_U64 - _DARWIN_WINDOW_SIZE
            or (end_va - base) > (_DARWIN_WINDOW_SIZE - _DARWIN_SIZE_2MB)):
        return None, "kernel.macho 入口点不在可执行文件映射内或虚拟地址窗口越界"
    return {"segments": segments, "base": base, "end": end_va, "entry": entry, "filetype": filetype, "cpusubtype": cpusubtype, "sizeofcmds": sizeofcmds}, None


def parse_kernel_layout(path: str):
    """Validate kernel.macho and return (kernel_info_dict, error_or_None)."""
    if os.path.islink(path) or not os.path.isfile(path):
        return None, "kernel.macho 缺失或不是普通文件"
    size = os.path.getsize(path)
    if size == 0:
        return None, "kernel.macho 为空"
    if size > KERNEL_MAX_BYTES:
        return None, "kernel.macho 大小 %d 字节超过 EFI KERNEL_LIMIT 上限（%d 字节）" % (size, KERNEL_MAX_BYTES)
    if size < 32:
        return None, "kernel.macho 小于 Mach-O 64 位头部（32 字节）"
    try:
        with open(path, "rb") as f:
            hdr_peek = f.read(32)
            if len(hdr_peek) < 32:
                return None, "kernel.macho 读取失败"
            magic, cputype, cpusubtype, filetype, ncmds, sizeofcmds, flags, _res = struct.unpack("<8I", hdr_peek)
            if (magic != 0xFEEDFACF or cputype != 0x0100000C
                    or (cpusubtype & 0x00FFFFFF) not in (0, 2)
                    or filetype not in (2, 12)):
                return None, "kernel.macho 不是有效的 ARM64 64-bit Mach-O 内核（magic=0x%x cpu=0x%x type=%d）" % (magic, cputype, filetype)
            if sizeofcmds > size - 32:
                return None, "kernel.macho sizeofcmds 超过文件大小"
            f.seek(0)
            data = f.read(32 + sizeofcmds) if filetype == 2 else f.read()
    except OSError as e:
        return None, "kernel.macho 读取失败: %s" % e
    kernel, err = _parse_kernel_header(data, size, 0)
    if err:
        return None, err
    err2 = validate_kernel_macho(path)
    if err2:
        return None, err2
    return kernel, None


def validate_kernel_macho(path: str):
    """Validate kernel.macho against EFI DarwinBoot.c ParseKernelHeader + ParseKernel (lines 149-287)."""
    if os.path.islink(path) or not os.path.isfile(path):
        return "kernel.macho 缺失或不是普通文件"
    size = os.path.getsize(path)
    if size == 0:
        return "kernel.macho 为空"
    if size > KERNEL_MAX_BYTES:
        return "kernel.macho 大小 %d 字节超过 EFI KERNEL_LIMIT 上限（%d 字节）" % (size, KERNEL_MAX_BYTES)
    if size < 32:
        return "kernel.macho 小于 Mach-O 64 位头部（32 字节）"
    try:
        with open(path, "rb") as f:
            hdr_peek = f.read(32)
            if len(hdr_peek) < 32:
                return "kernel.macho 读取失败"
            magic, cputype, cpusubtype, filetype, ncmds, sizeofcmds, flags, _res = struct.unpack("<8I", hdr_peek)
            if (magic != 0xFEEDFACF or cputype != 0x0100000C
                    or (cpusubtype & 0x00FFFFFF) not in (0, 2)
                    or filetype not in (2, 12)):
                return "kernel.macho 不是有效的 ARM64 64-bit Mach-O 内核（magic=0x%x cpu=0x%x type=%d）" % (magic, cputype, filetype)
            if sizeofcmds > size - 32:
                return "kernel.macho sizeofcmds 超过文件大小"
            if filetype == 2:
                f.seek(0)
                data = f.read(32 + sizeofcmds)
            else:
                f.seek(0)
                data = f.read()
    except OSError as e:
        return "kernel.macho 读取失败: %s" % e

    kernel, err = _parse_kernel_header(data, size, 0)
    if err:
        return err
    if kernel["filetype"] != 12:
        return None

    off = 32
    end = 32 + kernel["sizeofcmds"]
    found = False
    while off < end:
        cmd, cmdsize = struct.unpack_from("<II", data, off)
        if cmd == 0x80000035:  # LC_FILESET_ENTRY
            if cmdsize < 40:
                return "kernel.macho LC_FILESET_ENTRY 长度小于 40"
            vmaddr, fhdr = struct.unpack_from("<QQ", data, off + 8)
            name_off = struct.unpack_from("<I", data, off + 24)[0]
            if name_off < 32 or name_off >= cmdsize:
                return "kernel.macho LC_FILESET_ENTRY 名称偏移非法"
            nul_idx = data.find(b"\x00", off + name_off, off + cmdsize)
            if nul_idx < 0:
                return "kernel.macho LC_FILESET_ENTRY 名称缺少 NUL 终止符"
            entry_name = data[off + name_off:nul_idx]
            if fhdr > size or (size - fhdr) < 32 or (fhdr & 7) != 0:
                return "kernel.macho LC_FILESET_ENTRY 内嵌头偏移非法"
            covered = False
            for paddr, psize, pfoff, pfsize, pprot in kernel["segments"]:
                if fhdr >= pfoff and (fhdr - pfoff) <= pfsize and 32 <= pfsize - (fhdr - pfoff) and vmaddr == paddr + (fhdr - pfoff):
                    covered = True
                    break
            if not covered:
                return "kernel.macho LC_FILESET_ENTRY 未被父段完整映射"
            if entry_name == b"com.apple.kernel":
                if found:
                    return "kernel.macho fileset 包含重复的 com.apple.kernel"
                m_csub, m_ftype = struct.unpack_from("<II", data, fhdr + 8)
                m_flags = struct.unpack_from("<I", data, fhdr + 24)[0]
                if m_ftype != 2 or m_csub != kernel["cpusubtype"] or (m_flags & 0x80000000) == 0:
                    return "kernel.macho fileset 中 com.apple.kernel 头部标志或子类型非法"
                found = True
                member, merr = _parse_kernel_header(data, size, fhdr)
                if merr or member["entry"] != kernel["entry"]:
                    return "kernel.macho fileset 中 com.apple.kernel 校验失败: %s" % (merr or "入口地址不一致")
                for caddr, csize, cfoff, cfsize, cprot in member["segments"]:
                    ccov = False
                    for paddr, psize, pfoff, pfsize, pprot in kernel["segments"]:
                        if (caddr >= paddr and (caddr - paddr) <= psize
                                and csize <= psize - (caddr - paddr)
                                and (cprot & ~pprot) == 0
                                and (cfsize == 0 or (
                                    (caddr - paddr) <= pfsize
                                    and cfsize <= pfsize - (caddr - paddr)
                                    and cfoff == pfoff + (caddr - paddr)))):
                            ccov = True
                            break
                    if not ccov:
                        return "kernel.macho fileset 中 com.apple.kernel 段未被父段覆盖"
        off += cmdsize
    if not found:
        return "kernel.macho fileset 缺少有效的 com.apple.kernel 成员"
    return None


def validate_trustcache(path: str):
    """Exact port of EFI DarwinBoot.c:432-458 ValidTrustCaches()."""
    if os.path.islink(path) or not os.path.isfile(path):
        return "kernel.macho.trustcache 缺失或不是普通文件"
    size = os.path.getsize(path)
    if size < 8:
        return "kernel.macho.trustcache 大小不足 8 字节（%d B，EFI ValidTrustCaches 将拒绝）" % size
    if size > TRUSTCACHE_MAX_BYTES:
        return "kernel.macho.trustcache 超过 EFI 16 MiB 上限（%d B > %d B）" % (size, TRUSTCACHE_MAX_BYTES)
    with open(path, "rb") as f:
        data = f.read()
    if len(data) != size:
        return "kernel.macho.trustcache 读取长度不一致"
    count = int.from_bytes(data[0:4], "little")
    if count == 0 or count > 128 or count > (size - 4) // 4:
        return "kernel.macho.trustcache 段数非法（count=%d，EFI ValidTrustCaches 将拒绝）" % count
    for idx in range(count):
        start = int.from_bytes(data[4 + idx * 4:8 + idx * 4], "little")
        end = int.from_bytes(data[8 + idx * 4:12 + idx * 4], "little") if idx + 1 < count else size
        if start < 4 + count * 4 or (start & 3) != 0 or end > size or end < start or (end - start) < 24:
            return "kernel.macho.trustcache 第 %d 段偏移非法（start=%d, end=%d）" % (idx, start, end)
        ver = int.from_bytes(data[start:start + 4], "little")
        if ver != 2:
            return "kernel.macho.trustcache 第 %d 段版本不是 2（version=%d）" % (idx, ver)
        entries = int.from_bytes(data[start + 20:start + 24], "little")
        if entries > (end - start - 24) // 24 or (end - start) != 24 + entries * 24:
            return "kernel.macho.trustcache 第 %d 段条目数与长度不匹配（entries=%d）" % (idx, entries)
        prev_hash = None
        for e in range(entries):
            hoff = start + 24 + e * 24
            htype = data[hoff + 20]
            if htype < 1 or htype > 4:
                return "kernel.macho.trustcache 第 %d 段第 %d 条 hash_type 非法（%d）" % (idx, e, htype)
            cur_hash = data[hoff:hoff + 20]
            if prev_hash is not None and prev_hash >= cur_hash:
                return "kernel.macho.trustcache 第 %d 段哈希未严格升序（EFI ValidTrustCaches 将拒绝）" % idx
            prev_hash = cur_hash
    return None


def _normalize_efi_esp_path(raw_path: str):
    """Exact port of UniXNU Config.c MakePath + Volume.c UniXNUNormalizePath (Base = /EFI/UniXNU).
    Rejects empty, trailing separators, non-ASCII, dot segments, and fv:."""
    if not isinstance(raw_path, str) or not raw_path or raw_path != raw_path.strip():
        return None
    if raw_path.startswith("fv:"):
        return None
    if raw_path.endswith("/") or raw_path.endswith("\\"):
        return None
    if any(ord(ch) >= 0x7F or ord(ch) < 0x20 for ch in raw_path):
        return None
    is_abs = raw_path[0] in ("/", "\\")
    parts = [seg for seg in raw_path.replace("\\", "/").split("/") if seg]
    if not parts or any(seg in (".", "..") for seg in parts):
        return None
    if is_abs:
        return "/".join(parts)
    return "EFI/UniXNU/" + "/".join(parts)


def _is_ota_managed_volatile_path(norm_path: str) -> bool:
    low = norm_path.lower()
    managed = WHITELIST + [
        "EFI/UniXNU/" + name for name in (LICENSES, "ota-version.json", "ota-state.json")
    ]
    return (".ota-tmp" in low or low.startswith(("efi/unixnu/payloads.prev", "efi/unixnu/unixnu.toml.prev"))
            or any(low == rel.lower() or low.startswith(rel.lower() + "/") for rel in managed))


def inspect_ramdisk_file(path: str, expect_packed: bool = False):
    """Exact port of DarwinBoot PackedRamdisk.h RamdiskLayout(). Returns (info_dict, err_or_None)."""
    if os.path.islink(path) or not os.path.isfile(path):
        return None, "initrd 镜像文件不存在或不是普通文件: %s" % path
    size = os.path.getsize(path)
    if size == 0 or size > KERNEL_MAX_BYTES:
        return None, "initrd 镜像大小非法（%d 字节，允许 1..256 MiB）" % size
    try:
        with open(path, "rb") as f:
            hdr = f.read(32)
            if len(hdr) < 8 or hdr[:8] != b"DBRDISK1":
                if expect_packed:
                    return None, "ADT 声明了 PackedRAMDisk，但 initrd 不是有效的 DBRDISK1 packed 镜像（EFI 将拒绝启动）"
                return {"input_size": size, "expanded_size": size, "is_packed": False}, None
            if len(hdr) < 32:
                return None, "initrd DBRDISK1 头部截断"
            ver, pagesz, logical, count = struct.unpack("<IIQQ", hdr[8:32])
            if ver != 1 or pagesz != 4096:
                return None, "initrd DBRDISK1 版本或页大小非法（ver=%d pagesz=%d）" % (ver, pagesz)
            if logical == 0 or logical > (1 << 40) or (logical & 0xFFF) != 0 or count > 65536 or count > (size - 32) // 16:
                return None, "initrd DBRDISK1 逻辑大小或区段数量非法"
            tbl_bytes = f.read(count * 16)
            if len(tbl_bytes) != count * 16:
                return None, "initrd DBRDISK1 区段表截断"
            cursor = 32 + count * 16
            end = 0
            for i in range(count):
                off_i, len_i = struct.unpack_from("<QQ", tbl_bytes, i * 16)
                if (len_i == 0 or ((off_i | len_i) & 0xFFF) != 0 or off_i < end
                        or off_i > logical or len_i > logical - off_i or len_i > size - cursor):
                    return None, "initrd DBRDISK1 区段偏移或长度非法"
                end = off_i + len_i
                cursor += len_i
            if cursor != size:
                return None, "initrd DBRDISK1 文件尾部存在多余或缺失字节"
            return {"input_size": size, "expanded_size": logical, "is_packed": True}, None
    except OSError as e:
        return None, "initrd 读取失败: %s" % e


def validate_ramdisk_file(path: str, expect_packed: bool = False):
    _, err = inspect_ramdisk_file(path, expect_packed=expect_packed)
    return err


def _align16k(val: int) -> int:
    return (val + 0x3FFF) & ~0x3FFF


def validate_darwinboot_layout(kernel_base: int, kernel_end: int, tree_size: int,
                               ramdisk_bytes: int, tc_size: int, addon_size: int,
                               policy_size: int, window_size: int, has_excluded: bool):
    """Exact port of DarwinBoot.c:658-675 PlaceImage() and DarwinBoot.c:1226 Used > WindowSize - BLOCK_SIZE."""
    block_size = 32 * 1024 * 1024
    if kernel_base > _DARWIN_MAX_U64 - window_size:
        return "DarwinBoot 内核基址与 ADT 实际窗口相加溢出"
    offset = kernel_base & (block_size - 1)
    head_prefix = offset if has_excluded else 0
    addr = block_size + offset
    args_off = _align16k(addr + (kernel_end - kernel_base))
    tree_off = args_off + 16384
    rd_off = _align16k(tree_off + tree_size)
    tc_off = _align16k(rd_off + _align16k(ramdisk_bytes))
    addon_off = _align16k(tc_off + tc_size)
    policy_off = _align16k(addon_off + addon_size)
    used = head_prefix + (_align16k(policy_off + policy_size) - addr)
    limit = window_size - block_size
    if used > limit:
        return (
            "DarwinBoot 最终内存布局超限：总占用 %.2f MiB（kernel+ADT+RAMDisk+TrustCache+GpuAddon+RootPolicies+对齐）"
            "超过窗口可用上限 %.2f MiB（window=%d MiB - 32 MiB 保留块，EFI DarwinBoot.c:1226 将返回 EFI_BAD_BUFFER_SIZE）"
            % (used / (1024 * 1024), limit / (1024 * 1024), window_size // (1024 * 1024))
        )
    return None


def validate_boot_set_layout(kernel_path: str, adt_path: str, tc_path: str, vroot_path: str,
                             gpu_path, initrd_rel, esp_root):
    """Validate combined DarwinBoot memory layout for a complete boot set."""
    if isinstance(initrd_rel, list):
        for rd in initrd_rel:
            err = (validate_initrd_with_adt(adt_path, rd, esp_root) or
                   validate_boot_set_layout(kernel_path, adt_path, tc_path, vroot_path, gpu_path, rd, esp_root))
            if err:
                return err
        return None
    kinfo, kerr = parse_kernel_layout(kernel_path)
    if kerr:
        return kerr
    slots, serr = parse_adt_slots(adt_path)
    if serr:
        return serr
    rd_bytes = 0
    if isinstance(initrd_rel, str) and initrd_rel and esp_root:
        rd_full = os.path.join(esp_root, initrd_rel)
        rd_info, rd_ierr = inspect_ramdisk_file(rd_full, expect_packed=(slots.get("RAMDisk_mode") == "PackedRAMDisk"))
        if rd_ierr:
            return rd_ierr
        rd_bytes = rd_info["input_size"] if slots.get("RAMDisk_mode") == "PackedRAMDisk" else rd_info["expanded_size"]
    return validate_darwinboot_layout(
        kinfo["base"], kinfo["end"],
        os.path.getsize(adt_path),
        rd_bytes,
        os.path.getsize(tc_path),
        os.path.getsize(gpu_path) if (gpu_path and _is_reg_file(gpu_path)) else 0,
        os.path.getsize(vroot_path),
        slots.get("window_size", _DARWIN_WINDOW_SIZE),
        bool(slots.get("has_excluded")),
    )


def validate_initrd_with_adt(adt_path: str, initrd_spec, root_dir=None):
    """Cross-check default entry initrd against ADT /chosen/memory-map/RAMDisk|PackedRAMDisk (DarwinBoot.c:1031,1093-1101)."""
    slots, err = parse_adt_slots(adt_path)
    if err:
        return err
    has_initrd = bool(initrd_spec)
    rd_mode = slots.get("RAMDisk_mode")
    has_rd = bool(slots.get("RAMDisk"))
    if has_initrd and not has_rd:
        return "默认启动项指定了 initrd，但 kernel.macho.adt 缺少 /chosen/memory-map/RAMDisk 槽位（EFI 将拒绝启动）"
    if not has_initrd and has_rd:
        return "kernel.macho.adt 声明了 /chosen/memory-map/%s 槽位，但默认启动项未指定 initrd（EFI 将返回 EFI_UNSUPPORTED）" % (rd_mode or "RAMDisk")
    if has_initrd and isinstance(initrd_spec, str) and root_dir:
        rd_path = os.path.join(root_dir, initrd_spec)
        if not os.path.isfile(rd_path):
            return "默认启动项指定的 initrd 文件不存在: %s（EFI Boot.c 将无法加载）" % initrd_spec
        rerr = validate_ramdisk_file(rd_path, expect_packed=(rd_mode == "PackedRAMDisk"))
        if rerr:
            return rerr
    return None


def parse_adt_slots(path: str):
    """Parse Apple Device Tree binary (DarwinBoot.c:305-405,1075,1091) and return (slots_dict, error_or_None)."""
    if os.path.islink(path) or not os.path.isfile(path):
        return {}, "kernel.macho.adt 缺失或不是普通文件"
    fsize = os.path.getsize(path)
    if fsize < 8:
        return {}, "kernel.macho.adt 大小异常（%d B < 8 B）" % fsize
    if fsize > ADT_MAX_BYTES:
        return {}, "kernel.macho.adt 超过 EFI 16 MiB 读取上限（%d B > %d B）" % (fsize, ADT_MAX_BYTES)
    with open(path, "rb") as f:
        data = f.read()
    size = len(data)
    if size != fsize:
        return {}, "kernel.macho.adt 读取长度不一致"
    state = {"off": 0, "ramdisk_off": None, "keep_packed": False, "addon_off": None, "trust_off": None, "policy_off": None, "win_size": 0, "win_floor": 0, "excl_off": None, "inputs_off": None}

    def walk(depth: int, parent_path: int):
        if depth > 64:
            return "ADT 嵌套深度超过 64"
        off = state["off"]
        if size - off < 8:
            return "ADT 节点头截断"
        props = int.from_bytes(data[off:off + 4], "little")
        children = int.from_bytes(data[off + 4:off + 8], "little")
        off += 8
        if props > (size - off) // 36:
            return "ADT 属性数量越界"
        node_name = None
        ramdisk_cand = None
        ramdisk_is_packed = False
        addon_cand = None
        trust_cand = None
        policy_cand = None
        mem_cand = None
        floor_cand = None
        excl_cand = None
        inputs_cand = None
        for _ in range(props):
            if size - off < 36:
                return "ADT 属性头截断"
            raw_name = data[off:off + 32]
            nul = raw_name.find(0)
            if nul < 0:
                return "ADT 属性名缺少 NUL 终止符"
            pname = raw_name[:nul]
            plen = int.from_bytes(data[off + 32:off + 36], "little")
            off += 36
            if plen > size - off:
                return "ADT 属性数据越界"
            if pname == b"name":
                if node_name is not None:
                    return "ADT 节点存在重复 name 属性"
                node_name = data[off:off + plen]
            elif pname == b"GpuAddon":
                if addon_cand is not None or plen != 16:
                    return "ADT GpuAddon 属性重复或长度不为 16 字节"
                addon_cand = off
            elif pname == b"TrustCache":
                if trust_cand is not None or plen != 16:
                    return "ADT TrustCache 属性重复或长度不为 16 字节"
                trust_cand = off
            elif pname == b"RootPolicies":
                if policy_cand is not None or plen != 16:
                    return "ADT RootPolicies 属性重复或长度不为 16 字节"
                policy_cand = off
            elif pname in (b"RAMDisk", b"PackedRAMDisk"):
                if ramdisk_cand is not None or plen != 16:
                    return "ADT RAMDisk/PackedRAMDisk 属性重复或长度不为 16 字节"
                ramdisk_cand = off
                ramdisk_is_packed = (pname == b"PackedRAMDisk")
            elif pname == b"darwinboot-memory-size":
                if mem_cand is not None or plen != 8:
                    return "ADT darwinboot-memory-size 属性重复或长度不为 8 字节"
                mem_cand = off
            elif pname == b"darwinboot-memory-floor":
                if floor_cand is not None or plen != 8:
                    return "ADT darwinboot-memory-floor 属性重复或长度不为 8 字节"
                floor_cand = off
            elif pname == b"darwinboot-memory-excluded":
                if excl_cand is not None or plen < 16 or (plen & 15) != 0 or data[off:off + plen] != b"\x00" * plen:
                    return "ADT darwinboot-memory-excluded 属性非法或非零"
                excl_cand = off
            elif pname == b"darwinboot-loader-inputs":
                if inputs_cand is not None or plen != 64 or data[off:off + plen] != b"\x00" * 64:
                    return "ADT darwinboot-loader-inputs 属性必须精确为 64 字节全零（LoaderInputs.h: 2*32）"
                inputs_cand = off
            off += plen
            aligned = (off + 3) & ~3
            if aligned > size:
                return "ADT 属性对齐越界"
            off = aligned
        state["off"] = off
        cur_path = 3
        if depth == 0:
            cur_path = 0
        elif depth == 1 and parent_path == 0 and node_name == b"chosen\x00":
            cur_path = 1
        elif depth == 2 and parent_path == 1 and node_name == b"memory-map\x00":
            cur_path = 2
        if ramdisk_cand is not None and ramdisk_is_packed and cur_path != 2:
            return "ADT PackedRAMDisk 属性出现在非 /chosen/memory-map 节点（DarwinBoot 与 NativeRamBlock 模式语义冲突）"
        if cur_path == 2 and ramdisk_cand is not None:
            if state["ramdisk_off"] is not None:
                return "ADT /chosen/memory-map 存在重复 RAMDisk 属性"
            if data[ramdisk_cand:ramdisk_cand + 16] != b"\x00" * 16:
                return "ADT /chosen/memory-map/RAMDisk 原始槽位非零（EFI 将拒绝启动）"
            state["ramdisk_off"] = ramdisk_cand
            state["keep_packed"] = ramdisk_is_packed
        if mem_cand is not None:
            if cur_path != 1 or state["win_size"] != 0:
                return "ADT darwinboot-memory-size 位置非法或重复"
            ws = int.from_bytes(data[mem_cand:mem_cand + 8], "little")
            if ws < 0x10000000 or ws > 0x400000000 or (ws & 0x1FFFFF) != 0:
                return "ADT darwinboot-memory-size 值非法（需 256 MiB..16 GiB 且 2 MiB 对齐）"
            state["win_size"] = ws
        if floor_cand is not None:
            if cur_path != 1 or state["win_floor"] != 0:
                return "ADT darwinboot-memory-floor 位置非法或重复"
            wf = int.from_bytes(data[floor_cand:floor_cand + 8], "little")
            if wf == 0 or (wf & 0x1FFFFF) != 0:
                return "ADT darwinboot-memory-floor 值非法"
            state["win_floor"] = wf
        if excl_cand is not None:
            if cur_path != 1 or state["excl_off"] is not None:
                return "ADT darwinboot-memory-excluded 位置非法或重复"
            state["excl_off"] = excl_cand
        if inputs_cand is not None:
            if cur_path != 1 or state["inputs_off"] is not None:
                return "ADT darwinboot-loader-inputs 位置非法或重复"
            state["inputs_off"] = inputs_cand
        if cur_path == 2 and addon_cand is not None:
            if state["addon_off"] is not None:
                return "ADT /chosen/memory-map 存在重复 GpuAddon 属性"
            if data[addon_cand:addon_cand + 16] != b"\x00" * 16:
                return "ADT /chosen/memory-map/GpuAddon 原始槽位非零（EFI 将拒绝启动）"
            state["addon_off"] = addon_cand
        if cur_path == 2 and trust_cand is not None:
            if state["trust_off"] is not None:
                return "ADT /chosen/memory-map 存在重复 TrustCache 属性"
            if data[trust_cand:trust_cand + 16] != b"\x00" * 16:
                return "ADT /chosen/memory-map/TrustCache 原始槽位非零（EFI 将拒绝启动）"
            state["trust_off"] = trust_cand
        if policy_cand is not None:
            if cur_path != 2 or state["policy_off"] is not None:
                return "ADT RootPolicies 位置非法或重复（EFI 将拒绝启动）"
            if data[policy_cand:policy_cand + 16] != b"\x00" * 16:
                return "ADT /chosen/memory-map/RootPolicies 原始槽位非零（EFI 将拒绝启动）"
            state["policy_off"] = policy_cand
        for _ in range(children):
            err = walk(depth + 1, cur_path)
            if err:
                return err
        return None

    err = walk(0, -1)
    if err:
        return {}, "kernel.macho.adt 解析失败: %s" % err
    if state["off"] != size:
        return {}, "kernel.macho.adt 末尾存在 %d 字节未解析尾部数据（EFI DarwinBoot.c:1091 将拒绝启动）" % (size - state["off"])
    if state["win_floor"] != 0 and state["excl_off"] is None:
        return {}, "kernel.macho.adt 声明了 darwinboot-memory-floor 但缺少 darwinboot-memory-excluded（EFI 将拒绝启动）"
    if state["keep_packed"] and state["ramdisk_off"] is None:
        return {}, "kernel.macho.adt 声明了 PackedRAMDisk 但不在 /chosen/memory-map 中（EFI 将拒绝启动）"
    rd_mode = "PackedRAMDisk" if state["keep_packed"] else ("RAMDisk" if state["ramdisk_off"] is not None else None)
    return {
        "RAMDisk": state["ramdisk_off"] is not None,
        "RAMDisk_mode": rd_mode,
        "GpuAddon": state["addon_off"] is not None,
        "TrustCache": state["trust_off"] is not None,
        "RootPolicies": state["policy_off"] is not None,
        "window_size": state["win_size"] if state["win_size"] != 0 else _DARWIN_WINDOW_SIZE,
        "has_excluded": state["excl_off"] is not None,
    }, None


def parse_adt_gpu_addon(path: str):
    """Parse Apple Device Tree binary and return (has_gpu_addon_slot, error_or_None)."""
    slots, err = parse_adt_slots(path)
    if err:
        return False, err
    return bool(slots.get("GpuAddon")), None


def validate_gpuaddon_with_adt(adt_path: str, gpu_path):
    """Cross-check ADT /chosen/memory-map/GpuAddon slot against kernel.macho.gpuaddon (DarwinBoot.c:1123-1134)."""
    has_slot, adt_err = parse_adt_gpu_addon(adt_path)
    if adt_err:
        return adt_err
    if gpu_path is not None:
        gerr = validate_gpuaddon_file(gpu_path)
        if gerr:
            return gerr
        if not has_slot:
            return "kernel.macho.gpuaddon 存在，但 kernel.macho.adt 缺少 /chosen/memory-map/GpuAddon 槽位（EFI 将拒绝启动）"
    else:
        if has_slot:
            return "kernel.macho.adt 声明了 /chosen/memory-map/GpuAddon 槽位，但缺少 kernel.macho.gpuaddon（EFI 将拒绝启动）"
    return None


def validate_unixnu_toml(data: bytes, allow_legacy_dup_persist: bool = False):
    """Return (errors, info). Strict EFI-aligned TOML validation + XNU boot-args safety rules."""
    errors = []
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        return ["unixnu.toml 不是有效的 UTF-8 文本"], {}
    try:
        doc = parse_toml_strict(text)
    except TomlParseError as e:
        return ["unixnu.toml 严格 TOML 解析失败: %s" % e], {}

    entries = doc.get("entry")
    if not isinstance(entries, list) or not entries or not all(isinstance(e, dict) for e in entries):
        errors.append("unixnu.toml 中没有有效的 [[entry]] 启动项")
        entries = []

    boot = doc.get("boot")
    default_id = None
    if not isinstance(boot, dict) or "default" not in boot:
        errors.append("unixnu.toml 缺少 [boot].default 默认启动项")
    else:
        raw_def = boot.get("default")
        if not isinstance(raw_def, str) or not raw_def.strip():
            errors.append("[boot].default 必须是非空字符串（禁止使用数字索引或空值）")
        else:
            default_id = raw_def

    info = {"entries": len(entries), "default": default_id, "args_bytes": {}, "data_persist": 0, "log_reserve": DEFAULT_LOG_RESERVE_MIB}

    seen_ids = set()
    entry_by_id = {}
    for idx, kv in enumerate(entries):
        eid = kv.get("id")
        if not isinstance(eid, str) or not eid.strip():
            errors.append("第 %d 个 [[entry]] 缺少有效的字符串 id" % (idx + 1))
            eid = "#%d" % (idx + 1)
        else:
            if eid in seen_ids:
                errors.append("[[entry]] 存在重复 id '%s'" % eid)
            seen_ids.add(eid)
            entry_by_id[eid] = kv

        if kv.get("enabled") is not False:
            etype = kv.get("type", "efi")
            if not isinstance(etype, str) or etype not in VALID_ENTRY_TYPES:
                errors.append("启动项 '%s' 的 type '%r' 不在 EFI 支持列表（efi/linux/xnu/action）" % (eid, etype))
            elif etype != "action":
                epath = kv.get("path")
                if not isinstance(epath, str) or not epath.strip():
                    errors.append("启动项 '%s'（type=%s）缺少非空 path 字段" % (eid, etype))

        if "kext" in kv:
            errors.append("启动项 '%s' 包含 kext 配置（DarwinBoot 不支持且非表数组会触发 KextConfigError）" % eid)
        args = kv.get("args")
        if args is not None:
            if not isinstance(args, str):
                errors.append("启动项 '%s' 的 args 必须是字符串" % eid)
            else:
                n = len(args.encode("utf-8"))
                info["args_bytes"][eid] = n
                if n > ARGS_MAX_BYTES:
                    errors.append("启动项 '%s' 的 args 长度 %d 字节，超过上限 %d 字节" % (eid, n, ARGS_MAX_BYTES))
                if _has_data_reset_token(args):
                    errors.append("启动项 '%s' 的 args 含 data-reset（会清空 macOS 数据），禁止出现在普通启动参数中" % eid)
                dp_hits = _extract_boot_arg_occurrences(args, "data-persist")
                if not allow_legacy_dup_persist and len(dp_hits) > 1:
                    errors.append("启动项 '%s' 的 args 包含重复的 data-persist 参数" % eid)
                for tok, v in dp_hits:
                    if v is None or v < 0 or v > 2:
                        errors.append("启动项 '%s' 的 data-persist 参数非法: %s" % (eid, tok))
                lr_hits = _extract_boot_arg_occurrences(args, "log-reserve")
                if len(lr_hits) > 1:
                    errors.append("启动项 '%s' 的 args 包含重复的 log-reserve 参数" % eid)
                for tok, v in lr_hits:
                    if v is None or v < 0 or v > 16384:
                        errors.append("启动项 '%s' 的 log-reserve 参数非法: %s" % (eid, tok))

        has_confirm = "confirm" in kv
        has_ct = "confirm_titles" in kv
        has_ca = "confirm_args" in kv
        if has_ct or has_ca:
            confirm_val = kv.get("confirm")
            ct_val = kv.get("confirm_titles")
            ca_val = kv.get("confirm_args")
            if not isinstance(confirm_val, str) or not confirm_val.strip():
                errors.append("启动项 '%s' 使用 confirm_titles/confirm_args 但缺少非空 confirm 确认提示" % eid)
            if (not isinstance(ct_val, list) or not isinstance(ca_val, list)
                    or len(ct_val) == 0 or len(ct_val) != len(ca_val)
                    or not all(isinstance(x, str) and x.strip() for x in ct_val)
                    or not all(isinstance(x, str) and x.strip() for x in ca_val)):
                errors.append("启动项 '%s' 的 confirm_titles 与 confirm_args 必须为等长非空字符串数组" % eid)
            else:
                base_a = args if isinstance(args, str) else ""
                for ca in ca_val:
                    joined = base_a + " " + ca
                    comb = len(joined.encode("utf-8"))
                    if comb > CONFIRM_ARGS_MAX_BYTES:
                        errors.append("启动项 '%s' 的 confirm_args 拼接后长度 %d 字节，超过上限 %d 字节" % (eid, comb, CONFIRM_ARGS_MAX_BYTES))
        elif has_confirm:
            if not isinstance(kv.get("confirm"), str) or not kv["confirm"].strip():
                errors.append("启动项 '%s' 的 confirm 必须是非空字符串" % eid)

    if default_id is not None and entries:
        if default_id not in entry_by_id:
            errors.append("[boot].default='%s' 在 [[entry]] 中不存在" % default_id)
        else:
            dkv = entry_by_id[default_id]
            if dkv.get("type") != "xnu":
                errors.append("默认启动项 '%s' 的 type 必须严格为小写 'xnu'" % default_id)
            dpath = dkv.get("path")
            if not isinstance(dpath, str) or not dpath.strip():
                errors.append("默认启动项 '%s' 缺少非空 path 字段（EFI 将报错）" % default_id)
            else:
                norm_dpath = _normalize_efi_esp_path(dpath)
                if norm_dpath is None or norm_dpath.lower() != "efi/unixnu/payloads/kernel.macho":
                    errors.append("默认启动项 '%s' 的 path='%s' 经 EFI UniXNUNormalizePath 解析后未指向 /EFI/UniXNU/Payloads/kernel.macho" % (default_id, dpath))
            if "dtb" in dkv:
                errors.append("默认启动项 '%s' 包含 dtb 字段（EFI DarwinBoot.c:1025 拒绝任何非空 DeviceTree）" % default_id)
            if "initrd" in dkv:
                dinitrd = dkv.get("initrd")
                if not isinstance(dinitrd, str) or dinitrd == "":
                    errors.append("默认启动项 '%s' 的 initrd 必须为非空字符串（EFI Volume.c 将空字符串解析为目录并拒绝启动）" % default_id)
                else:
                    norm_rd = _normalize_efi_esp_path(dinitrd)
                    if norm_rd is None or _is_ota_managed_volatile_path(norm_rd):
                        errors.append("默认启动项 '%s' 的 initrd='%s' 路径非法（不允许空路径、尾斜杠、非 ASCII、fv: 或 OTA 备份目录）" % (default_id, dinitrd))
                    else:
                        info["default_has_initrd"] = True
                        info["default_initrd"] = norm_rd
            if dkv.get("enabled") is False:
                errors.append("[boot].default='%s' 指向已禁用（enabled=false）的启动项" % default_id)
            if (default_id.lower() in ("install", "reset")
                    or "confirm" in dkv or "confirm_titles" in dkv or "confirm_args" in dkv):
                errors.append("[boot].default='%s' 指向安装/重置项，禁止设为默认启动项" % default_id)
            d_args_s = dkv.get("args") if isinstance(dkv.get("args"), str) else ""
            p, r, up = _effective_store_params_for_args(d_args_s)
            info["data_persist"] = p
            info["log_reserve"] = r
            info["ufs_part"] = up

    # Reject any non-entry table carrying args with data-reset
    for k, v in doc.items():
        if k == "entry":
            continue
        if k == "args" and isinstance(v, str) and _has_data_reset_token(v):
            errors.append("顶层 args 含 data-reset")
        elif isinstance(v, dict) and isinstance(v.get("args"), str) and _has_data_reset_token(v["args"]):
            errors.append("[%s] 的 args 含 data-reset" % k)

    info["normal_initrds"] = []
    persist_initrds = set()
    non_confirm_layouts = set()
    for kv in entries:
        if not isinstance(kv, dict) or kv.get("enabled") is False or kv.get("type") != "xnu":
            continue
        eid_c = kv.get("id") if isinstance(kv.get("id"), str) else "?"
        if (_normalize_efi_esp_path(kv.get("path")) or "").lower() != "efi/unixnu/payloads/kernel.macho":
            errors.append("启动项 '%s' 的 path 必须指向受管理的 Payloads/kernel.macho" % eid_c)
        if "dtb" in kv and eid_c != default_id:
            errors.append("启动项 '%s' 包含 dtb 字段（EFI DarwinBoot.c:1025 拒绝任何非空 DeviceTree）" % eid_c)
        entry_initrd = None
        if "initrd" in kv:
            raw_rd = kv.get("initrd")
            if not isinstance(raw_rd, str) or raw_rd == "":
                if eid_c != default_id:
                    errors.append("启动项 '%s' 的 initrd 必须为非空字符串" % eid_c)
            else:
                nrd = _normalize_efi_esp_path(raw_rd)
                if nrd is None or _is_ota_managed_volatile_path(nrd):
                    if eid_c != default_id:
                        errors.append("启动项 '%s' 的 initrd='%s' 路径非法" % (eid_c, raw_rd))
                else:
                    entry_initrd = nrd
        if _is_data_reset_install_entry(kv):
            continue
        if entry_initrd not in info["normal_initrds"]:
            info["normal_initrds"].append(entry_initrd)
        a_c = kv.get("args") if isinstance(kv.get("args"), str) else ""
        layout_c = _effective_store_params_for_args(a_c)
        non_confirm_layouts.add(layout_c)
        if layout_c[0] > 0:
            persist_initrds.add(entry_initrd.lower() if entry_initrd else "")
    if not allow_legacy_dup_persist and len(non_confirm_layouts) > 1:
        errors.append("多个常规 XNU 启动项存在不一致的 data-persist/log-reserve/ufs-part 布局（%s），安装后将导致后续更新拒绝" % (sorted(non_confirm_layouts, key=lambda x: (x[0], x[1], x[2] or "")),))
    if len(persist_initrds) > 1:
        errors.append("多个启用持久化的常规 XNU 启动项指定了不同的 initrd seed（%s），可能导致旧 Data 不可见" % (sorted(persist_initrds),))
    info["persist_initrds"] = sorted(persist_initrds)

    return errors, info



def _has_complete_confirm_menu(e: dict) -> bool:
    c = e.get("confirm")
    ct = e.get("confirm_titles")
    ca = e.get("confirm_args")
    return (isinstance(c, str) and bool(c.strip())
            and isinstance(ct, list) and isinstance(ca, list)
            and len(ct) > 0 and len(ct) == len(ca)
            and all(isinstance(x, str) and bool(x.strip()) for x in ct)
            and all(isinstance(x, str) and bool(x.strip()) for x in ca))


def _is_data_reset_install_entry(e: dict) -> bool:
    """Only a complete confirm menu whose confirm_args actually carry a data-reset token is an install/reset item.

    Entries that merely show a confirm prompt remain ordinary XNU entries and must keep
    participating in data-persist/log-reserve/ufs-part layout and initrd seed checks.
    """
    if not isinstance(e, dict) or not _has_complete_confirm_menu(e):
        return False
    return any(_has_data_reset_token(x) for x in e.get("confirm_args") or [])


def _resolve_effective_default_entry(doc: dict, label: str) -> dict:
    boot = doc.get("boot")
    if not isinstance(boot, dict) or not isinstance(boot.get("default"), str) or not boot["default"].strip():
        raise OtaError("%s 缺少有效的 [boot].default" % label)
    did = boot["default"]
    entries = doc.get("entry")
    if not isinstance(entries, list) or not entries:
        raise OtaError("%s 缺少 [[entry]] 启动项" % label)
    enabled_matches = []
    for e in entries:
        if not isinstance(e, dict):
            continue
        if e.get("enabled") is False:
            continue
        if e.get("id") == did:
            enabled_matches.append(e)
    if len(enabled_matches) != 1:
        raise OtaError("%s 无法唯一确定已启用的默认启动项 '%s'（匹配 %d 项）" % (label, did, len(enabled_matches)))
    de = enabled_matches[0]
    if de.get("type") != "xnu":
        raise OtaError("%s 默认启动项 '%s' 的 type 不是 'xnu'" % (label, did))
    if "confirm" in de or "confirm_titles" in de or "confirm_args" in de:
        raise OtaError("%s 默认启动项 '%s' 带有确认菜单，无法确定持久化布局" % (label, did))
    return de


def check_data_store_compat(cur_toml_bytes, new_toml_bytes, cur_adt_path=None, new_adt_path=None):
    """Fail-closed comparison of data-persist and log-reserve across all enabled normal XNU entries."""
    try:
        cur_doc = parse_toml_strict(cur_toml_bytes.decode("utf-8"))
    except Exception as e:
        raise OtaError("无法解析本机当前 unixnu.toml，为防止破坏持久化数据已拒绝更新: %s" % e)
    try:
        new_doc = parse_toml_strict(new_toml_bytes.decode("utf-8"))
    except Exception as e:
        raise OtaError("无法解析 OTA 包 unixnu.toml: %s" % e)

    cur_def = _resolve_effective_default_entry(cur_doc, "本机当前 unixnu.toml")
    _resolve_effective_default_entry(new_doc, "OTA 包 unixnu.toml")

    def _str_args(entry, label):
        a = entry.get("args")
        if a is None:
            return ""
        if not isinstance(a, str):
            raise OtaError("%s 启动项 '%s' 的 args 不是字符串" % (label, entry.get("id", "?")))
        return a

    cur_persist, cur_reserve, cur_ufs = _effective_store_params_for_args(_str_args(cur_def, "本机当前 unixnu.toml"))
    old_seeds = set()
    for ce in (cur_doc.get("entry") or []):
        if not isinstance(ce, dict) or ce.get("enabled") is False:
            continue
        if _is_data_reset_install_entry(ce):
            continue
        if ce.get("type") == "xnu":
            cp, cr, cu = _effective_store_params_for_args(_str_args(ce, "本机当前 unixnu.toml"))
            if cp > 0:
                old_seeds.add((_normalize_efi_esp_path(ce.get("initrd")) or "").lower())
                if len(old_seeds) > 1:
                    raise OtaError("本机当前 unixnu.toml 指定了不同的 initrd seed，拒绝自动迁移")
            if cur_persist == 0 and cp > 0:
                raise OtaError("本机当前 unixnu.toml 默认启动项未启用持久化，但存在其他已启用持久化（data-persist=%d）的普通 XNU 启动项 '%s'，布局不明确已拒绝更新。" % (cp, ce.get("id", "?")))
            if cur_persist > 0 and cp > 0 and (cp != cur_persist or cr != cur_reserve or cu != cur_ufs):
                raise OtaError("本机当前 unixnu.toml 存在多个不同的持久化布局（默认 %d/%d MiB/ufs=%r，启动项 '%s' 为 %d/%d MiB/ufs=%r），布局不明确已拒绝更新。" % (cur_persist, cur_reserve, cur_ufs, ce.get("id", "?"), cp, cr, cu))

    for e in (new_doc.get("entry") or []):
        if not isinstance(e, dict):
            continue
        if e.get("enabled") is False:
            continue
        if _is_data_reset_install_entry(e):
            continue
        if e.get("type", "efi") != "xnu":
            continue
        np, nr, nu = _effective_store_params_for_args(_str_args(e, "OTA 包 unixnu.toml"))
        if cur_persist == 0:
            if np > 0:
                raise OtaError("本机当前默认启动项 data-persist=0，但 OTA 包启动项 '%s' 的 data-persist 从 0 变为 %d，可能重新暴露旧的持久化数据区，已拒绝更新。" % (e.get("id", "?"), np))
            continue
        if np != cur_persist:
            raise OtaError("OTA 包启动项 '%s' 的 data-persist 从 %d 变为 %d，会导致现有 macOS 用户数据无法持久保存或不可见，已拒绝更新。" % (e.get("id", "?"), cur_persist, np))
        if nr != cur_reserve:
            raise OtaError("OTA 包启动项 '%s' 的 log-reserve 从 %d MiB 变为 %d MiB，会移动持久化数据区位置并导致现有用户数据被视为空白，已拒绝更新。" % (e.get("id", "?"), cur_reserve, nr))
        if nu != cur_ufs:
            raise OtaError("OTA 包启动项 '%s' 的 ufs-part 根分区从 %r 变为 %r，会改变持久化数据区几何位置并导致旧数据不可见，已拒绝更新。" % (e.get("id", "?"), cur_ufs, nu))
    new_layouts = set()
    for e in (new_doc.get("entry") or []):
        if not isinstance(e, dict) or e.get("enabled") is False or _is_data_reset_install_entry(e):
            continue
        if e.get("type", "efi") != "xnu":
            continue
        np, nr, nu = _effective_store_params_for_args(_str_args(e, "OTA 包 unixnu.toml"))
        new_layouts.add((np, nr, nu))
    if len(new_layouts) > 1:
        raise OtaError("OTA 包 unixnu.toml 内部存在多个不一致的持久化布局（data-persist/log-reserve/ufs-part），已拒绝更新。")
    # NativeRamBlock.cpp:248-264: active persistence with PackedRAMDisk requires keeping PackedRAMDisk & same initrd seed across ALL enabled normal XNU entries
    if cur_persist > 0 and cur_adt_path and new_adt_path:
        c_slots, c_err = parse_adt_slots(cur_adt_path)
        n_slots, n_err = parse_adt_slots(new_adt_path)
        if not c_err and not n_err and c_slots.get("RAMDisk_mode") == "PackedRAMDisk":
            if n_slots.get("RAMDisk_mode") != "PackedRAMDisk":
                raise OtaError("本机已启用持久化且使用 PackedRAMDisk，但新 ADT 更改为 %r，会导致 NativeRamBlock 无法附加旧数据覆盖层，已拒绝更新。" % (n_slots.get("RAMDisk_mode"),))
            _, c_tinfo = validate_unixnu_toml(cur_toml_bytes, allow_legacy_dup_persist=True)
            _, n_tinfo = validate_unixnu_toml(new_toml_bytes)
            cur_rd = (c_tinfo.get("default_initrd") or "").lower()
            new_rds = set(n_tinfo.get("persist_initrds") or [])
            if cur_rd and (not new_rds or new_rds != {cur_rd}):
                raise OtaError("本机已启用持久化，新配置更改了常规 XNU 启动项的 initrd seed 路径（%r -> %r），未经迁移已拒绝更新。" % (cur_rd, sorted(new_rds)))


# ------------------------------------------------------------------ version compare
def _vkey(v):
    parts = [p for p in re.split(r"[._+-]", str(v).strip().lstrip("vV")) if p]
    key = []
    for p in parts:
        if p.isdigit():
            key.append((1, int(p), ""))
        else:
            m = re.match(r"(\d+)(.*)", p)
            if m:
                key.append((1, int(m.group(1)), m.group(2)))
            else:
                key.append((0, 0, p))
    return key


_INT64_MAX = (1 << 63) - 1


def _strict_non_neg_int_field(obj, key, context="manifest"):
    if key not in obj:
        return 0
    val = obj[key]
    if type(val) is not int or val < 0 or val > _INT64_MAX:
        raise OtaError("%s.%s 必须为 0..%d 的整数: %r" % (context, key, _INT64_MAX, val))
    return val


def _strict_version_epoch(obj, context="manifest"):
    return _strict_non_neg_int_field(obj, "version_epoch", context)


def _strict_target_epoch(obj, context="ota-state.json"):
    return _strict_non_neg_int_field(obj, "target_epoch", context)


def _is_forbidden_base_os_cp(cp):
    if cp < 0x20 or (0x7F <= cp <= 0x9F) or (0xD800 <= cp <= 0xDFFF):
        return True
    if cp in (0x061C, 0x200B, 0x200E, 0x200F, 0x2028, 0x2029, 0xFEFF):
        return True
    if (0x202A <= cp <= 0x202E) or (0x2066 <= cp <= 0x2069):
        return True
    return False


def _strict_base_os(obj, context="manifest"):
    if "base_os" not in obj:
        return None
    val = obj["base_os"]
    if (not isinstance(val, str) or not val or val != val.strip()
            or len(val) > 64 or any(_is_forbidden_base_os_cp(ord(ch)) for ch in val)):
        raise OtaError("%s.base_os 必须为 1..64 字符且不含控制字符、不可见格式符或首尾空白的字符串" % context)
    return val


def format_display_version(ver, base_os=None):
    if not ver or ver == "factory":
        return "出厂版本"
    if base_os:
        return "%s · %s" % (ver, base_os)
    return ver


def format_version_for_msg(epoch, ver):
    return "%s (epoch %d)" % (ver, epoch) if epoch > 0 else ver


def compare_version_with_epoch(epoch_a, ver_a, epoch_b, ver_b):
    if epoch_a != epoch_b:
        return -1 if epoch_a < epoch_b else 1
    return compare_versions(ver_a, ver_b)


def compare_versions(a, b):
    ka, kb = _vkey(a), _vkey(b)
    n = max(len(ka), len(kb))
    ka += [(1, 0, "")] * (n - len(ka))
    kb += [(1, 0, "")] * (n - len(kb))
    for x, y in zip(ka, kb):
        if x[0] != y[0]:
            return -1 if x[0] < y[0] else 1
        if (x[1], x[2]) != (y[1], y[2]):
            return -1 if (x[1], x[2]) < (y[1], y[2]) else 1
    return 0


# ------------------------------------------------------------------ macos_esp discovery (internal device + identity + root markers)
class Esp:
    def __init__(self, root, dev=None, mounted_by_us=False, simulated=False):
        self.root = root
        self.dev = dev
        self.mounted_by_us = mounted_by_us
        self.simulated = simulated

    def close(self):
        if self.mounted_by_us and self.dev:
            ur = subprocess.run(["/usr/sbin/diskutil", "unmount", self.dev], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)
            if ur.returncode != 0:
                log("[!] 警告：自动卸载 %s 失败（rc=%d）" % (self.dev, ur.returncode))
            else:
                self.mounted_by_us = False


def _is_reg_file(p):
    return (not os.path.islink(p)) and os.path.isfile(p)


def verify_esp_unixnu_confinement(root, require_unixnu_dir=True):
    """Verify EFI/UniXNU and its subdirectories/targets are real directories/files (no symlink escape)."""
    if not root:
        raise OtaError("ESP 挂载点为空")
    real_root = os.path.realpath(root)
    for drel, required in (
        ("EFI", require_unixnu_dir),
        (UNIXNU, require_unixnu_dir),
        (PAYLOADS, False),
        (PREV_DIR, False),
        (PREV_STAGING_DIR, False),
        (PREV_OLD_DIR, False),
    ):
        dp = os.path.join(root, drel)
        try:
            st = os.lstat(dp)
        except FileNotFoundError:
            if required:
                raise OtaError("ESP 缺少必需目录: " + drel)
            continue
        if not stat.S_ISDIR(st.st_mode):
            raise OtaError("ESP 目录路径非法（禁止符号链接重定向）: " + drel)
        rdp = os.path.realpath(dp)
        expected = os.path.normpath(os.path.join(real_root, drel))
        if rdp != expected:
            raise OtaError("ESP 目录解析超出限定范围: " + drel)
    conf_files = list(WHITELIST) + [VERSION_FILE, STATE_FILE, TOML_PREV, TOML_PREV_STAGING, LICENSES_ESP_REL, BACKUP_META]
    for frel in conf_files + [f + ".ota-tmp" for f in conf_files]:
        fp = os.path.join(root, frel)
        try:
            st = os.lstat(fp)
        except FileNotFoundError:
            continue
        if not stat.S_ISREG(st.st_mode):
            raise OtaError("ESP 目标文件非法（禁止符号链接或非普通文件）: " + frel)


def _is_esp(mp):
    if not mp:
        return False
    verify_esp_unixnu_confinement(mp, require_unixnu_dir=False)
    for rel in (TOML, WHITELIST[3], WHITELIST[0]):
        try:
            st = os.lstat(os.path.join(mp, rel))
        except FileNotFoundError:
            return False
        if not stat.S_ISREG(st.st_mode):
            raise OtaError("无法确认 ESP 标记文件身份: " + rel)
        if st.st_size == 0:
            return False
    return True


def _plist(cmd):
    r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    if r.returncode != 0 or not r.stdout:
        return None
    try:
        return plistlib.loads(r.stdout)
    except Exception:
        return None


_EXTERNAL_BUSES = {"usb", "disk image", "firewire", "thunderbolt", "sd"}
_FAT_FS = {"msdos", "fat32", "fat16", "fat12"}
_EFI_CONTENTS = {"efi", "c12a7328-f81f-11d2-ba4b-00a0c93ec93b"}


def _is_disk_image(info):
    if not info:
        return False
    for key in ("BusProtocol", "MediaName", "IORegistryEntryName", "MediaType", "DeviceTreePath"):
        val = str(info.get(key) or "").lower()
        if "disk image" in val or "diskimage" in val:
            return True
    return False


def _bsd_of(d):
    return str((d or {}).get("DeviceIdentifier") or (d or {}).get("dev") or "")


def _node_is_native_ufs_esp(d, native_devs):
    """True only when this specific node is published by the NativeUfsEsp IOService."""
    if not d:
        return False
    if native_devs is not None:
        bsd = _bsd_of(d)
        return bool(bsd) and bsd in native_devs
    return d.get("IOServiceClass") == "NativeUfsEsp"


def _disk_image_bus_only(d):
    """True when the only disk-image marker on the node is its virtual BusProtocol."""
    bus = str(d.get("BusProtocol") or "").lower()
    if "disk image" not in bus and "diskimage" not in bus:
        return False
    for key in ("MediaName", "IORegistryEntryName", "MediaType", "DeviceTreePath"):
        val = str(d.get(key) or "").lower()
        if "disk image" in val or "diskimage" in val:
            return False
    return True


def _is_internal_chain(info, parents, native_devs=None, candidate_native=False):
    for p in parents:
        if p is None or p.get("Internal") is not True:
            return False
    child_int = info.get("Internal")
    parent_int = parents[0].get("Internal") if parents else None
    if child_int is not True and not (child_int is None and parent_int is True):
        return False
    for d in [info] + list(parents):
        if any(k in d and d[k] is not False for k in ("RemovableMediaOrExternalDevice", "RemovableMedia", "Removable", "Ejectable")):
            return False
    # NativeUfsEsp publishes the shared ESP with BusProtocol="Disk Image" (Virtual Interface).
    # Only a node that is itself NativeUfsEsp (or the candidate verified native through its
    # NativeUfsEsp parent) may carry that virtual bus; any other disk-image node is rejected.
    for idx, d in enumerate([info] + list(parents)):
        node_native = _node_is_native_ufs_esp(d, native_devs) or (idx == 0 and candidate_native)
        bus = str(d.get("BusProtocol") or "").lower()
        if _is_disk_image(d):
            if not (node_native and _disk_image_bus_only(d)):
                return False
        elif bus in _EXTERNAL_BUSES:
            return False
    return True


def _has_esp_identity(info, parents=(), allow_unmounted_unknown_fs=False):
    fs = str(info.get("FilesystemType") or "").lower()
    if fs not in _FAT_FS:
        # An unmounted NativeUfsEsp whole disk reports no FilesystemType; defer the FAT check
        # until after the read-only mount probe. A non-empty non-FAT type is still rejected.
        if not (allow_unmounted_unknown_fs and not fs and not info.get("MountPoint")):
            return False
    for d in [info] + list(parents):
        if not d:
            continue
        media = str(d.get("MediaName") or "").lower()
        vol = str(d.get("VolumeName") or "").lower()
        io_name = str(d.get("IORegistryEntryName") or "").lower()
        content = str(d.get("Content") or "").lower()
        if vol == "macos_esp" or media == "macos_esp" or "macos_esp" in media or "macos_esp" in io_name:
            return True
        if (content in _EFI_CONTENTS or vol in ("esp", "efi", "system") or
                media in ("esp", "efi system partition") or "efi system partition" in media):
            return True
    return False


def _collect_bsd_names(node, out):
    if isinstance(node, dict):
        bn = node.get("BSD Name")
        if isinstance(bn, str) and bn:
            out.add(bn)
        for ch in node.get("IORegistryEntryChildren") or []:
            _collect_bsd_names(ch, out)
    elif isinstance(node, list):
        for item in node:
            _collect_bsd_names(item, out)


def parse_native_ufs_esp_ioreg_plist(plist_bytes):
    """Parse ioreg -p IOService -l -r -c NativeUfsEsp -a XML plist.
    NativeUfsEsp is dynamically allocated via OSTypeAlloc + init(nullptr) (NativeUfs.cpp:3794-3796),
    so macOS ioreg exposes its runtime class as IOObjectClass (not Info.plist IOClass)."""
    if not plist_bytes:
        return set()
    try:
        tree = plistlib.loads(plist_bytes)
    except Exception:
        return set()
    devs = set()
    nodes = tree if isinstance(tree, list) else [tree]
    for node in nodes:
        if not isinstance(node, dict):
            continue
        cls = node.get("IOObjectClass") or node.get("IOClass")
        if cls != "NativeUfsEsp":
            continue
        proto = node.get("Protocol Characteristics") or {}
        if isinstance(proto, dict):
            loc = str(proto.get("Physical Interconnect Location") or "")
            if loc and loc != "Internal":
                continue
        _collect_bsd_names(node, devs)
    return devs


def _native_ufs_esp_bsd_names():
    """Query IORegistry for BSD device names published by NativeUfsEsp (NativeUfs.cpp:3723-3796)."""
    try:
        r = subprocess.run(
            ["/usr/sbin/ioreg", "-p", "IOService", "-l", "-r", "-c", "NativeUfsEsp", "-a"],
            stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=15
        )
        if r.returncode != 0 or not r.stdout:
            return set()
        return parse_native_ufs_esp_ioreg_plist(r.stdout)
    except Exception:
        return set()


def _has_native_ufs_esp_provenance(dev, info, parents, native_devs):
    """Verify device originates from NativeUfsEsp IOService (not a forged internal FAT volume)."""
    if native_devs is not None:
        if dev in native_devs:
            return True
        for p in parents:
            pdi = p.get("DeviceIdentifier") or p.get("dev") or ""
            if pdi and pdi in native_devs:
                return True
        return False
    # Fallback when called with explicit provenance dict (e.g. unit/mock inspection)
    for d in [info] + list(parents):
        if not d:
            continue
        if d.get("IOServiceClass") == "NativeUfsEsp":
            return True
    return False


def _resolve_parent_chain_live(dev, info, cache):
    """Walk ParentWholeDisk to root. Returns None on missing info, cycle, or depth > 8."""
    parents = []
    seen = {dev}
    cur = info
    cur_dev = dev
    for _ in range(8):
        pw = cur.get("ParentWholeDisk")
        if not pw or pw == cur_dev:
            return parents
        if pw in seen:
            return None  # cycle
        seen.add(pw)
        if pw not in cache:
            cache[pw] = _plist(["/usr/sbin/diskutil", "info", "-plist", pw])
        pinfo = cache[pw]
        if pinfo is None:
            return None
        parents.append(pinfo)
        cur = pinfo
        cur_dev = pw
    # Exceeded 8 hops without reaching root
    pw = cur.get("ParentWholeDisk")
    if pw and pw != cur_dev:
        return None
    return parents


def _mounted_filesystem_is_fat(mp_info, dev_info=None):
    """Post-mount FAT check: at least one mounted view reports a FAT type and none reports non-FAT."""
    seen = []
    for d in (mp_info, dev_info):
        if not d:
            continue
        fs = str(d.get("FilesystemType") or "").lower()
        if fs:
            seen.append(fs)
    return bool(seen) and all(fs in _FAT_FS for fs in seen)


def _has_child_partitions(dev, all_disks):
    return any(isinstance(x, str) and x != dev and x.startswith(dev + "s") for x in all_disks)


def _is_esp_for_rollback(mp):
    if _is_esp(mp):
        return True
    failure = None
    for cand in GENERATIONS:
        try:
            os.lstat(os.path.join(mp, cand))
        except FileNotFoundError:
            continue
        try:
            _precheck_backup(mp, cand)
            return True
        except (OSError, OtaError) as e:
            failure = e
    if failure:
        raise failure
    return False


def find_esp(esp_dir=None, read_only=False, for_rollback=False):
    if esp_dir:
        raise OtaError("生产模式下禁止使用 --esp-dir 绕过本机 macos_esp 设备身份验证")

    lst = _plist(["/usr/sbin/diskutil", "list", "-plist"])
    if not lst:
        raise OtaError("无法枚举本机磁盘列表（diskutil list 失败），已中止。")
    all_disks = lst.get("AllDisks", [])
    native_devs = _native_ufs_esp_bsd_names()
    parent_cache = {}
    candidates = []
    handed_off = False
    try:
        inspect_failures = []
        cleanup_failures = []
        for dev in all_disks:
            info = _plist(["/usr/sbin/diskutil", "info", "-plist", dev])
            if not info:
                inspect_failures.append(dev)
                continue
            parents = _resolve_parent_chain_live(dev, info, parent_cache)
            if parents is None:
                inspect_failures.append(dev)
                continue
            is_native = _has_native_ufs_esp_provenance(dev, info, parents, native_devs)
            if not is_native:
                continue
            # A native whole media node with child partitions is a container; the shared-ESP
            # NativeUfsEsp whole disk (no children, e.g. /dev/disk0 WINESP) is itself the volume.
            is_whole = (info["WholeDisk"] is True if isinstance(info.get("WholeDisk"), bool)
                        else info.get("Whole") is True)
            if is_whole and _has_child_partitions(dev, all_disks):
                continue
            if (not _is_internal_chain(info, parents, native_devs, is_native) or
                    not _has_esp_identity(info, parents, allow_unmounted_unknown_fs=is_native)):
                inspect_failures.append(dev)
                continue
            mp = info.get("MountPoint") or ""
            was_mounted = bool(mp)
            # Track temporary read-only mounts so any exception/interrupt still releases them.
            temp_owned = False
            transferred = False

            def _unmount_temp():
                # Returns True only when the temporary mount was actually released.
                ur = subprocess.run(["/usr/sbin/diskutil", "unmount", dev], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                if ur.returncode != 0:
                    log("[!] 警告：临时挂载 %s 卸载失败（rc=%d）" % (dev, ur.returncode))
                    return False
                return True

            try:
                if not mp:
                    # Always mount read-only during discovery so non-target or ambiguous partitions are never mounted writable.
                    mcmd = ["/usr/sbin/diskutil", "mount", "readOnly", dev]
                    rr = subprocess.run(mcmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                    if rr.returncode != 0:
                        inspect_failures.append("%s(mount rc=%d)" % (dev, rr.returncode))
                        continue
                    temp_owned = True
                    info2 = _plist(["/usr/sbin/diskutil", "info", "-plist", dev]) or {}
                    mp = info2.get("MountPoint") or ""
                    if not mp:
                        if _unmount_temp():
                            temp_owned = False
                        else:
                            cleanup_failures.append(dev)
                        inspect_failures.append(dev)
                        continue
                # Re-verify mountpoint <-> BSD device binding after mount
                mp_info = _plist(["/usr/sbin/diskutil", "info", "-plist", mp])
                if not mp_info or mp_info.get("DeviceIdentifier") != dev or mp_info.get("MountPoint") != mp:
                    if temp_owned:
                        if _unmount_temp():
                            temp_owned = False
                        else:
                            cleanup_failures.append(dev)
                    inspect_failures.append(dev)
                    continue
                # Post-mount: the mounted volume must be FAT, whether mounted by us or already mounted.
                dev_after = info2 if not was_mounted else info
                if not _mounted_filesystem_is_fat(mp_info, dev_after):
                    if temp_owned:
                        if _unmount_temp():
                            temp_owned = False
                        else:
                            cleanup_failures.append(dev)
                    inspect_failures.append(dev)
                    continue
                matched = False
                try:
                    matched = (_is_esp_for_rollback(mp) if for_rollback else _is_esp(mp))
                except Exception:
                    inspect_failures.append(dev)
                    matched = False
                if matched:
                    candidates.append(Esp(mp, dev=dev, mounted_by_us=not was_mounted))
                    transferred = True
                elif temp_owned:
                    if _unmount_temp():
                        temp_owned = False
                    else:
                        cleanup_failures.append(dev)
            finally:
                if temp_owned and not transferred:
                    if _unmount_temp():
                        temp_owned = False
                    elif dev not in cleanup_failures:
                        cleanup_failures.append(dev)
        if cleanup_failures:
            for c in candidates:
                c.close()
            raise OtaError("无法卸载临时只读挂载的分区（%s），为防止挂载泄漏已中止，未写入任何文件。" % ", ".join(cleanup_failures))
        if inspect_failures and candidates:
            for c in candidates:
                c.close()
            raise OtaError("存在无法完成身份验证的磁盘或候选分区（%s），无法确认目标唯一性。已中止，未写入任何文件。" % ", ".join(inspect_failures))

        if len(candidates) == 0:
            extra = ("（检查失败：%s）" % ", ".join(inspect_failures)) if inspect_failures else ""
            raise OtaError("未找到本机 NativeUfsEsp macos_esp 分区（需由 NativeUfsEsp 驱动发布、内部非外接 FAT 分区且包含 EFI/UniXNU/unixnu.toml 与 kernel.macho.vroot）%s。请确认 ShengUfs 已把 macos_esp 暴露为可写磁盘：diskutil list" % extra)
        if len(candidates) > 1:
            desc = ", ".join("%s(%s)" % (c.dev, c.root) for c in candidates)
            for c in candidates:
                c.close()
            raise OtaError("检测到多个候选内部 ESP 分区（%s），无法唯一确认目标 macos_esp。已中止，未写入任何文件。" % desc)
        chosen = candidates[0]
        try:
            verify_esp_unixnu_confinement(chosen.root, require_unixnu_dir=True)
            if (not read_only) and chosen.mounted_by_us and chosen.dev:
                ur = subprocess.run(["/usr/sbin/diskutil", "unmount", chosen.dev], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                if ur.returncode != 0:
                    raise OtaError("无法将已确认的 ESP 分区 %s 从只读切换为可写（卸载失败 rc=%d）" % (chosen.dev, ur.returncode))
                chosen.mounted_by_us = False
                rr = subprocess.run(["/usr/sbin/diskutil", "mount", chosen.dev], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
                if rr.returncode != 0:
                    raise OtaError("无法以可写方式重新挂载已确认的 ESP 分区 %s（rc=%d）" % (chosen.dev, rr.returncode))
                chosen.mounted_by_us = True
                info_rw = _plist(["/usr/sbin/diskutil", "info", "-plist", chosen.dev]) or {}
                mp_rw = info_rw.get("MountPoint") or ""
                mp_rw_info = _plist(["/usr/sbin/diskutil", "info", "-plist", mp_rw]) if mp_rw else None
                if not mp_rw or not mp_rw_info or mp_rw_info.get("DeviceIdentifier") != chosen.dev or mp_rw_info.get("MountPoint") != mp_rw:
                    raise OtaError("以可写方式重新挂载 ESP 分区 %s 后绑定校验失败，已中止。" % chosen.dev)
                if not _mounted_filesystem_is_fat(mp_rw_info, info_rw):
                    raise OtaError("以可写方式重新挂载 ESP 分区 %s 后文件系统不是 FAT，已中止。" % chosen.dev)
                # Re-run provenance, parent-chain, internal-chain and ESP identity checks on fresh metadata.
                native_rw = _native_ufs_esp_bsd_names()
                parents_rw = _resolve_parent_chain_live(chosen.dev, info_rw, {})
                native_ok_rw = parents_rw is not None and _has_native_ufs_esp_provenance(chosen.dev, info_rw, parents_rw, native_rw)
                if (info_rw.get("DeviceIdentifier") != chosen.dev or not native_ok_rw or
                        not _is_internal_chain(info_rw, parents_rw, native_rw, native_ok_rw) or
                        not _has_esp_identity(info_rw, parents_rw) or
                        not (_is_esp_for_rollback(mp_rw) if for_rollback else _is_esp(mp_rw))):
                    raise OtaError("以可写方式重新挂载 ESP 分区 %s 后设备身份复验失败，已中止。" % chosen.dev)
                chosen.root = mp_rw
                verify_esp_unixnu_confinement(chosen.root, require_unixnu_dir=True)
        except Exception:
            chosen.close()
            raise
        handed_off = True
        return chosen
    finally:
        if not handed_off:
            for c in candidates:
                c.close()


# ------------------------------------------------------------------ helpers
def read_json(path, default=None):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return json.load(f)
    except Exception:
        return default


def write_json_atomic(path, obj):
    tmp = path + ".ota-tmp"
    flags = os.O_WRONLY | os.O_CREAT | os.O_TRUNC | getattr(os, "O_NOFOLLOW", 0)
    fd = os.open(tmp, flags, 0o644)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            json.dump(obj, f, indent=2, ensure_ascii=False, sort_keys=True)
            f.write("\n")
            f.flush()
            os.fsync(f.fileno())
    except Exception:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise
    os.replace(tmp, path)
    fsync_dir(os.path.dirname(os.path.abspath(path)))


def installed_version_strict(esp_root):
    """Distinguish missing ota-version.json (None = factory) from corrupt/unreadable file (raises OtaError)."""
    p = os.path.join(esp_root, VERSION_FILE)
    try:
        st = os.lstat(p)
    except FileNotFoundError:
        return None
    except OSError as e:
        raise OtaError("无法检查本机版本文件 %s（%s），为防止绕过降级保护已拒绝更新。" % (VERSION_FILE, e))
    if not stat.S_ISREG(st.st_mode):
        raise OtaError("本机版本文件 %s 不是普通文件，无法确认当前版本，已拒绝自动更新。" % VERSION_FILE)
    try:
        with open(p, "r", encoding="utf-8") as f:
            obj = json.load(f)
    except Exception as e:
        raise OtaError("本机版本文件 %s 已损坏或无法读取（%s），为防止绕过降级保护已拒绝更新。" % (VERSION_FILE, e))
    ver = obj.get("version") if isinstance(obj, dict) else None
    if not isinstance(ver, str) or not VERSION_RE.fullmatch(ver) or ver.strip().lower() == "factory":
        raise OtaError("本机版本文件 %s 的 version 字段非法或使用了保留名 'factory'，为防止绕过降级保护已拒绝更新。" % VERSION_FILE)
    _strict_version_epoch(obj, VERSION_FILE)
    _strict_base_os(obj, VERSION_FILE)
    return obj


def _precheck_target_paths(esp_root):
    """Reject any symlink, directory, or non-regular file at any whitelisted target or metadata path BEFORE mutating ESP."""
    targets = WHITELIST + [LICENSES_ESP_REL, VERSION_FILE, STATE_FILE, TOML_PREV, TOML_PREV_STAGING, BACKUP_META]
    for rel in targets + [t + ".ota-tmp" for t in targets]:
        p = os.path.join(esp_root, rel)
        try:
            st = os.lstat(p)
        except FileNotFoundError:
            continue
        except OSError as e:
            raise OtaError("无法检查目标路径 %s（%s），已中止更新。" % (rel, e))
        if not stat.S_ISREG(st.st_mode):
            raise OtaError("目标路径 %s 不是普通文件（可能是目录或符号链接），为防止半更新与回退失败已拒绝操作。" % rel)


def installed_version(esp_root):
    v = read_json(os.path.join(esp_root, VERSION_FILE))
    return v


def copy_fsync(src, dst):
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    tmp = dst + ".ota-tmp"
    flags = os.O_WRONLY | os.O_CREAT | os.O_TRUNC | getattr(os, "O_NOFOLLOW", 0)
    try:
        in_fd = os.open(src, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
        try:
            if not stat.S_ISREG(os.fstat(in_fd).st_mode):
                raise OtaError("待复制源文件不是普通文件: %s" % src)
            fi = os.fdopen(in_fd, "rb")
        except Exception:
            os.close(in_fd)
            raise
        out_fd = os.open(tmp, flags, 0o644)
        try:
            fo = os.fdopen(out_fd, "wb")
        except Exception:
            os.close(out_fd)
            fi.close()
            raise
        with fi, fo:
            shutil.copyfileobj(fi, fo, 1 << 20)
            fo.flush()
            os.fsync(fo.fileno())
        os.replace(tmp, dst)
    except Exception:
        try:
            if os.path.lexists(tmp):
                os.unlink(tmp)
        except OSError:
            pass
        raise
    fsync_dir(os.path.dirname(os.path.abspath(dst)))


def fsync_dir(path):
    fd = os.open(path, os.O_RDONLY)
    try:
        os.fsync(fd)
    except OSError as e:
        if e.errno in (errno.EINVAL, errno.ENOTSUP, getattr(errno, "EOPNOTSUPP", errno.ENOTSUP)):
            log("[!] 目录 %s 文件系统不支持目录 fsync（errno=%d），回退到全局 sync" % (path, e.errno))
            do_sync()
        else:
            raise OtaError("目录同步失败（%s）: %s" % (path, e))
    finally:
        os.close(fd)


def do_sync():
    r = subprocess.run(["/bin/sync"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if r.returncode != 0:
        raise OtaError("/bin/sync 执行失败（退出码 %d）" % r.returncode)


def hashes_of(esp_root, rels):
    out = {}
    for rel in rels:
        p = os.path.join(esp_root, rel)
        out[rel] = sha256_file(p) if os.path.isfile(p) else None
    return out


# ------------------------------------------------------------------ archive
def extract_and_verify(tar_bytes, manifest, workdir):
    """Safely extract whitelist members into workdir and verify sha256. Returns dict rel->path."""
    expected = manifest["files"]
    got = {}
    # The publisher writes only short, regular USTAR members. Parse and copy
    # the same stream, counting header, payload, padding and end records.
    try:
        with gzip.GzipFile(fileobj=io.BytesIO(tar_bytes), mode="rb") as stream:
            remaining = TARBALL_MAX_BYTES

            def take(count, exact=True):
                nonlocal remaining
                data = stream.read(min(count, remaining + 1))
                remaining -= len(data)
                if remaining < 0:
                    raise OtaError("OTA 归档展开后超过 512 MiB 上限")
                if exact and len(data) != count:
                    raise OtaError("OTA 归档截断")
                return data

            def octal(raw):
                field = raw.strip(b"\0 ")
                if not field or any(c not in b"01234567" for c in field):
                    raise OtaError("OTA 归档字段非法")
                return int(field, 8)

            while True:
                header = take(512)
                if not any(header):
                    if any(take(512)):
                        raise OtaError("OTA 归档结束标记非法")
                    while True:
                        tail = take(65536, False)
                        if not tail:
                            break
                        if any(tail):
                            raise OtaError("OTA 归档尾部存在多余数据")
                    break
                if (header[156] not in (0, 48) or any(header[345:500])
                        or header[257:263] != b"ustar\0"):
                    raise OtaError("OTA 仅支持普通 USTAR 文件，不支持 PAX 或其他扩展")
                if octal(header[148:156]) != sum(header[:148] + b" " * 8 + header[156:]):
                    raise OtaError("OTA 归档头校验失败")
                name = header[:100].rstrip(b"\0").decode("ascii")
                if os.path.basename(name) in PROTECTED_BASENAMES:
                    raise OtaError("OTA 包中包含受保护文件 %s" % name)
                if name not in expected or name not in WHITELIST + [LICENSES] or name in got:
                    raise OtaError("OTA 包文件非法或重复: %s" % name)
                size = octal(header[124:136])
                if size != expected[name]["size"] or size > remaining:
                    raise OtaError("文件 %s 大小与 manifest 不符或超过上限" % name)
                dst = os.path.join(workdir, name)
                os.makedirs(os.path.dirname(dst), exist_ok=True)
                with open(dst, "xb") as fo:
                    left = size
                    while left:
                        chunk = take(min(65536, left))
                        fo.write(chunk)
                        left -= len(chunk)
                take((-size) % 512)
                if sha256_file(dst) != expected[name]["sha256"]:
                    raise OtaError("文件 %s 的 SHA-256 与已签名 manifest 不符，已拒绝安装" % name)
                got[name] = dst
    except (OSError, EOFError, zlib.error, UnicodeError) as e:
        raise OtaError("OTA 压缩包无法解压: %s" % e)
    for name in expected:
        if name not in got:
            raise OtaError("OTA 包缺少 manifest 列出的文件: %s" % name)
    for name in REQUIRED:
        if name not in got:
            raise OtaError("OTA 包缺少必需文件: %s" % name)
        sz = os.path.getsize(got[name])
        if sz == 0:
            raise OtaError("OTA 包必需核心文件为空（0 字节，EFI 将拒绝启动）: %s" % name)
        if name.endswith("kernel.macho"):
            kerr = validate_kernel_macho(got[name])
            if kerr:
                raise OtaError("OTA 包内核校验失败: %s" % kerr)
        if name.endswith(".trustcache"):
            tcerr = validate_trustcache(got[name])
            if tcerr:
                raise OtaError("OTA 包 trustcache 校验失败: %s" % tcerr)
        if name.endswith(".adt") and sz > ADT_MAX_BYTES:
            raise OtaError("OTA 包 kernel.macho.adt 超过 EFI 16 MiB 上限: %d B" % sz)
    verr = validate_vroot_file(got["EFI/UniXNU/Payloads/kernel.macho.vroot"])
    if verr:
        raise OtaError("OTA 包 vroot 校验失败: %s" % verr)
    adt_slots, adt_err = parse_adt_slots(got["EFI/UniXNU/Payloads/kernel.macho.adt"])
    if adt_err:
        raise OtaError("OTA 包 ADT 校验失败: %s" % adt_err)
    if not adt_slots.get("TrustCache"):
        raise OtaError("OTA 包 kernel.macho.adt 缺少 /chosen/memory-map/TrustCache 槽位（EFI 将拒绝启动）")
    if not adt_slots.get("RootPolicies"):
        raise OtaError("OTA 包 kernel.macho.adt 缺少 /chosen/memory-map/RootPolicies 槽位（EFI 将拒绝启动）")
    with open(got[TOML], "rb") as f:
        errs, tinfo = validate_unixnu_toml(f.read())
    if errs:
        raise OtaError("OTA 包中的 unixnu.toml 校验失败：\n  - " + "\n  - ".join(errs))
    rd_err = validate_initrd_with_adt(got["EFI/UniXNU/Payloads/kernel.macho.adt"], bool(tinfo.get("default_has_initrd")))
    if rd_err:
        raise OtaError("OTA 包 initrd/ADT 校验失败: %s" % rd_err)
    if sha256_file(got["EFI/UniXNU/Payloads/kernel.macho.vroot"]) != manifest["required_vroot_sha256"]:
        raise OtaError("manifest 的 required_vroot_sha256 与包内 kernel.macho.vroot 不一致")
    return got


def download_tarball(cfg, manifest):
    t = manifest["tarball"]
    urls = tarball_url_candidates(cfg, manifest)
    errors = []
    for u in urls:
        try:
            data = http_get(u, cfg, max_bytes=int(t["size"]) + 4096)
        except Exception as e:  # noqa: BLE001
            errors.append("%s -> %s" % (u, e))
            continue
        if len(data) != int(t["size"]) or hashlib.sha256(data).hexdigest() != t["sha256"]:
            errors.append("%s -> SHA-256/大小与已签名 manifest 不符" % u)
            log("[!] %s 下载的 OTA 包校验失败，尝试下一个地址" % u)
            continue
        return data, u
    raise OtaError("OTA 包下载或校验失败：\n  " + "\n  ".join(errors or ["(manifest 与配置中都没有下载地址)"]))


# ------------------------------------------------------------------ notify
def notify_dialog(title, message, buttons, default=None):
    if os.environ.get("UNIXNU_OTA_NO_GUI") == "1":
        log("[notify] %s: %s" % (title, message), quiet=True)
        return None
    btns = ", ".join('"%s"' % b for b in buttons)
    script = 'display dialog "%s" with title "%s" buttons {%s}%s giving up after 600' % (
        message.replace("\\", "\\\\").replace('"', '\\"').replace("\n", "\\n"),
        title.replace('"', '\\"'), btns,
        (' default button "%s"' % default) if default else "")
    try:
        r = subprocess.run(["/usr/bin/osascript", "-e", script], stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=900)
        out = r.stdout.decode("utf-8", "replace")
        m = re.search(r"button returned:(.*?)(, gave up:|$)", out)
        return m.group(1).strip() if m else None
    except Exception:
        return None


def request_reboot():
    subprocess.run(["/usr/bin/osascript", "-e", 'tell application "System Events" to restart'],
                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


# ------------------------------------------------------------------ commands
def _default_shared_lock_path():
    try:
        try:
            os.mkdir(SHARED_LOCK_DIR, 0o755)
        except FileExistsError:
            pass
        st = os.lstat(SHARED_LOCK_DIR)
        if not stat.S_ISDIR(st.st_mode):
            raise OtaError("共享更新锁目录非法")
        if st.st_uid == os.geteuid():
            os.chmod(SHARED_LOCK_DIR, 0o755)
        if os.lstat(SHARED_LOCK_DIR).st_mode & 0o022:
            raise OtaError("共享更新锁目录权限不安全")
        return os.path.join(SHARED_LOCK_DIR, "ota.lock")
    except OSError as e:
        raise OtaError("无法初始化共享更新锁目录: %s" % e)


class UpdateLock:
    def __init__(self, path=None):
        self.path = path or _default_shared_lock_path()
        self.fd = None

    def __enter__(self):
        parent = os.path.dirname(os.path.abspath(self.path))
        shared = parent == SHARED_LOCK_DIR
        try:
            flags = os.O_RDWR | os.O_NOFOLLOW | os.O_NONBLOCK
            try:
                self.fd = os.open(self.path, flags | os.O_CREAT | os.O_EXCL, 0o666 if shared else 0o600)
            except FileExistsError:
                self.fd = os.open(self.path, flags)
            st = os.fstat(self.fd)
            if not stat.S_ISREG(st.st_mode) or st.st_nlink != 1:
                raise OtaError("更新锁文件非法")
            if shared and st.st_uid == os.geteuid():
                os.fchmod(self.fd, 0o666)
            if shared and os.fstat(self.fd).st_mode & 0o666 != 0o666:
                raise OtaError("共享更新锁文件权限不足")
            try:
                fcntl.flock(self.fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                raise OtaError("另一个 UniXNU OTA 更新或回退任务正在运行，请等待其完成后重试。")
            if not os.path.samestat(st, os.lstat(self.path)):
                raise OtaError("更新锁文件已改变")
        except (OSError, OtaError) as e:
            if self.fd is not None:
                os.close(self.fd)
                self.fd = None
            if isinstance(e, OtaError):
                raise
            raise OtaError("无法打开更新锁文件 %s: %s" % (self.path, e))
        return self

    def __exit__(self, *exc):
        if self.fd is not None:
            try:
                fcntl.flock(self.fd, fcntl.LOCK_UN)
            finally:
                os.close(self.fd)
                self.fd = None


def _has_any_valid_backup_candidate(root):
    try:
        directory, meta, *_ = _restore_plan(root, _read_state_strict(root))
        return directory, meta
    except (OtaError, OSError):
        return None, None


def cmd_check(a, cfg):
    with UpdateLock():
        m = fetch_verified_manifest(cfg)
        esp_err = None
        try:
            esp = find_esp(getattr(a, "esp_dir", None), read_only=True)
        except OtaError as e:
            esp = None
            esp_err = str(e)
        try:
            m_epoch = _strict_version_epoch(m, "manifest")
            m_base_os = _strict_base_os(m, "manifest")
            log("[OK] manifest 签名验证通过（来源 %s）" % m["_source_url"])
            log("     最新版本: %s (%s)  发布时间: %s" % (format_display_version(m["version"], m_base_os), m.get("channel", ""), m.get("published_at", "")))
            if m.get("notes"):
                log("     更新说明: %s" % m["notes"])
            if esp is None:
                log("[!] 未能确认本机 macos_esp（%s），无法判断是否可安装更新。" % esp_err)
                if a.json:
                    print(json.dumps({"latest": m["version"], "latest_epoch": m_epoch, "latest_base_os": m_base_os,
                                      "installed": None, "installed_epoch": 0, "installed_base_os": None,
                                      "esp_detected": False, "esp_error": esp_err, "update_available": False}, ensure_ascii=False))
                return 2
            cur = installed_version_strict(esp.root)
            state = _read_state_strict(esp.root)
            _verify_version_state_consistency(esp.root, state, cur)
            if (state or {}).get("phase") in ("backing_up", "writing", "rolling_back"):
                raise OtaError("存在未完成的 OTA 事务，无法判断更新状态")
            curv = (cur or {}).get("version")
            cur_epoch = _strict_version_epoch(cur, VERSION_FILE) if cur else 0
            cur_base_os = _strict_base_os(cur, VERSION_FILE) if cur else None
            log("     当前版本: %s" % (format_display_version(curv, cur_base_os) if curv else "未知（尚未通过 OTA 安装过，视为出厂版本）"))
            newer = curv is None or compare_version_with_epoch(m_epoch, m["version"], cur_epoch, curv) > 0
            if a.json:
                print(json.dumps({"latest": m["version"], "latest_epoch": m_epoch, "latest_base_os": m_base_os,
                                  "installed": curv, "installed_epoch": cur_epoch, "installed_base_os": cur_base_os,
                                  "esp_detected": True, "update_available": newer}, ensure_ascii=False))
            elif newer:
                log("[*] 有可用更新。运行: unixnu-ota.py update")
            else:
                log("[*] 已是最新版本。")
            return 0 if not newer else 10
        finally:
            if esp:
                esp.close()


def cmd_status(a, cfg):
    with UpdateLock():
        esp = find_esp(getattr(a, "esp_dir", None), read_only=True)
        try:
            print("macos_esp: %s" % esp.root)
            print("ota-version.json: %s" % json.dumps(installed_version_strict(esp.root), ensure_ascii=False))
            cand, meta = _has_any_valid_backup_candidate(esp.root)
            print("可回退备份: %s" % ("有（目录 %s，备份于 %s，版本 %s）" % (cand, meta.get("created_at"), meta.get("previous_version")) if meta else "无"))
            for rel, h in hashes_of(esp.root, WHITELIST + ["EFI/UniXNU/Payloads/scratch-data.img"]).items():
                print("  %-52s %s" % (rel, h))
            return 0
        finally:
            esp.close()


def _read_state_strict(root):
    """Distinguish missing state (None) from corrupt/unreadable state (raises OtaError)."""
    p = os.path.join(root, STATE_FILE)
    try:
        st = os.lstat(p)
    except FileNotFoundError:
        return None
    except OSError as e:
        raise OtaError("无法检查更新状态文件 %s（%s），为保护原始备份已中止操作。" % (STATE_FILE, e))
    if not stat.S_ISREG(st.st_mode):
        raise OtaError("更新状态文件 %s 不是普通文件，为保护原始备份已中止操作。" % STATE_FILE)
    try:
        with open(p, "r", encoding="utf-8") as f:
            obj = json.load(f)
    except Exception as e:
        raise OtaError("检测到损坏的更新状态文件 %s（%s），为保护原始备份已中止操作。请先执行回退或导出诊断日志。" % (STATE_FILE, e))
    if not isinstance(obj, dict) or obj.get("phase") not in ("backing_up", "writing", "rolling_back", "complete", "rolled_back", "rolled_back_factory"):
        raise OtaError("检测到无效的更新状态文件 %s，为保护原始备份已中止操作。" % STATE_FILE)
    phase = obj["phase"]
    tv = obj.get("target_version")
    ms = obj.get("manifest_sha256")
    if phase in ("backing_up", "writing", "complete", "rolled_back"):
        if not isinstance(tv, str) or not VERSION_RE.fullmatch(tv) or tv.lower() == "factory":
            raise OtaError("更新状态文件 %s（phase=%s）缺少有效的 target_version，已中止操作。" % (STATE_FILE, phase))
        if not isinstance(ms, str) or not _HEX64_RE.match(ms):
            raise OtaError("更新状态文件 %s（phase=%s）缺少有效的 manifest_sha256，已中止操作。" % (STATE_FILE, phase))
    elif phase in ("rolling_back", "rolled_back_factory"):
        if not isinstance(tv, str) or not tv.strip():
            raise OtaError("更新状态文件 %s（phase=%s）缺少有效的 target_version，已中止操作。" % (STATE_FILE, phase))
        if not isinstance(ms, str) or (ms != "manual-rollback" and not _HEX64_RE.match(ms)):
            raise OtaError("更新状态文件 %s（phase=%s）缺少有效的 manifest_sha256，已中止操作。" % (STATE_FILE, phase))
    st_schema = obj.get("schema_version")
    if "schema_version" in obj and (type(st_schema) is not int or st_schema not in (1, 2)):
        raise OtaError("更新状态文件 %s 的 schema_version=%r 非法，已中止操作。" % (STATE_FILE, st_schema))
    _strict_target_epoch(obj, STATE_FILE)
    tx_id = obj.get("tx_id")
    if "tx_id" in obj and (not isinstance(tx_id, str) or not tx_id.strip()):
        raise OtaError("更新状态文件 %s 的 tx_id 非法，已中止操作。" % STATE_FILE)
    if phase == "rolling_back" and (not VERSION_RE.fullmatch(tv) or (tv.lower() == "factory" and tv != "factory")
                                    or (st_schema == 2 and not _HEX64_RE.fullmatch(ms))):
        raise OtaError("rolling_back 的 target_version 或 manifest_sha256 非法")
    for field in ("history_sha256", "backup_sha256"):
        if field in obj and not (field == "history_sha256" and obj[field] == ""):
            if not isinstance(obj[field], str) or not _HEX64_RE.fullmatch(obj[field]):
                raise OtaError("ota-state.json 的 %s 非法" % field)
    if st_schema == 2 and phase != "rolled_back_factory" and not tx_id:
        raise OtaError("更新状态文件 %s（schema_version=2, phase=%s）缺少必需的 tx_id，已中止操作。" % (STATE_FILE, phase))
    return obj


def _esp_free_bytes(root):
    return shutil.disk_usage(root).free


def _write_state(root, phase, target_version=None, manifest_sha256=None, written=None, tx_id=None, **extra):
    obj = {
        "schema_version": 2,
        "phase": phase,
        "version": target_version, "target_version": target_version,
        "manifest_sha256": manifest_sha256,
        "written_files": list(written or []),
        "updated_at": _dt.datetime.now().astimezone().isoformat(timespec="seconds"),
    }
    if tx_id is not None:
        obj["tx_id"] = tx_id
    obj.update(extra)
    write_json_atomic(os.path.join(root, STATE_FILE), obj)


def _clear_state(root):
    p = os.path.join(root, STATE_FILE)
    if os.path.exists(p) or os.path.islink(p):
        if not _is_reg_file(p):
            raise OtaError("状态文件 %s 不是普通文件，拒绝删除" % STATE_FILE)
        try:
            os.unlink(p)
            fsync_dir(os.path.dirname(os.path.abspath(p)))
        except OSError as e:
            raise OtaError("清理状态文件 %s 失败: %s" % (STATE_FILE, e))


BACKUP_MAX_FILE_BYTES = 256 * 1024 * 1024
BACKUP_MAX_TOTAL_BYTES = 512 * 1024 * 1024


def _backup_raw_name(rel):
    return "unixnu.toml" if rel == TOML else os.path.basename(rel)


def _backup_gz_name(rel):
    return _backup_raw_name(rel) + ".gz"


def _backup_gz_path(root, rel, backup_dir_rel=PREV_DIR):
    return os.path.join(root, backup_dir_rel, _backup_gz_name(rel))


def _backup_is_gzip(meta):
    if "format" not in meta:
        if "compressed_files" in meta:
            raise OtaError("备份元数据缺少 format=gzip 但包含 compressed_files，已拒绝")
        return False
    fmt = meta["format"]
    if not isinstance(fmt, str):
        raise OtaError("备份元数据 format 字段类型非法")
    if fmt == "raw":
        if "compressed_files" in meta:
            raise OtaError("备份元数据 format=raw 不应包含 compressed_files，已拒绝")
        return False
    if fmt == "gzip":
        if type(meta.get("schema_version")) is not int or meta["schema_version"] != 2:
            raise OtaError("gzip 备份必须使用 schema_version=2，已拒绝")
        return True
    raise OtaError("不支持的备份格式: %s" % fmt)


MANAGED_OTA_TMPS = [rel + ".ota-tmp" for rel in WHITELIST + [LICENSES_ESP_REL, TOML_PREV, VERSION_FILE, STATE_FILE]]


def _abandoned_tmp_bytes(root, remove=False):
    total = 0
    synced = set()
    for rel in MANAGED_OTA_TMPS:
        p = os.path.join(root, rel)
        try:
            st = os.lstat(p)
        except OSError:
            continue
        if not stat.S_ISREG(st.st_mode):
            continue
        total += st.st_size
        if remove:
            try:
                os.unlink(p)
            except OSError as e:
                raise OtaError("清理残留临时文件失败: %s (%s)" % (rel, e))
            d = os.path.dirname(os.path.abspath(p))
            if d not in synced:
                fsync_dir(d)
                synced.add(d)
    return total


def _prepare_empty_private_dir(d):
    try:
        st = os.lstat(d)
    except FileNotFoundError:
        os.makedirs(d, mode=0o700, exist_ok=True)
        return
    if not stat.S_ISDIR(st.st_mode):
        raise OtaError("临时目录路径不是目录: %s" % d)
    os.chmod(d, 0o700)
    for item in os.listdir(d):
        p = os.path.join(d, item)
        if os.path.isdir(p) and not os.path.islink(p):
            shutil.rmtree(p)
        else:
            os.unlink(p)


def _forward_and_rollback_peak_bytes(order, old_info, new_info, cur_toml_prev_sz, old_toml_sz, lic_old, lic_new, cur_info=None, lic_cur=None):
    cum_net = 0
    fwd_peak = 0
    if old_toml_sz > 0:
        fwd_peak = max(fwd_peak, old_toml_sz)
        cum_net += old_toml_sz - cur_toml_prev_sz
    rb_order = [r for r in WHITELIST if r != TOML] + [LICENSES_ESP_REL, TOML]
    cur_state = {
        r: ((lic_cur if lic_cur is not None else lic_old) if r == LICENSES_ESP_REL
            else ((cur_info or {}).get(r) if cur_info is not None else old_info.get(r, (None, 0))))
        for r in rb_order
    }
    max_rb_req = 0

    def eval_rb():
        nonlocal max_rb_req
        r_cum = 0
        r_peak = 0
        for r in rb_order:
            target = lic_old if r == LICENSES_ESP_REL else old_info.get(r, (None, 0))
            cur = cur_state.get(r, (None, 0))
            if target[0] is None:
                r_cum -= cur[1]
                continue
            if cur[0] == target[0]:
                continue
            r_peak = max(r_peak, r_cum + target[1])
            r_cum += target[1] - cur[1]
        if r_peak > 0:
            max_rb_req = max(max_rb_req, cum_net + r_peak)

    eval_rb()
    for rel in order:
        ni = new_info.get(rel)
        if not ni or ni[0] is None:
            continue
        cur = cur_state.get(rel, (None, 0))
        fwd_peak = max(fwd_peak, cum_net + ni[1])
        cum_net += ni[1] - cur[1]
        cur_state[rel] = ni
        eval_rb()
    if lic_new and lic_new[0] is not None:
        cur = cur_state.get(LICENSES_ESP_REL, (None, 0))
        fwd_peak = max(fwd_peak, cum_net + lic_new[1])
        cum_net += lic_new[1] - cur[1]
        cur_state[LICENSES_ESP_REL] = lic_new
        eval_rb()
    return fwd_peak, max_rb_req, cum_net


def _dir_tree_bytes(path):
    total = 0
    try:
        st = os.lstat(path)
    except OSError:
        return 0
    if not stat.S_ISDIR(st.st_mode):
        return 0
    for dp, _, fns in os.walk(path, followlinks=False):
        for fn in fns:
            try:
                cst = os.lstat(os.path.join(dp, fn))
                if stat.S_ISREG(cst.st_mode):
                    total += cst.st_size
            except OSError:
                continue
    return total


def _gzip_compress_atomic(src, dst):
    dst_dir = os.path.dirname(os.path.abspath(dst))
    os.makedirs(dst_dir, exist_ok=True)
    tmp = dst + ".ota-tmp"
    flags = os.O_WRONLY | os.O_CREAT | os.O_TRUNC | getattr(os, "O_NOFOLLOW", 0)
    try:
        in_fd = os.open(src, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
        try:
            if not stat.S_ISREG(os.fstat(in_fd).st_mode):
                raise OtaError("待压缩路径不是普通文件: %s" % src)
            fi = os.fdopen(in_fd, "rb")
        except Exception:
            os.close(in_fd)
            raise
        fd = os.open(tmp, flags, 0o644)
        try:
            raw_f = os.fdopen(fd, "wb")
        except Exception:
            os.close(fd)
            fi.close()
            raise
        with fi, raw_f:
            with gzip.GzipFile(filename="", mode="wb", fileobj=raw_f, compresslevel=6, mtime=0) as gz:
                for chunk in iter(lambda: fi.read(65536), b""):
                    gz.write(chunk)
            raw_f.flush()
            os.fsync(raw_f.fileno())
        sz = os.path.getsize(tmp)
        if sz <= 0:
            raise OtaError("压缩文件校验失败: %s" % tmp)
        h = sha256_file(tmp)
        os.replace(tmp, dst)
    except Exception:
        try:
            if os.path.lexists(tmp):
                os.unlink(tmp)
        except OSError:
            pass
        raise
    fsync_dir(dst_dir)
    return h, sz


def _gunzip_atomic(src, dst, max_bytes, expected_sha=None, expected_size=None):
    dst_dir = os.path.dirname(os.path.abspath(dst))
    os.makedirs(dst_dir, exist_ok=True)
    tmp = dst + ".ota-tmp"
    flags = os.O_WRONLY | os.O_CREAT | os.O_TRUNC | getattr(os, "O_NOFOLLOW", 0)
    h = hashlib.sha256()
    total = 0
    try:
        try:
            in_fd = os.open(src, os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0))
        except OSError as e:
            raise OtaError("无法读取压缩备份文件: %s (%s)" % (src, e))
        try:
            if not stat.S_ISREG(os.fstat(in_fd).st_mode):
                raise OtaError("压缩备份路径不是普通文件: %s" % src)
            fi = os.fdopen(in_fd, "rb")
        except Exception:
            os.close(in_fd)
            raise
        fd = os.open(tmp, flags, 0o644)
        try:
            fo = os.fdopen(fd, "wb")
        except Exception:
            os.close(fd)
            fi.close()
            raise
        with fi, fo:
            try:
                buf = fi.read(65536)
                if not buf:
                    raise OtaError("压缩备份为空: %s" % src)
                while len(buf) < 3:
                    more = fi.read(3 - len(buf))
                    if not more:
                        break
                    buf += more
                if not buf.startswith(b"\x1f\x8b\x08"):
                    raise OtaError("压缩备份不是有效的 gzip（deflate）格式: %s" % src)
                decomp = zlib.decompressobj(16 + zlib.MAX_WBITS)
                eof_reached = False
                while True:
                    if not buf:
                        nxt = fi.read(65536)
                        if not nxt:
                            break
                        buf = nxt
                    if eof_reached:
                        while len(buf) < 3:
                            more = fi.read(3 - len(buf))
                            if not more:
                                break
                            buf += more
                        if not buf.startswith(b"\x1f\x8b\x08"):
                            raise OtaError("压缩备份包含尾随多余数据（非 gzip 成员）: %s" % src)
                        decomp = zlib.decompressobj(16 + zlib.MAX_WBITS)
                        eof_reached = False
                    out_cap = min(65536, max(1, max_bytes - total + 1))
                    chunk = decomp.decompress(buf, out_cap)
                    if chunk:
                        total += len(chunk)
                        if total > max_bytes:
                            raise OtaError("解压后超过大小上限（>%d B）: %s" % (max_bytes, src))
                        h.update(chunk)
                        fo.write(chunk)
                    if decomp.eof:
                        buf = decomp.unused_data
                        eof_reached = True
                    elif decomp.unconsumed_tail:
                        buf = decomp.unconsumed_tail
                    else:
                        buf = b""
                if not eof_reached:
                    raise OtaError("压缩备份解压失败：数据截断或未完整结束: %s" % src)
            except (OSError, zlib.error, EOFError) as e:
                raise OtaError("压缩备份解压失败或数据损坏（%s）: %s" % (e, src))
            fo.flush()
            os.fsync(fo.fileno())
        got_sha = h.hexdigest()
        if expected_size is not None and total != expected_size:
            raise OtaError("解压大小不匹配（期望 %d 实际 %d）: %s" % (expected_size, total, src))
        if expected_sha is not None and got_sha != expected_sha:
            raise OtaError("解压后 SHA-256 不匹配: %s" % src)
        os.replace(tmp, dst)
    except Exception:
        try:
            if os.path.lexists(tmp):
                os.unlink(tmp)
        except OSError:
            pass
        raise
    fsync_dir(dst_dir)
    return got_sha, total


def _stage_gzip_backup_local(root, work_dir):
    if not _current_esp_payloads_intact(root):
        raise OtaError("当前启动文件不完整或损坏，拒绝创建压缩备份")
    _prepare_empty_private_dir(work_dir)
    backup_files = {}
    compressed = {}
    gz_total = 0
    raw_total = 0
    for rel in WHITELIST + [LICENSES_ESP_REL]:
        src = os.path.join(root, rel)
        try:
            st = os.lstat(src)
        except FileNotFoundError:
            backup_files[rel] = None
            continue
        except OSError as e:
            raise OtaError("无法读取待备份文件 %s（%s），已中止更新" % (rel, e))
        if not stat.S_ISREG(st.st_mode):
            raise OtaError("待备份路径 %s 不是普通文件（可能是目录或符号链接），已中止更新" % rel)
        raw_sz = st.st_size
        if raw_sz < 0 or raw_sz > BACKUP_MAX_FILE_BYTES or raw_sz > (BACKUP_MAX_TOTAL_BYTES - raw_total):
            raise OtaError("待备份文件大小超出限制（单文件 <= 256 MiB，总计 <= 512 MiB）: %s" % rel)
        src_h = sha256_file(src)
        gz_name = _backup_gz_name(rel)
        gz_sha, gz_sz = _gzip_compress_atomic(src, os.path.join(work_dir, gz_name))
        backup_files[rel] = src_h
        compressed[rel] = {"path": gz_name, "sha256": gz_sha, "size": gz_sz, "raw_size": raw_sz}
        gz_total += gz_sz
        raw_total += raw_sz
    return {"dir": work_dir, "files": backup_files, "compressed_files": compressed, "total_gz_bytes": gz_total}


def _materialize_gzip_backup(root, meta, backup_dir_rel, work_dir):
    _prepare_empty_private_dir(work_dir)
    files = meta.get("files")
    comp = meta.get("compressed_files")
    if not isinstance(files, dict) or not isinstance(comp, dict):
        raise OtaError("压缩备份缺少 files 或 compressed_files 记录")
    managed_set = set(WHITELIST + [LICENSES_ESP_REL])
    if set(files.keys()) != managed_set:
        raise OtaError("压缩备份 files 必须包含完整受管文件键集合")
    non_null_keys = {k for k, v in files.items() if v is not None}
    if set(comp.keys()) != non_null_keys:
        raise OtaError("压缩备份 compressed_files 与 files 不一致")
    remaining_raw = BACKUP_MAX_TOTAL_BYTES
    for rel in WHITELIST + [LICENSES_ESP_REL]:
        raw_name = _backup_raw_name(rel)
        gz_name = _backup_gz_name(rel)
        if _path_present(os.path.join(root, backup_dir_rel, raw_name)):
            raise OtaError("压缩备份目录存在未预期的未压缩文件: %s" % raw_name)
        h = files.get(rel)
        if h is None:
            if _path_present(os.path.join(root, backup_dir_rel, gz_name)):
                raise OtaError("压缩备份元数据声明 %s 为 null 或缺失，但存在 %s" % (rel, gz_name))
            continue
        entry = comp.get(rel)
        if (not isinstance(h, str) or not _HEX64_RE.fullmatch(h) or not isinstance(entry, dict)
                or entry.get("path") != gz_name
                or not isinstance(entry.get("sha256"), str) or not _HEX64_RE.fullmatch(entry["sha256"])
                or type(entry.get("size")) is not int or entry["size"] <= 0 or entry["size"] > BACKUP_MAX_TOTAL_BYTES
                or type(entry.get("raw_size")) is not int or entry["raw_size"] < 0 or entry["raw_size"] > BACKUP_MAX_FILE_BYTES
                or (entry["raw_size"] == 0 and rel != LICENSES_ESP_REL)
                or entry["raw_size"] > remaining_raw):
            raise OtaError("压缩备份条目元数据非法: %s" % rel)
        gz_src = os.path.join(root, backup_dir_rel, gz_name)
        if not _is_reg_file(gz_src) or os.path.getsize(gz_src) != entry["size"] or sha256_file(gz_src) != entry["sha256"]:
            raise OtaError("压缩备份文件缺失或校验失败: %s" % gz_src)
        _gunzip_atomic(gz_src, os.path.join(work_dir, raw_name), max_bytes=entry["raw_size"],
                       expected_sha=h, expected_size=entry["raw_size"])
        remaining_raw -= entry["raw_size"]


def _backup_src_path(root, rel, backup_dir_rel=PREV_DIR):
    if rel == TOML:
        in_dir = os.path.join(root, backup_dir_rel, "unixnu.toml")
        try:
            os.lstat(in_dir)
            return in_dir
        except FileNotFoundError:
            if backup_dir_rel in (PREV_DIR, PREV_OLD_DIR):
                return os.path.join(root, TOML_PREV)
            return in_dir
    return os.path.join(root, backup_dir_rel, os.path.basename(rel))


def _validate_backup_version_meta(meta):
    """Validate backup version metadata consistency (N04/B3-05). Returns resolved version string ('factory' or version)."""
    if "schema_version" in meta:
        schema = meta["schema_version"]
        if type(schema) is not int or schema not in (1, 2):
            raise OtaError("备份预检失败：不支持的 schema_version=%r，拒绝回退" % (schema,))
    else:
        schema = None
    pv = meta.get("previous_version")
    fv = meta.get("from_version")
    pvf = meta.get("previous_version_file")

    if pv is not None and (not isinstance(pv, str) or not pv.strip()):
        raise OtaError("备份预检失败：previous_version 字段类型或值非法，拒绝回退")
    if fv is not None and (not isinstance(fv, str) or not fv.strip()):
        raise OtaError("备份预检失败：from_version 字段类型或值非法，拒绝回退")
    pvf_ver = None
    if pvf is not None:
        if not isinstance(pvf, dict):
            raise OtaError("备份预检失败：previous_version_file 不是对象，拒绝回退")
        raw_v = pvf.get("version")
        if not isinstance(raw_v, str) or not raw_v.strip():
            raise OtaError("备份预检失败：previous_version_file.version 缺失或非法，拒绝回退")
        if not VERSION_RE.fullmatch(raw_v) or raw_v.lower() == "factory":
            raise OtaError("备份 previous_version_file.version 非法")
        pvf_epoch = _strict_version_epoch(pvf, "备份 previous_version_file")
        if pvf_epoch > 0:
            pvf_ms = pvf.get("manifest_sha256")
            if not isinstance(pvf_ms, str) or not _HEX64_RE.fullmatch(pvf_ms):
                raise OtaError("备份预检失败：previous_version_file 包含 version_epoch=%d 但缺少有效 manifest_sha256，拒绝回退" % pvf_epoch)
        _strict_base_os(pvf, "备份 previous_version_file")
        pvf_ver = raw_v

    pv_s, fv_s = pv, fv
    for v in (pv, fv):
        if v is not None and v != "factory" and (not VERSION_RE.fullmatch(v) or v.lower() == "factory"):
            raise OtaError("备份版本字段非法")

    if schema == 2:
        if pv_s is None or fv_s is None:
            raise OtaError("备份预检失败：schema v2 缺少 previous_version 或 from_version，拒绝回退")
        if pv_s != fv_s:
            raise OtaError("备份预检失败：previous_version（%s）与 from_version（%s）不一致，拒绝回退" % (pv_s, fv_s))
        if pvf_ver is not None and pvf_ver != pv_s:
            raise OtaError("备份预检失败：previous_version_file.version（%s）与 previous_version（%s）不一致，拒绝回退" % (pvf_ver, pv_s))
        if pv_s.lower() == "factory":
            if pv_s != "factory" or pvf is not None:
                raise OtaError("备份预检失败：factory 备份版本必须为小写 factory 且不应包含 previous_version_file，拒绝回退")
        elif not VERSION_RE.match(pv_s):
            raise OtaError("备份预检失败：备份版本字段 '%s' 不符合版本格式规范，拒绝回退" % pv_s)
        b_tx = meta.get("tx_id")
        b_tv = meta.get("target_version")
        b_ms = meta.get("manifest_sha256")
        if not isinstance(b_tx, str) or not b_tx.strip():
            raise OtaError("备份预检失败：schema v2 备份缺少必需的 tx_id，拒绝回退")
        if not isinstance(b_tv, str) or not VERSION_RE.match(b_tv) or b_tv.lower() == "factory":
            raise OtaError("备份预检失败：schema v2 备份缺少有效的 target_version，拒绝回退")
        if not isinstance(b_ms, str) or not _HEX64_RE.match(b_ms):
            raise OtaError("备份预检失败：schema v2 备份缺少有效的 manifest_sha256，拒绝回退")
        return pv_s

    # Legacy schema v1 / unversioned: require at least one valid version and zero conflicts
    if "target_version" in meta:
        value = meta["target_version"]
        if not isinstance(value, str) or not VERSION_RE.fullmatch(value) or value.lower() == "factory":
            raise OtaError("备份 target_version 非法")
    if "manifest_sha256" in meta and (not isinstance(meta["manifest_sha256"], str) or not _HEX64_RE.fullmatch(meta["manifest_sha256"])):
        raise OtaError("备份 manifest_sha256 非法")
    if "tx_id" in meta and (not isinstance(meta["tx_id"], str) or not meta["tx_id"].strip()):
        raise OtaError("备份 tx_id 非法")
    vals = [x for x in (pv_s, fv_s, pvf_ver) if x is not None]
    if not vals:
        raise OtaError("备份预检失败：备份元数据缺少可确定的原版本字段，拒绝回退")
    if len(set(vals)) > 1:
        raise OtaError("备份预检失败：备份元数据中的版本字段相互冲突（%s），拒绝回退" % ", ".join(vals))
    if vals[0].lower() == "factory":
        if pvf_ver is not None:
            raise OtaError("备份预检失败：factory 备份的 previous_version_file 不得包含保留名 factory，拒绝回退")
        return "factory"
    if not VERSION_RE.match(vals[0]):
        raise OtaError("备份预检失败：备份版本字段 '%s' 不符合版本格式规范，拒绝回退" % vals[0])
    return vals[0]


def _precheck_backup(root, backup_dir_rel=PREV_DIR):
    meta_path = os.path.join(root, backup_dir_rel, "ota-backup.json")
    if os.path.islink(os.path.dirname(meta_path)) or not _is_reg_file(meta_path):
        raise OtaError("没有找到可回退的完整备份（%s）" % meta_path)
    meta = read_json(meta_path)
    if not isinstance(meta, dict) or not isinstance(meta.get("files"), dict) or not meta["files"]:
        raise OtaError("没有找到可回退的完整备份（%s）" % meta_path)
    _validate_backup_version_meta(meta)
    is_gzip = _backup_is_gzip(meta)
    files = meta["files"]
    # 1. Whitelist enforcement BEFORE touching any path
    for rel in files:
        if rel not in WHITELIST and rel != LICENSES_ESP_REL:
            raise OtaError("备份预检失败：备份元数据包含白名单之外的路径 %s，拒绝回退（未改动任何文件）" % rel)
    # 2. All REQUIRED files must be present and non-null with valid 64-hex SHA-256
    for req in REQUIRED:
        if req not in files or files[req] is None:
            raise OtaError("备份预检失败：缺少必需文件记录或记录为空 %s，拒绝回退（未改动任何文件）" % req)
    # 2b. Require complete whitelist metadata set (including optional GPU addon key)
    gpu_rel = "EFI/UniXNU/Payloads/kernel.macho.gpuaddon"
    if gpu_rel not in files:
        raise OtaError("备份预检失败：备份元数据缺少 %s 记录，拒绝回退（未改动任何文件）" % gpu_rel)
    verify_dir = tempfile.mkdtemp(prefix="unixnu-ota-gzchk-") if is_gzip else None
    try:
        if is_gzip:
            _materialize_gzip_backup(root, meta, backup_dir_rel, verify_dir)
        else:
            for rel in WHITELIST + [LICENSES_ESP_REL]:
                gz_name = _backup_gz_name(rel)
                if _path_present(os.path.join(root, backup_dir_rel, gz_name)):
                    raise OtaError("备份预检失败：未压缩备份目录存在未预期的压缩文件 %s，拒绝回退" % gz_name)

        def _src_for(rel):
            if verify_dir is not None:
                return os.path.join(verify_dir, _backup_raw_name(rel))
            return _backup_src_path(root, rel, backup_dir_rel)

        # 3. Verify every entry's hash format, file existence (no symlinks), non-empty, and SHA-256
        for rel, h in files.items():
            if h is None:
                if rel != gpu_rel and rel != LICENSES_ESP_REL:
                    raise OtaError("备份预检失败：非可选文件 %s 不允许为 null，拒绝回退（未改动任何文件）" % rel)
                if not is_gzip:
                    bsrc = _backup_src_path(root, rel, backup_dir_rel)
                    try:
                        os.lstat(bsrc)
                    except FileNotFoundError:
                        continue
                    else:
                        raise OtaError("备份预检失败：元数据声明 %s 为 null，但备份目录存在该文件，拒绝回退（未改动任何文件）" % rel)
                continue
            if not isinstance(h, str) or not _HEX64_RE.match(h):
                raise OtaError("备份预检失败：文件 %s 的校验值格式非法，拒绝回退（未改动任何文件）" % rel)
            src = _src_for(rel)
            if not _is_reg_file(src):
                raise OtaError("备份预检失败：备份文件缺失 %s，拒绝回退（未改动任何文件）" % src)
            sz = os.path.getsize(src)
            if sz == 0 and rel != LICENSES_ESP_REL:
                raise OtaError("备份预检失败：备份文件为空（0 字节，EFI 将拒绝启动）%s，拒绝回退（未改动任何文件）" % src)
            if rel.endswith(".trustcache") and sz > TRUSTCACHE_MAX_BYTES:
                raise OtaError("备份预检失败：备份 trustcache 超过 16 MiB 上限 %s，拒绝回退" % src)
            if sha256_file(src) != h:
                raise OtaError("备份预检失败：备份文件 %s 已损坏（SHA-256 不符），拒绝回退（未改动任何文件）" % src)
        # 4. Re-validate backed-up kernel Mach-O, trustcache, and unixnu.toml safety
        k_err = validate_kernel_macho(_src_for("EFI/UniXNU/Payloads/kernel.macho"))
        if k_err:
            raise OtaError("备份预检失败：%s，拒绝回退（未改动任何文件）" % k_err)
        tc_err = validate_trustcache(_src_for("EFI/UniXNU/Payloads/kernel.macho.trustcache"))
        if tc_err:
            raise OtaError("备份预检失败：%s，拒绝回退（未改动任何文件）" % tc_err)
        toml_src = _src_for(TOML)
        with open(toml_src, "rb") as f:
            terrs, tinfo = validate_unixnu_toml(f.read(), allow_legacy_dup_persist=True)
        if terrs:
            raise OtaError("备份预检失败：备份的 unixnu.toml 未通过安全校验（%s），拒绝回退" % "; ".join(terrs))
        # 5. Cross-check backed-up vroot + ADT slots + initrd + GPU addon compatibility
        vroot_src = _src_for("EFI/UniXNU/Payloads/kernel.macho.vroot")
        verr = validate_vroot_file(vroot_src)
        if verr:
            raise OtaError("备份预检失败：备份的 vroot 无效（%s），拒绝回退（未改动任何文件）" % verr)
        adt_src = _src_for("EFI/UniXNU/Payloads/kernel.macho.adt")
        slots, adt_err = parse_adt_slots(adt_src)
        if adt_err:
            raise OtaError("备份预检失败：备份的 ADT 无效（%s），拒绝回退（未改动任何文件）" % adt_err)
        if not slots.get("TrustCache") or not slots.get("RootPolicies"):
            raise OtaError("备份预检失败：备份的 ADT 缺少 TrustCache 或 RootPolicies 槽位，拒绝回退（未改动任何文件）")
        rd_spec = tinfo.get("default_initrd") if tinfo.get("default_has_initrd") else False
        rd_err = validate_initrd_with_adt(adt_src, rd_spec, root)
        if rd_err:
            raise OtaError("备份预检失败：备份的 initrd 与 ADT 不兼容或本机 initrd 文件无效（%s），拒绝回退（未改动任何文件）" % rd_err)
        gpu_src = _src_for(gpu_rel) if files.get(gpu_rel) is not None else None
        gerr = validate_gpuaddon_with_adt(adt_src, gpu_src)
        if gerr:
            raise OtaError("备份预检失败：备份的 ADT 与 GPU addon 不兼容（%s），拒绝回退（未改动任何文件）" % gerr)
        lerr = validate_boot_set_layout(
            _src_for("EFI/UniXNU/Payloads/kernel.macho"),
            adt_src,
            _src_for("EFI/UniXNU/Payloads/kernel.macho.trustcache"),
            vroot_src,
            gpu_src,
            tinfo["normal_initrds"],
            root,
        )
        if lerr:
            raise OtaError("备份预检失败：备份启动组合不满足 DarwinBoot 内存布局约束（%s），拒绝回退（未改动任何文件）" % lerr)
        _verify_seeds(root, tinfo, meta)
        nested = meta.get("previous_version_file") or {}
        if "initrd_sha256" in nested and nested["initrd_sha256"] != meta.get("initrd_sha256", {}):
            raise OtaError("备份 previous_version_file.initrd_sha256 不一致")
        if not isinstance(nested.get("files", {}), dict):
            raise OtaError("备份 previous_version_file.files 非法")
        for rel, digest in nested.get("files", {}).items():
            if rel not in files or files[rel] != digest:
                raise OtaError("备份 previous_version_file.files 与实际备份不一致")
        # Also verify optional THIRD_PARTY_LICENSES.txt if recorded in backup
        if LICENSES_ESP_REL in files and files[LICENSES_ESP_REL] is not None:
            lic_src = _src_for(LICENSES_ESP_REL)
            if not _is_reg_file(lic_src) or sha256_file(lic_src) != files[LICENSES_ESP_REL]:
                raise OtaError("备份预检失败：备份的 %s 缺失或哈希不匹配，拒绝回退（未改动任何文件）" % LICENSES)
        return meta
    finally:
        if verify_dir is not None:
            shutil.rmtree(verify_dir, ignore_errors=True)


def _backup_prev_version(meta):
    return _validate_backup_version_meta(meta)


def _check_candidate_backup(root, rel):
    p = os.path.join(root, rel)
    if not os.path.isdir(p):
        return False, None
    try:
        meta = _precheck_backup(root, rel)
        return True, meta
    except OtaError:
        return False, None


def _current_esp_payloads_intact(root):
    """Verify current live ESP payloads + TOML + ADT + kernel + trustcache + GPU are completely intact."""
    try:
        _precheck_target_paths(root)
        for req in REQUIRED:
            rp = os.path.join(root, req)
            if not _is_reg_file(rp) or os.path.getsize(rp) == 0:
                return False
        if validate_kernel_macho(os.path.join(root, "EFI/UniXNU/Payloads/kernel.macho")):
            return False
        if validate_trustcache(os.path.join(root, "EFI/UniXNU/Payloads/kernel.macho.trustcache")):
            return False
        if validate_vroot_file(os.path.join(root, "EFI/UniXNU/Payloads/kernel.macho.vroot")):
            return False
        adt_p = os.path.join(root, "EFI/UniXNU/Payloads/kernel.macho.adt")
        slots, aerr = parse_adt_slots(adt_p)
        if aerr or not slots.get("TrustCache") or not slots.get("RootPolicies"):
            return False
        gpu_p = os.path.join(root, "EFI/UniXNU/Payloads/kernel.macho.gpuaddon")
        if validate_gpuaddon_with_adt(adt_p, gpu_p if _is_reg_file(gpu_p) else None):
            return False
        with open(os.path.join(root, TOML), "rb") as _ft:
            terrs, tinfo = validate_unixnu_toml(_ft.read(), allow_legacy_dup_persist=True)
        if terrs:
            return False
        rd_spec = tinfo.get("default_initrd") if tinfo.get("default_has_initrd") else False
        if validate_initrd_with_adt(adt_p, rd_spec, root):
            return False
        gpu_p = os.path.join(root, "EFI/UniXNU/Payloads/kernel.macho.gpuaddon")
        if validate_boot_set_layout(
            os.path.join(root, "EFI/UniXNU/Payloads/kernel.macho"),
            adt_p,
            os.path.join(root, "EFI/UniXNU/Payloads/kernel.macho.trustcache"),
            os.path.join(root, "EFI/UniXNU/Payloads/kernel.macho.vroot"),
            gpu_p if _is_reg_file(gpu_p) else None,
            tinfo["normal_initrds"],
            root,
        ):
            return False
        return True
    except Exception:
        return False


MANAGED = WHITELIST + [LICENSES_ESP_REL]
GENERATIONS = (PREV_DIR, PREV_OLD_DIR, PREV_STAGING_DIR)
PROTECTED = ["EFI/UniXNU/Payloads/scratch-data.img", "sharky-boot.cfg"]


def _path_present(path):
    try:
        os.lstat(path)
    except FileNotFoundError:
        return False
    return True


def _snapshot(root, paths=MANAGED):
    result = {}
    for rel in paths:
        p = os.path.join(root, rel)
        try:
            st = os.lstat(p)
        except FileNotFoundError:
            result[rel] = None
            continue
        if not stat.S_ISREG(st.st_mode):
            raise OtaError("无法确认普通文件身份: %s" % rel)
        result[rel] = sha256_file(p)
    return result


def _seeds(root, info=None):
    if info is None:
        with open(os.path.join(root, TOML), "rb") as f:
            errors, info = validate_unixnu_toml(f.read(), allow_legacy_dup_persist=True)
        if errors:
            raise OtaError("本机当前 unixnu.toml 无效: " + "; ".join(errors))
    return {rd.lower(): sha256_file(os.path.join(root, rd)) for rd in info["normal_initrds"] if rd}


def _verify_seeds(root, info, record):
    actual = _seeds(root, info)
    if actual != record.get("initrd_sha256", {}):
        raise OtaError("initrd seed 内容身份缺失或不一致，拒绝更新或回退")
    return actual


def _source_identity(root, cur):
    return {"source_version": cur["version"] if cur else "factory",
            "source_version_sha256": sha256_file(os.path.join(root, VERSION_FILE)) if cur else None,
            "source_files": _snapshot(root), "initrd_sha256": _seeds(root)}


class OnlyTomlModifiedError(OtaError):
    """Raised when only EFI/UniXNU/unixnu.toml differs from ota-version.json."""


def _short_digest(val, other=None):
    if not isinstance(val, str):
        return repr(val)
    if isinstance(other, str) and val != other and val[:12] == other[:12]:
        return val
    return val[:12]


def _format_version_file_mismatches(files, actual):
    diffs = []
    lines = []
    for rel in sorted(set(files) | set(actual)):
        in_want = rel in files
        in_live = rel in actual
        want = files.get(rel)
        live = actual.get(rel)
        if in_want and in_live and want == live:
            continue
        diffs.append(rel)
        if not in_live or live is None:
            tag = "MISSING_KEY" if not in_live else "MISSING"
            lines.append("  %s: %s (want %s)" % (rel, tag, _short_digest(want)))
        elif not in_want or want is None:
            tag = "EXTRA_KEY" if not in_want else "UNEXPECTED"
            lines.append("  %s: %s (live %s)" % (rel, tag, _short_digest(live)))
        else:
            lines.append("  %s: live=%s want=%s" % (rel, _short_digest(live, want), _short_digest(want, live)))
    return diffs, "\n".join(lines)


def _can_inherit_modified_config(state, manifest):
    if not isinstance(state, dict) or state.get("phase") != "backing_up":
        return False
    if type(state.get("allow_modified_config")) is not bool or state.get("allow_modified_config") is not True:
        return False
    tx_id = state.get("tx_id")
    if not isinstance(tx_id, str) or not tx_id.strip():
        return False
    if manifest is not None:
        if state.get("target_version") != manifest.get("version"):
            return False
        if state.get("manifest_sha256") != manifest.get("_manifest_sha256"):
            return False
    for k in ("source_version", "source_version_sha256", "source_files", "initrd_sha256"):
        if k not in state:
            return False
    return True


def _effective_prev_ver_for_modified_toml(root, cur, actual_toml_sha, toml_bytes=None):
    if toml_bytes is None:
        with open(os.path.join(root, TOML), "rb") as _ft:
            toml_bytes = _ft.read()
    if hashlib.sha256(toml_bytes).hexdigest() != actual_toml_sha:
        raise OtaError("本机 %s 在校验期间发生变化，已中止更新" % TOML)
    terrs, _ = validate_unixnu_toml(toml_bytes, allow_legacy_dup_persist=False)
    if terrs:
        raise OtaError("本机当前 %s 未通过严格校验，拒绝使用 --allow-modified-config: %s" % (TOML, "; ".join(terrs)))
    eff = dict(cur)
    eff_files = dict(cur["files"])
    eff_files[TOML] = actual_toml_sha
    prev_orig = cur.get("original_toml_sha256")
    if cur.get("config_modified") is True and isinstance(prev_orig, str) and _HEX64_RE.fullmatch(prev_orig):
        eff["original_toml_sha256"] = prev_orig
    else:
        eff["original_toml_sha256"] = cur["files"][TOML]
    eff["files"] = eff_files
    eff["config_modified"] = True
    return eff


def _write_exclusive_fsync(path, data):
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
    try:
        view = memoryview(data)
        sent = 0
        while sent < len(view):
            n = os.write(fd, view[sent:])
            if n <= 0:
                raise OSError("short write")
            sent += n
        os.fsync(fd)
    except Exception:
        os.close(fd)
        try:
            os.unlink(path)
        except OSError:
            pass
        raise
    os.close(fd)


def _save_modified_toml_backup(root, cur_ver, toml_bytes, expected_sha, existing_rel=None, existing_sha=None):
    if existing_rel and existing_sha == expected_sha:
        ep = os.path.join(root, existing_rel)
        if _is_reg_file(ep) and sha256_file(ep) == expected_sha:
            return existing_rel
    stamp = _dt.datetime.now().strftime("%Y%m%d-%H%M%S")
    base = "%s.bak-pre-ota-%s-%s" % (TOML, cur_ver, stamp)
    for idx in range(0, 1000):
        rel = base if idx == 0 else "%s-%d" % (base, idx)
        dst = os.path.join(root, rel)
        try:
            _write_exclusive_fsync(dst, toml_bytes)
        except FileExistsError:
            continue
        fsync_dir(os.path.join(root, UNIXNU))
        return rel
    raise OtaError("无法创建唯一的 unixnu.toml 备份文件")


def _verify_live_matches_version_files(root, cur, allow_modified_config=False):
    files = cur.get("files")
    if not isinstance(files, dict) or set(files) != set(MANAGED):
        raise OtaError("ota-version.json 缺少完整 files 记录，拒绝重新备份；请先回退")
    for rel, digest in files.items():
        if digest is None and rel not in REQUIRED:
            continue
        if not isinstance(digest, str) or not _HEX64_RE.fullmatch(digest):
            raise OtaError("ota-version.json files 摘要非法: %s" % rel)
    actual = _snapshot(root)
    diffs, details = _format_version_file_mismatches(files, actual)
    if diffs:
        only_toml = (diffs == [TOML] and files.get(TOML) is not None and actual.get(TOML) is not None)
        if only_toml and allow_modified_config:
            _effective_prev_ver_for_modified_toml(root, cur, actual[TOML])
            _verify_seeds(root, None, cur)
            return True
        if only_toml:
            raise OnlyTomlModifiedError(
                "现用文件与 ota-version.json 的 SHA-256 不一致，疑似混合载荷，拒绝创建新备份：\n%s\n"
                "仅 %s 与版本记录不一致（常见于临时修改启动参数）。请先恢复原版 unixnu.toml，"
                "或显式使用 --allow-modified-config（将另存备份并按当前配置快照继续更新，新版本会覆盖 unixnu.toml）。"
                % (details, TOML)
            )
        raise OtaError("现用文件与 ota-version.json 的 SHA-256 不一致，疑似混合载荷，拒绝创建新备份：\n%s" % details)
    _verify_seeds(root, None, cur)
    return False


def _verify_version_state_consistency(root, state, cur, allow_modified_config=False):
    phase = (state or {}).get("phase")
    if phase in ("writing", "rolling_back"):
        return False
    if phase in ("complete", "rolled_back"):
        cur_epoch = _strict_version_epoch(cur, VERSION_FILE) if cur else 0
        st_epoch = _strict_target_epoch(state, STATE_FILE) if state else 0
        if (cur or {}).get("version") != state["target_version"] or cur_epoch != st_epoch:
            raise OtaError("本机 ota-version.json 缺失或与已完成状态（version/version_epoch）不一致，拒绝更新")
        if phase == "rolled_back" and state.get("backup_sha256") and state["backup_sha256"] != _meta_hash(root, PREV_DIR):
            raise OtaError("回退备份身份不一致")
    if phase == "rolled_back_factory":
        meta = _precheck_backup(root)
        actual = _snapshot(root)
        if (cur or _backup_prev_version(meta) != "factory"
                or actual != state.get("source_files", meta["files"])
                or any(actual[k] != v for k, v in meta["files"].items())):
            raise OtaError("回退出厂状态与出厂备份不一致")
        if state.get("backup_sha256") and state["backup_sha256"] != _meta_hash(root, PREV_DIR):
            raise OtaError("出厂备份身份不一致")
        return False
    effective_allow = allow_modified_config and (
        phase in (None, "complete", "rolled_back")
        or _can_inherit_modified_config(state, None)
    )
    toml_modified = False
    if cur:
        toml_modified = _verify_live_matches_version_files(root, cur, allow_modified_config=effective_allow)
    if phase == "backing_up" and "source_version" in state:
        identity = _source_identity(root, cur)
        if any(k not in state or state[k] != v for k, v in identity.items()):
            raise OtaError("backing_up 来源与 ota-version.json 或现用文件不一致")
    elif not cur and (phase == "backing_up" or any(_path_present(os.path.join(root, d)) for d in GENERATIONS + (TOML_PREV, TOML_PREV_STAGING))):
        raise OtaError("缺少 ota-version.json 且存在历史 OTA 痕迹，无法确认出厂版本")
    return toml_modified


def _canonicalize_seed_field(record):
    if not isinstance(record, dict):
        return record
    if "initrd_sha256" in record and record["initrd_sha256"] == {}:
        return record
    if "initrd_sha256" not in record:
        out = dict(record)
        out["initrd_sha256"] = {}
        return out
    return record


def _live_matches_backup_files(root, meta, allow_modified_config=False):
    cur = installed_version_strict(root)
    actual = _snapshot(root)
    expected_prev = cur
    if (allow_modified_config and cur is not None
            and isinstance(meta.get("previous_version_file"), dict)
            and meta["previous_version_file"].get("config_modified") is True
            and actual.get(TOML) is not None):
        expected_prev = _effective_prev_ver_for_modified_toml(root, cur, actual[TOML])
    seeds = _seeds(root)
    if seeds == {}:
        meta_prev = _canonicalize_seed_field(meta.get("previous_version_file"))
        expected_prev = _canonicalize_seed_field(expected_prev)
    else:
        meta_prev = meta.get("previous_version_file")
    return (_backup_prev_version(meta) == (cur["version"] if cur else "factory")
            and meta_prev == expected_prev
            and meta["files"] == actual
            and (meta.get("initrd_sha256") or {}) == seeds)


def _meta_hash(root, directory):
    return sha256_file(os.path.join(root, directory, "ota-backup.json"))


def _verify_backup_matches_state(meta, state, backup_sha=None):
    for field in ("tx_id", "target_version", "manifest_sha256"):
        if state.get(field) is not None and state[field] != meta.get(field):
            raise OtaError("备份 %s 与中断状态不匹配" % field)
    if state.get("backup_sha256") is not None and backup_sha is not None and state["backup_sha256"] != backup_sha:
        raise OtaError("备份 metadata SHA-256 与事务状态不匹配")


def _rollback_candidate(root, state):
    """Select without changing any directory. Legacy restores bind the exact metadata bytes."""
    state = state or {}
    phase = state.get("phase")
    errors = []
    for directory in GENERATIONS:
        if not _path_present(os.path.join(root, directory)):
            continue
        try:
            meta = _precheck_backup(root, directory)
            digest = _meta_hash(root, directory)
            if phase in (None, "rolled_back_factory", "rolled_back"):
                try:
                    if _live_matches_backup_files(root, meta):
                        break
                except (OSError, OtaError):
                    pass  # A damaged live record is not evidence of an identical installation.
            if phase == "backing_up":
                if "history_sha256" in state:
                    if state["history_sha256"] != digest:
                        continue
                elif directory == PREV_STAGING_DIR or not state.get("tx_id") or state["tx_id"] == meta.get("tx_id"):
                    continue
            elif phase == "rolling_back" and state.get("backup_sha256"):
                if state["backup_sha256"] != digest:
                    continue
                _verify_backup_matches_state(_restore_binding(meta, digest), state, backup_sha=digest)
            elif phase in ("writing", "rolling_back", "complete"):
                _verify_backup_matches_state(meta, state, backup_sha=digest)
            elif phase in ("rolled_back_factory", "rolled_back") and state.get("backup_sha256") != digest:
                continue
            return directory, meta, digest
        except OtaError as error:
            errors.append(str(error))
    if errors:
        raise OtaError("; ".join(errors))
    raise OtaError("没有可回退的不同上一版本，已保留所有备份")


def _restore_binding(meta, digest):
    if meta.get("schema_version") == 2:
        return {k: meta[k] for k in ("tx_id", "target_version", "manifest_sha256")}
    return {"tx_id": "legacy-" + digest, "target_version": "legacy-rollback", "manifest_sha256": digest}


def _plan_backup(root, state, manifest):
    """Only the current transaction can reuse its own complete pre-write snapshot."""
    state = state or {}
    pending = state.get("phase") == "backing_up"
    history = state.get("history_sha256") if pending else None
    existing = [d for d in GENERATIONS if _path_present(os.path.join(root, d))]
    reuse = None
    prior = None
    for directory in existing:
        if os.path.islink(os.path.join(root, directory)) or not os.path.isdir(os.path.join(root, directory)):
            raise OtaError("非法备份目录: " + directory)
        ok, meta = _check_candidate_backup(root, directory)
        if not ok:
            if pending and "history_sha256" in state and _path_present(os.path.join(root, directory, "ota-backup.json")):
                raise OtaError("备份身份无法确认，拒绝轮换: " + directory)
            continue
        digest = _meta_hash(root, directory)
        if pending and state.get("tx_id") and meta.get("tx_id") == state["tx_id"]:
            _verify_backup_matches_state(meta, state)
            if not _live_matches_backup_files(root, meta, allow_modified_config=_can_inherit_modified_config(state, manifest)):
                raise OtaError("当前事务备份与来源版本、许可证或现用文件不一致")
            if (directory in (PREV_STAGING_DIR, PREV_DIR) and state["target_version"] == manifest["version"]
                    and state["manifest_sha256"] == manifest["_manifest_sha256"]):
                if reuse:
                    raise OtaError("当前事务存在多个预备份")
                reuse = directory
        elif history == digest or (history is None and prior is None):
            prior = directory
            history = digest
        elif pending and "history_sha256" in state:
            if directory == PREV_DIR and PREV_OLD_DIR in existing:
                try:
                    if _live_matches_backup_files(root, meta):
                        continue
                except (OSError, OtaError):
                    pass
            raise OtaError("存在不属于当前事务或历史版本的备份，拒绝轮换: " + directory)
    if history and prior is None:
        raise OtaError("历史备份缺失或损坏，拒绝轮换")
    if existing and not prior and not reuse and not (pending and "source_version" in state):
        raise OtaError("没有可确认的历史备份，拒绝轮换")
    if PREV_OLD_DIR in existing and PREV_DIR in existing and prior != PREV_OLD_DIR:
        # A rollback immediately after persisting writing can leave both
        # generations. Retain .old only when .prev exactly matches restored live.
        if (state.get("phase") not in (None, "rolled_back_factory", "rolled_back")
                or not _live_matches_backup_files(root, _precheck_backup(root))):
            raise OtaError("备份代关系不明确，拒绝轮换")
        _precheck_backup(root, PREV_OLD_DIR)
        prior = PREV_OLD_DIR
        history = _meta_hash(root, prior)
    if state.get("phase") == "complete" and prior:
        _verify_backup_matches_state(_precheck_backup(root, prior), state, backup_sha=_meta_hash(root, prior))
    return reuse, prior, history or ""


def _promote(root, directory):
    if directory and directory != PREV_DIR:
        prev = os.path.join(root, PREV_DIR)
        if os.path.isdir(prev):
            shutil.rmtree(prev)
        os.replace(os.path.join(root, directory), prev)
        fsync_dir(os.path.join(root, UNIXNU))


def _commit_staging(root):
    prev = os.path.join(root, PREV_DIR)
    if os.path.isdir(prev):
        os.replace(prev, os.path.join(root, PREV_OLD_DIR))
        fsync_dir(os.path.join(root, UNIXNU))
        _backup_swap_hook("after_old")
    os.replace(os.path.join(root, PREV_STAGING_DIR), prev)
    fsync_dir(os.path.join(root, UNIXNU))
    _backup_swap_hook("after_commit")


def _write_step_hook(when, idx, rel):
    pass


def _restore_step_hook(when, rel):
    pass


def _backup_swap_hook(stage):
    pass


def _create_backup_atomic(root, target_version, manifest_sha256=None, tx_id=None, prebuilt_gzip=None, prev_ver_override=None):
    """Create a complete single-generation backup (raw or gzip) inside Payloads.prev.staging, then commit."""
    staging_dir = os.path.join(root, PREV_STAGING_DIR)
    if not _current_esp_payloads_intact(root):
        raise OtaError("当前启动文件不完整或损坏，拒绝创建新备份")
    if os.path.isdir(staging_dir):
        shutil.rmtree(staging_dir)
    os.makedirs(staging_dir, exist_ok=True)

    try:
        backup_files = {}
        compressed_meta = None
        if prebuilt_gzip is not None:
            for rel, entry in prebuilt_gzip["compressed_files"].items():
                src = os.path.join(prebuilt_gzip["dir"], entry["path"])
                dst = os.path.join(staging_dir, entry["path"])
                copy_fsync(src, dst)
                if sha256_file(dst) != entry["sha256"]:
                    raise OtaError("写入压缩备份 %s 校验失败，已中止（未写入新文件）" % rel)
            backup_files = dict(prebuilt_gzip["files"])
            compressed_meta = dict(prebuilt_gzip["compressed_files"])
        else:
            for rel in WHITELIST + [LICENSES_ESP_REL]:
                src = os.path.join(root, rel)
                try:
                    st = os.lstat(src)
                except FileNotFoundError:
                    backup_files[rel] = None
                    continue
                except OSError as e:
                    raise OtaError("无法读取待备份文件 %s（%s），已中止更新" % (rel, e))
                if not stat.S_ISREG(st.st_mode):
                    raise OtaError("待备份路径 %s 不是普通文件（可能是目录或符号链接），已中止更新" % rel)
                dst = os.path.join(staging_dir, "unixnu.toml" if rel == TOML else os.path.basename(rel))
                copy_fsync(src, dst)
                src_h = sha256_file(src)
                if sha256_file(dst) != src_h:
                    raise OtaError("备份 %s 校验失败，已中止（未写入新文件）" % rel)
                backup_files[rel] = src_h

        prev_ver = prev_ver_override if prev_ver_override is not None else installed_version_strict(root)
        prev_v_str = prev_ver["version"].strip() if prev_ver is not None else "factory"
        meta = {
            "schema_version": 2,
            "created_at": _dt.datetime.now().astimezone().isoformat(timespec="seconds"),
            "previous_version": prev_v_str,
            "from_version": prev_v_str,
            "previous_version_file": prev_ver,
            "tx_id": tx_id,
            "target_version": target_version,
            "manifest_sha256": manifest_sha256,
            "files": backup_files,
            "initrd_sha256": _seeds(root),
        }
        if compressed_meta is not None:
            meta["format"] = "gzip"
            meta["compressed_files"] = compressed_meta
        write_json_atomic(os.path.join(staging_dir, "ota-backup.json"), meta)
        fsync_dir(staging_dir)
        # B03: Precheck staging backup completely BEFORE touching existing Payloads.prev!
        _precheck_backup(root, PREV_STAGING_DIR)
    except Exception as e:
        shutil.rmtree(staging_dir, ignore_errors=True)
        raise OtaError("新备份创建或预检未通过，已保留原有备份并中止更新: %s" % e)
    do_sync()

    _backup_swap_hook("after_staging")
    _commit_staging(root)
    return meta


def cmd_update(a, cfg):
    with UpdateLock():
        m = fetch_verified_manifest(cfg)
        log("[OK] manifest 签名验证通过（来源 %s）" % m["_source_url"])
        if m.get("channel") and cfg.get("channel") and m["channel"] != cfg["channel"]:
            log("[i] 清单通道 %s 与配置通道 %s 不同，跳过" % (m["channel"], cfg["channel"]))
            return 0

        esp = find_esp(getattr(a, "esp_dir", None), read_only=bool(a.dry_run))
        dry_rb_work = None
        try:
            verify_esp_unixnu_confinement(esp.root, require_unixnu_dir=True)
            _precheck_target_paths(esp.root)
            state = _read_state_strict(esp.root)
            interrupted = False
            need_rollback_first = False
            if state and state.get("phase") == "rolling_back":
                need_rollback_first = True
            elif state and state.get("phase") == "writing":
                prev_tv = state.get("target_version")
                prev_ms = state.get("manifest_sha256")
                cur_ms = m.get("_manifest_sha256")
                if (prev_tv == m["version"]
                        and isinstance(prev_ms, str) and bool(_HEX64_RE.match(prev_ms))
                        and prev_ms == cur_ms):
                    interrupted = True
                else:
                    need_rollback_first = True

            dry_rb_dir, dry_rb_meta, net = PREV_DIR, None, 0
            if need_rollback_first and not a.dry_run:
                _restore_backup(esp.root, expected_state=state)
                state = _read_state_strict(esp.root)
                need_rollback_first = False
            allow_mod_cfg = bool(getattr(a, "allow_modified_config", False))
            toml_modified = False
            bound_toml_sha = None
            bound_toml_bytes = None
            if need_rollback_first:
                dry_rb_dir, dry_rb_meta, _, _, net, _ = _restore_plan(esp.root, state)
                if _backup_is_gzip(dry_rb_meta):
                    dry_rb_work = tempfile.mkdtemp(prefix="unixnu-ota-dryrb-")
                    _materialize_gzip_backup(esp.root, dry_rb_meta, dry_rb_dir, dry_rb_work)
                rb_ver = _backup_prev_version(dry_rb_meta)
                curv = None if rb_ver == "factory" else rb_ver
                pvf_obj = dry_rb_meta.get("previous_version_file")
                if rb_ver != "factory" and isinstance(pvf_obj, dict):
                    cur_epoch = _strict_version_epoch(pvf_obj, "备份 previous_version_file")
                    cur_base_os = _strict_base_os(pvf_obj, "备份 previous_version_file")
                else:
                    cur_epoch = 0
                    cur_base_os = None
                log("[dry-run] 将先从 %s 恢复 %s" % (dry_rb_dir, rb_ver))
            else:
                cur = installed_version_strict(esp.root)
                effective_allow_mod = allow_mod_cfg or _can_inherit_modified_config(state, m)
                toml_modified = _verify_version_state_consistency(esp.root, state, cur, allow_modified_config=effective_allow_mod)
                if toml_modified:
                    with open(os.path.join(esp.root, TOML), "rb") as _bt:
                        bound_toml_bytes = _bt.read()
                    bound_toml_sha = hashlib.sha256(bound_toml_bytes).hexdigest()
                    if (not allow_mod_cfg and _can_inherit_modified_config(state, m)
                            and bound_toml_sha != (state.get("source_files") or {}).get(TOML)):
                        raise OtaError("本机 %s 与已授权的 backing_up 快照摘要不一致，已中止更新" % TOML)
                    _effective_prev_ver_for_modified_toml(esp.root, cur, bound_toml_sha, toml_bytes=bound_toml_bytes)
                    log("[!] 仅 %s 与 ota-version.json 不一致；已按 --allow-modified-config 绑定快照 %s 后继续更新。" % (TOML, bound_toml_sha[:12]))
                curv = (cur or {}).get("version")
                cur_epoch = _strict_version_epoch(cur, VERSION_FILE) if cur else 0
                cur_base_os = _strict_base_os(cur, VERSION_FILE) if cur else None

            def effective_path(rel):
                if dry_rb_meta and rel in dry_rb_meta["files"]:
                    if dry_rb_work is not None:
                        return os.path.join(dry_rb_work, _backup_raw_name(rel))
                    return _backup_src_path(esp.root, rel, dry_rb_dir)
                return os.path.join(esp.root, rel)

            m_epoch = _strict_version_epoch(m, "manifest")
            m_base_os = _strict_base_os(m, "manifest")
            if curv is not None and not a.force and not interrupted:
                cmp_v = compare_version_with_epoch(m_epoch, m["version"], cur_epoch, curv)
                tgt_lbl = format_version_for_msg(m_epoch, m["version"]) if m_epoch != cur_epoch else m["version"]
                cur_lbl = format_version_for_msg(cur_epoch, curv) if m_epoch != cur_epoch else curv
                if cmp_v < 0:
                    raise OtaError("目标版本 %s 低于已安装版本 %s，默认拒绝降级（如需降级请加 --force）" % (tgt_lbl, cur_lbl))
                if cmp_v == 0:
                    log("[*] 当前已是最新版本 %s（最新 %s），无需更新。" % (cur_lbl, tgt_lbl))
                    return 0
            if curv is None and not a.dry_run:
                log("[i] 未找到 ota-version.json，按首次 OTA 处理。")

            tar_bytes, used = download_tarball(cfg, m)
            log("[OK] OTA 包下载并校验通过: %s (%d B)" % (used, len(tar_bytes)))
            work = tempfile.mkdtemp(prefix="unixnu-ota-")
            try:
                files = extract_and_verify(tar_bytes, m, work)
                log("[OK] 包内 %d 个文件 SHA-256 全部匹配，unixnu.toml 校验通过，未包含 scratch-data.img" % len(files))

                # OTA-01: fail-closed data-persist & log-reserve check (use backup files on dry-run rollback-first!)
                eff_toml_path = effective_path(TOML)
                eff_adt_path = effective_path(WHITELIST[1])
                if not _is_reg_file(eff_toml_path):
                    raise OtaError("找不到本机当前 unixnu.toml，已中止更新")
                with open(eff_toml_path, "rb") as fc, open(files[TOML], "rb") as fn:
                    cur_toml_bytes = fc.read()
                    if toml_modified and hashlib.sha256(cur_toml_bytes).hexdigest() != bound_toml_sha:
                        raise OtaError("本机 %s 在兼容性校验前发生变化，已中止更新" % TOML)
                    check_data_store_compat(cur_toml_bytes, fn.read(), cur_adt_path=eff_adt_path if _is_reg_file(eff_adt_path) else None, new_adt_path=files["EFI/UniXNU/Payloads/kernel.macho.adt"])

                # Verify initrd file exists on ESP if new TOML declares default initrd
                with open(files[TOML], "rb") as _fn:
                    _, _new_tinfo = validate_unixnu_toml(_fn.read())
                if _new_tinfo.get("default_initrd"):
                    _rd_err = validate_initrd_with_adt(files["EFI/UniXNU/Payloads/kernel.macho.adt"], _new_tinfo["default_initrd"], esp.root)
                    if _rd_err:
                        raise OtaError("OTA 包 initrd / ADT 校验失败: %s" % _rd_err)

                # OTA-06: verify GPU addon + ADT /chosen/memory-map/GpuAddon compatibility
                gpu_rel = "EFI/UniXNU/Payloads/kernel.macho.gpuaddon"
                adt_rel = "EFI/UniXNU/Payloads/kernel.macho.adt"
                if gpu_rel in files:
                    gerr = validate_gpuaddon_with_adt(files[adt_rel], files[gpu_rel])
                    if gerr:
                        raise OtaError("OTA 包内 GPU addon / ADT 校验失败: %s" % gerr)
                    eff_gpu_for_layout = files[gpu_rel]
                else:
                    local_gpu = effective_path(gpu_rel)
                    gerr = validate_gpuaddon_with_adt(files[adt_rel], local_gpu if (local_gpu and _is_reg_file(local_gpu)) else None)
                    if gerr:
                        raise OtaError("本机现有 GPU addon 与新 ADT 不兼容或无效（%s），已拒绝更新。" % gerr)
                    eff_gpu_for_layout = local_gpu if (local_gpu and _is_reg_file(local_gpu)) else None

                # BLOCKING 4: Validate combined DarwinBoot final memory layout (DarwinBoot.c:1226)
                lerr = validate_boot_set_layout(
                    files["EFI/UniXNU/Payloads/kernel.macho"],
                    files[adt_rel],
                    files["EFI/UniXNU/Payloads/kernel.macho.trustcache"],
                    files["EFI/UniXNU/Payloads/kernel.macho.vroot"],
                    eff_gpu_for_layout,
                    _new_tinfo["normal_initrds"],
                    esp.root,
                )
                if lerr:
                    raise OtaError("新版本启动组合不满足 DarwinBoot 内存布局约束（%s），已拒绝更新。" % lerr)

                seeds = _verify_seeds(esp.root, _new_tinfo, m)
                vroot_path = effective_path(WHITELIST[3])
                cur_vroot = sha256_file(vroot_path) if _is_reg_file(vroot_path) else None
                if cur_vroot != m["required_vroot_sha256"]:
                    msg = ("此更新要求的 macOS 根镜像（kernel.macho.vroot）与本机不一致。\n"
                           "  本机 vroot SHA-256: %s\n  更新要求 SHA-256:  %s\n"
                           "  说明该版本需要重新刷写 16 GiB macos-root 根镜像，不能通过 OTA 升级。已中止，未修改任何文件。\n"
                           "  如确认根镜像兼容，可加 --force-vroot 强制继续。" % (cur_vroot, m["required_vroot_sha256"]))
                    if not a.force_vroot:
                        raise OtaError(msg)
                    log("[!] --force-vroot：忽略 vroot 不一致继续。")
                else:
                    log("[OK] vroot 与本机一致")

                payload = [n for n in WHITELIST if n in files]
                if a.dry_run and need_rollback_first and dry_rb_meta:
                    before = {n: dry_rb_meta.get("files", {}).get(n) for n in payload}
                else:
                    before = hashes_of(esp.root, payload)
                changed = [n for n in payload if before[n] != m["files"][n]["sha256"]]
                lic_changed = False
                if LICENSES in files and _is_reg_file(files[LICENSES]):
                    esp_lic = effective_path(LICENSES_ESP_REL)
                    if not _is_reg_file(esp_lic) or sha256_file(esp_lic) != m["files"][LICENSES]["sha256"]:
                        lic_changed = True
                log("[i] 将更新 %d 个文件: %s" % (len(changed), ", ".join(changed) or "(无变化)"))

                # Check if same-version identical payload (--force no-op) BEFORE enforcing full space threshold
                if not changed and not lic_changed and curv == m["version"] and cur_epoch == m_epoch and cur_base_os == m_base_os and not interrupted:
                    log("[*] 文件已是目标版本，无需写入。")
                    return 0

                reusable_backup_dir = prior = None
                if not interrupted and not need_rollback_first:
                    if not _current_esp_payloads_intact(esp.root):
                        raise OtaError("当前启动文件不完整或损坏，拒绝创建新备份")
                    reusable_backup_dir, prior, history = _plan_backup(esp.root, state, m)
                lic_sz = os.path.getsize(files[LICENSES]) if LICENSES in files and _is_reg_file(files[LICENSES]) else 0
                total = sum(os.path.getsize(files[n]) for n in payload) + lic_sz
                cur_backup_bytes = 0
                max_single = lic_sz
                for n in MANAGED:
                    cp = effective_path(n)
                    if _is_reg_file(cp):
                        csz = os.path.getsize(cp)
                        cur_backup_bytes += csz
                        if csz > max_single:
                            max_single = csz
                for n in payload:
                    nsz = os.path.getsize(files[n])
                    if nsz > max_single:
                        max_single = nsz
                free = _esp_free_bytes(esp.root) - net
                order = [n for n in payload if n != TOML] + ([TOML] if TOML in payload else [])
                intr_meta = _precheck_backup(esp.root) if interrupted else None
                intr_comp = (intr_meta.get("compressed_files") or {}) if intr_meta else {}
                intr_files = (intr_meta.get("files") or {}) if intr_meta else {}
                intr_is_gzip = _backup_is_gzip(intr_meta) if intr_meta else False

                def _backup_entry_info(rel):
                    h = intr_files.get(rel)
                    if h is None:
                        return (None, 0)
                    if intr_is_gzip:
                        if rel not in intr_comp or type(intr_comp[rel].get("raw_size")) is not int:
                            raise OtaError("压缩备份缺少 raw_size 记录: %s" % rel)
                        return (h, intr_comp[rel]["raw_size"])
                    bp = _backup_src_path(esp.root, rel, PREV_DIR)
                    if not _is_reg_file(bp):
                        raise OtaError("备份文件缺失: %s" % bp)
                    return (h, os.path.getsize(bp))

                old_info = {}
                cur_live_info = {}
                new_info = {}
                for rel in WHITELIST:
                    dp = effective_path(rel)
                    if _is_reg_file(dp):
                        cur_live_info[rel] = (sha256_file(dp), os.path.getsize(dp))
                    else:
                        cur_live_info[rel] = (None, 0)
                    old_info[rel] = _backup_entry_info(rel) if interrupted else cur_live_info[rel]
                    if rel in files:
                        new_info[rel] = (m["files"][rel]["sha256"], os.path.getsize(files[rel]))
                esp_lic = effective_path(LICENSES_ESP_REL)
                lic_cur = (sha256_file(esp_lic), os.path.getsize(esp_lic)) if _is_reg_file(esp_lic) else (None, 0)
                lic_old = _backup_entry_info(LICENSES_ESP_REL) if interrupted else lic_cur
                lic_new = (m["files"][LICENSES]["sha256"], os.path.getsize(files[LICENSES])) if (LICENSES in files and _is_reg_file(files[LICENSES])) else None
                cur_toml_prev_sz = os.path.getsize(os.path.join(esp.root, TOML_PREV)) if _is_reg_file(os.path.join(esp.root, TOML_PREV)) else 0
                fwd_peak, rb_peak, _ = _forward_and_rollback_peak_bytes(
                    order, old_info, new_info, cur_toml_prev_sz, old_info[TOML][1], lic_old, lic_new,
                    cur_info=(cur_live_info if interrupted else None),
                    lic_cur=(lic_cur if interrupted else None),
                )
                gz_alloc_reserve = 256 << 10
                fwd_need = max(fwd_peak, 0) + (4 << 20)
                rb_peak_need = (rb_peak + (2 << 20) + gz_alloc_reserve) if rb_peak > 0 else 0
                write_need = max(fwd_need, rb_peak_need)
                tmp_reclaim = 0 if need_rollback_first else _abandoned_tmp_bytes(esp.root, remove=False)
                disposable_staging = 0
                if not interrupted and reusable_backup_dir is None and not need_rollback_first:
                    st_path = os.path.join(esp.root, PREV_STAGING_DIR)
                    try:
                        st_stat = os.lstat(st_path)
                        if stat.S_ISDIR(st_stat.st_mode) and not _path_present(os.path.join(st_path, "ota-backup.json")):
                            disposable_staging = _dir_tree_bytes(st_path)
                    except OSError:
                        pass
                old_reclaim = 0
                if interrupted:
                    old_reclaim = _dir_tree_bytes(os.path.join(esp.root, PREV_OLD_DIR))
                elif reusable_backup_dir == PREV_STAGING_DIR:
                    has_old = _path_present(os.path.join(esp.root, PREV_OLD_DIR))
                    has_prev = _path_present(os.path.join(esp.root, PREV_DIR))
                    if not has_old and has_prev:
                        old_reclaim = _dir_tree_bytes(os.path.join(esp.root, PREV_DIR))
                    elif has_old and not has_prev:
                        old_reclaim = _dir_tree_bytes(os.path.join(esp.root, PREV_OLD_DIR))
                elif reusable_backup_dir == PREV_DIR:
                    old_reclaim = _dir_tree_bytes(os.path.join(esp.root, PREV_OLD_DIR))
                existing_sidecar_rel = None
                existing_sidecar_sha = None
                if toml_modified and _can_inherit_modified_config(state, m):
                    sr = state.get("modified_toml_backup")
                    ss = state.get("modified_toml_backup_sha256")
                    if isinstance(sr, str) and ss == bound_toml_sha and _is_reg_file(os.path.join(esp.root, sr)) and sha256_file(os.path.join(esp.root, sr)) == ss:
                        existing_sidecar_rel = sr
                        existing_sidecar_sha = ss
                sidecar_reserve = len(bound_toml_bytes) if (toml_modified and bound_toml_bytes is not None and existing_sidecar_rel is None) else 0
                if interrupted or reusable_backup_dir is not None:
                    need_bytes = total + max_single + (4 << 20) + sidecar_reserve
                else:
                    need_bytes = max(int(total * 2.5), total * 2 + (4 << 20), cur_backup_bytes + total + max_single + (4 << 20)) + sidecar_reserve
                fwd_need_eff = fwd_need + sidecar_reserve
                rb_peak_need_eff = (rb_peak_need + sidecar_reserve) if rb_peak_need > 0 else 0
                write_need_eff = max(fwd_need_eff, rb_peak_need_eff)
                prebuilt_gzip = None
                post_sidecar_reclaim = 0
                if interrupted or reusable_backup_dir is not None:
                    retry_avail = free + tmp_reclaim + old_reclaim
                    if free < need_bytes or retry_avail < write_need_eff:
                        kind_label = "中断续写" if interrupted else "复用备份续写"
                        if (free + tmp_reclaim) < (2 << 20) or retry_avail < write_need_eff:
                            raise OtaError("macos_esp 剩余空间不足（%s需至少 %.1f MiB，其中正向写入峰值 %.1f MiB / 回退峰值 %.1f MiB；预计可用 %.1f MiB，当前 %.1f MiB）" % (kind_label, write_need_eff / 2**20, fwd_need_eff / 2**20, rb_peak_need_eff / 2**20, retry_avail / 2**20, free / 2**20))
                elif free < need_bytes:
                    if not need_rollback_first:
                        gz = _stage_gzip_backup_local(esp.root, os.path.join(work, "gz-backup"))
                        existing_bk = _dir_tree_bytes(os.path.join(esp.root, prior)) if prior else 0
                        stage_avail = free + tmp_reclaim + disposable_staging
                        stage_need = gz["total_gz_bytes"] + gz_alloc_reserve + sidecar_reserve + (2 << 20)
                        write_avail = stage_avail + existing_bk - (gz["total_gz_bytes"] + gz_alloc_reserve + sidecar_reserve)
                        if stage_avail < stage_need:
                            raise OtaError("macos_esp 剩余空间不足（未压缩备份需 %.1f MiB；启用 gzip 压缩备份暂存仍需 %.1f MiB，预计可用 %.1f MiB，当前剩余 %.1f MiB）" % (need_bytes / 2**20, stage_need / 2**20, stage_avail / 2**20, free / 2**20))
                        if write_avail < write_need:
                            raise OtaError("macos_esp 剩余空间不足（未压缩备份需 %.1f MiB；即使启用 gzip 压缩备份（%.1f MiB），正向写入/回退峰值仍需 %.1f MiB（正向 %.1f MiB / 回退 %.1f MiB），预计可用 %.1f MiB，当前 %.1f MiB）" % (need_bytes / 2**20, gz["total_gz_bytes"] / 2**20, write_need / 2**20, fwd_need / 2**20, rb_peak_need / 2**20, write_avail / 2**20, free / 2**20))
                        prebuilt_gzip = gz
                        post_sidecar_reclaim = existing_bk - (gz["total_gz_bytes"] + gz_alloc_reserve)
                        log("[i] 空间不足以保存未压缩备份（需 %.1f MiB），已自动切换为 gzip 压缩备份（%.1f MiB，写入/回退峰值余量 %.1f MiB）" % (need_bytes / 2**20, gz["total_gz_bytes"] / 2**20, (write_avail - write_need) / 2**20))
                    else:
                        raise OtaError("macos_esp 剩余空间不足：需要约 %.1f MiB，当前 %.1f MiB（dry-run 回退优先路径未模拟 gzip 压缩回退）" % (need_bytes / 2**20, free / 2**20))
                log("[OK] macos_esp: %s，剩余 %.1f MiB" % (esp.root, free / 2**20))

                if a.dry_run:
                    if interrupted:
                        dmeta = intr_meta if intr_meta is not None else _precheck_backup(esp.root)
                        if dmeta.get("target_version") != m["version"]:
                            raise OtaError("[dry-run] 中断续写备份 target_version 不匹配")
                        if dmeta.get("manifest_sha256") != m.get("_manifest_sha256"):
                            raise OtaError("[dry-run] 中断续写备份 manifest_sha256 不匹配")
                        _verify_backup_matches_state(dmeta, state, backup_sha=_meta_hash(esp.root, PREV_DIR))
                    log("[dry-run] 所有检查通过，未写入任何文件。")
                    return 0
                if not a.yes and not a.notify and sys.stdin.isatty():
                    ans = input("确认安装 %s？(y/N) " % m["version"]).strip().lower()
                    if ans != "y":
                        log("已取消。")
                        return 1

                protected_before = _snapshot(esp.root, PROTECTED)

                # 1. backup (preserve existing intact backup if retrying after interrupted write/rollback OR reusable complete backing_up)
                if interrupted:
                    meta = intr_meta if intr_meta is not None else _precheck_backup(esp.root)
                    if meta.get("target_version") != m["version"]:
                        raise OtaError("中断续写失败：备份 target_version（%r）与当前事务目标版本（%s）不匹配，请先回退。" % (meta.get("target_version"), m["version"]))
                    bm_ms = meta.get("manifest_sha256")
                    if not isinstance(bm_ms, str) or bm_ms != m.get("_manifest_sha256"):
                        raise OtaError("中断续写失败：备份 manifest_sha256 缺失或与当前事务不匹配，请先回退。")
                    _verify_backup_matches_state(meta, state, backup_sha=_meta_hash(esp.root, PREV_DIR))
                    if tmp_reclaim > 0:
                        _abandoned_tmp_bytes(esp.root, remove=True)
                    tx_id = state.get("tx_id") or meta.get("tx_id")
                    if not tx_id:
                        tx_id = uuid.uuid4().hex
                        meta = dict(meta)
                        meta["tx_id"] = tx_id
                        write_json_atomic(os.path.join(esp.root, PREV_DIR, "ota-backup.json"), meta)
                        fsync_dir(os.path.join(esp.root, PREV_DIR))
                    log("[i] 检测到上次更新在 %s 阶段中断，已保留原始完整备份（Payloads.prev）不覆盖" % state.get("phase"))
                elif reusable_backup_dir is not None:
                    if tmp_reclaim > 0:
                        _abandoned_tmp_bytes(esp.root, remove=True)
                    tx_id = state["tx_id"]
                    if toml_modified:
                        with open(os.path.join(esp.root, TOML), "rb") as _bt_reuse:
                            cur_toml_reuse = _bt_reuse.read()
                        if hashlib.sha256(cur_toml_reuse).hexdigest() != bound_toml_sha:
                            raise OtaError("本机 %s 在复用备份续写前发生变化，已中止更新" % TOML)
                        bak_rel = _save_modified_toml_backup(
                            esp.root, curv or "unknown", cur_toml_reuse, bound_toml_sha,
                            existing_rel=existing_sidecar_rel, existing_sha=existing_sidecar_sha,
                        )
                        if bak_rel != state.get("modified_toml_backup") or bound_toml_sha != state.get("modified_toml_backup_sha256"):
                            new_st = dict(state)
                            new_st["modified_toml_backup"] = bak_rel
                            new_st["modified_toml_backup_sha256"] = bound_toml_sha
                            write_json_atomic(os.path.join(esp.root, STATE_FILE), new_st)
                            fsync_dir(os.path.join(esp.root, UNIXNU))
                        log("[i] 已确认/补齐修改配置备份: %s" % bak_rel)
                    if reusable_backup_dir == PREV_STAGING_DIR:
                        _commit_staging(esp.root)
                    meta = _precheck_backup(esp.root)
                    log("[i] 复用已完成的当前版本完整备份")
                else:
                    if tmp_reclaim > 0:
                        _abandoned_tmp_bytes(esp.root, remove=True)
                    if disposable_staging > 0:
                        shutil.rmtree(os.path.join(esp.root, PREV_STAGING_DIR), ignore_errors=True)
                        fsync_dir(os.path.join(esp.root, UNIXNU))
                    tx_id = uuid.uuid4().hex
                    _ep_kw = {"target_epoch": m_epoch} if m_epoch > 0 else {}
                    prev_ver_override = None
                    if toml_modified:
                        with open(os.path.join(esp.root, TOML), "rb") as _bt2:
                            cur_toml_now = _bt2.read()
                        if hashlib.sha256(cur_toml_now).hexdigest() != bound_toml_sha:
                            raise OtaError("本机 %s 在备份前发生变化，已中止更新" % TOML)
                        prev_ver_override = _effective_prev_ver_for_modified_toml(esp.root, cur, bound_toml_sha, toml_bytes=cur_toml_now)
                        bak_rel = _save_modified_toml_backup(
                            esp.root, curv or "unknown", cur_toml_now, bound_toml_sha,
                            existing_rel=existing_sidecar_rel, existing_sha=existing_sidecar_sha,
                        )
                        log("[i] 已另存/复用当前修改过的配置备份: %s" % bak_rel)
                        _ep_kw["allow_modified_config"] = True
                        _ep_kw["modified_toml_backup"] = bak_rel
                        _ep_kw["modified_toml_backup_sha256"] = bound_toml_sha
                        if (_esp_free_bytes(esp.root) + post_sidecar_reclaim) < write_need:
                            raise OtaError("另存配置备份后 macos_esp 剩余空间不足以保证写入/回退（需 %.1f MiB），已中止更新" % (write_need / 2**20))
                    _write_state(esp.root, "backing_up", m["version"], m["_manifest_sha256"], tx_id=tx_id,
                                 history_sha256=history, **_ep_kw, **_source_identity(esp.root, cur))
                    do_sync()
                    _backup_swap_hook("before_staging")
                    _promote(esp.root, prior)
                    meta = _create_backup_atomic(esp.root, m["version"], m["_manifest_sha256"], tx_id=tx_id,
                                                 prebuilt_gzip=prebuilt_gzip, prev_ver_override=prev_ver_override)

                # Re-read committed metadata before retiring any generation.
                meta = _precheck_backup(esp.root)
                committed_bk_sha = _meta_hash(esp.root, PREV_DIR)
                _verify_backup_matches_state(meta, {"tx_id": tx_id, "target_version": m["version"],
                                                    "manifest_sha256": m["_manifest_sha256"]}, backup_sha=committed_bk_sha)
                if not interrupted:
                    post_state = _read_state_strict(esp.root)
                    post_allow = toml_modified or _can_inherit_modified_config(post_state, m)
                    _verify_version_state_consistency(esp.root, post_state, installed_version_strict(esp.root),
                                                      allow_modified_config=post_allow)
                    if not _live_matches_backup_files(esp.root, meta, allow_modified_config=post_allow):
                        raise OtaError("备份提交期间来源文件发生变化，已保留所有备份")
                _verify_seeds(esp.root, _new_tinfo, m)

                # 2. write new files (toml last)
                order = [n for n in payload if n != TOML] + ([TOML] if TOML in payload else [])
                written = []
                _ep_kw = {"target_epoch": m_epoch} if m_epoch > 0 else {}
                _write_state(esp.root, "writing", m["version"], m.get("_manifest_sha256"), written, tx_id=tx_id, backup_sha256=committed_bk_sha, **_ep_kw)
                do_sync()
                _backup_swap_hook("after_writing")
                try:
                    old = os.path.join(esp.root, PREV_OLD_DIR)
                    if os.path.isdir(old):
                        shutil.rmtree(old)
                        fsync_dir(os.path.join(esp.root, UNIXNU))
                    if _backup_is_gzip(meta):
                        t_comp = meta["compressed_files"][TOML]
                        _gunzip_atomic(_backup_gz_path(esp.root, TOML), os.path.join(esp.root, TOML_PREV),
                                       max_bytes=t_comp["raw_size"], expected_sha=meta["files"][TOML], expected_size=t_comp["raw_size"])
                    else:
                        copy_fsync(_backup_src_path(esp.root, TOML), os.path.join(esp.root, TOML_PREV))
                    for idx, rel in enumerate(order, 1):
                        _write_step_hook("before", idx, rel)
                        dst = os.path.join(esp.root, rel)
                        copy_fsync(files[rel], dst)
                        if sha256_file(dst) != m["files"][rel]["sha256"]:
                            raise OtaError("写入后校验失败: %s" % rel)
                        written.append(rel)
                        _write_state(esp.root, "writing", m["version"], m.get("_manifest_sha256"), written, tx_id=tx_id, backup_sha256=committed_bk_sha, **_ep_kw)
                        _write_step_hook("after", idx, rel)
                    ver_files = dict(meta["files"])
                    ver_files.update({n: m["files"][n]["sha256"] for n in payload})
                    lic = files.get(LICENSES)
                    if lic:
                        lic_dst = os.path.join(esp.root, LICENSES_ESP_REL)
                        copy_fsync(lic, lic_dst)
                        if sha256_file(lic_dst) != m["files"][LICENSES]["sha256"]:
                            raise OtaError("写入后校验失败: %s" % LICENSES_ESP_REL)
                        ver_files[LICENSES_ESP_REL] = m["files"][LICENSES]["sha256"]
                    _write_step_hook("after", 8, LICENSES)
                    if (not _current_esp_payloads_intact(esp.root) or _snapshot(esp.root) != ver_files
                            or _seeds(esp.root) != seeds or _snapshot(esp.root, PROTECTED) != protected_before):
                        raise OtaError("安装后启动组合或受保护文件复核失败")
                    ver_obj = {
                        "manifest_sha256": m["_manifest_sha256"],
                        "initrd_sha256": seeds,
                        "version": m["version"],
                        "channel": m.get("channel", "stable"),
                        "mode": m.get("mode"),
                        "installed_at": _dt.datetime.now().astimezone().isoformat(timespec="seconds"),
                        "previous_version": _backup_prev_version(meta),
                        "files": ver_files,
                    }
                    if m_epoch > 0:
                        ver_obj["version_epoch"] = m_epoch
                    if m_base_os:
                        ver_obj["base_os"] = m_base_os
                    write_json_atomic(os.path.join(esp.root, VERSION_FILE), ver_obj)
                    _write_step_hook("after", 9, VERSION_FILE)
                    _write_state(esp.root, "complete", m["version"], m.get("_manifest_sha256"), written, tx_id=tx_id, backup_sha256=committed_bk_sha, **_ep_kw)
                    do_sync()
                    _write_step_hook("after", 10, STATE_FILE)
                    protected_after = _snapshot(esp.root, PROTECTED)
                    if protected_after != protected_before:
                        raise OtaError("内部错误：受保护文件发生变化")
                except Exception as e:
                    log("[!] 写入失败: %s —— 正在自动恢复备份" % e)
                    try:
                        _restore_backup(esp.root, expected_state={"phase": "writing", "target_version": m["version"], "manifest_sha256": m.get("_manifest_sha256"), "tx_id": tx_id, "backup_sha256": committed_bk_sha})
                        do_sync()
                    except Exception as re_err:
                        log("[!] 自动恢复备份失败: %s" % re_err)
                        raise OtaError("更新写入失败（%s），且自动恢复备份也失败（%s）。请勿重启，保留 Payloads.prev 并导出诊断日志。" % (e, re_err))
                    raise OtaError("更新写入失败，已自动恢复到更新前的文件: %s" % e)
                log("[OK] 已安装 %s，所有写入文件校验通过；scratch-data.img 与 sharky-boot.cfg 未改动。" % m["version"])
            finally:
                shutil.rmtree(work, ignore_errors=True)
        finally:
            if dry_rb_work is not None:
                shutil.rmtree(dry_rb_work, ignore_errors=True)
            esp.close()

    if a.notify:
        btn = notify_dialog("UniXNU 系统更新",
                            "macOS 系统组件已更新到 %s。\n重启后生效，你的个人数据和软件都会保留。\n\n是否现在重启？" % m["version"],
                            ["稍后重启", "立即重启"], default="稍后重启")
        if btn == "立即重启":
            log("[i] 用户选择立即重启")
            request_reboot()
        else:
            log("[i] 用户选择稍后重启")
    return 0


def _restore_plan(root, expected_state, reclaim_tmps=False):
    _precheck_target_paths(root)
    directory, meta, digest = _rollback_candidate(root, expected_state)
    is_gzip = _backup_is_gzip(meta)
    comp = meta.get("compressed_files") or {}
    ordered = [(r, meta["files"][r]) for r in MANAGED if r != TOML and r in meta["files"]]
    ordered.append((TOML, meta["files"][TOML]))
    # R6-07: Simulate step-by-step cumulative net-growth peak + temp file copy space across ALL restored files!
    cum_net = 0
    peak_need = 0
    for rel, h in ordered:
        dst = os.path.join(root, rel)
        cur_sz = os.path.getsize(dst) if _is_reg_file(dst) else 0
        if h is None:
            cum_net -= cur_sz
            continue
        if _is_reg_file(dst) and sha256_file(dst) == h:
            continue
        if is_gzip:
            if rel not in comp or type(comp[rel].get("raw_size")) is not int:
                raise OtaError("压缩备份缺少 raw_size 记录: %s" % rel)
            ssz = comp[rel]["raw_size"]
        else:
            src = _backup_src_path(root, rel, directory)
            if not _is_reg_file(src):
                raise OtaError("备份文件缺失: %s" % src)
            ssz = os.path.getsize(src)
        step_peak = cum_net + ssz
        if step_peak > peak_need:
            peak_need = step_peak
        cum_net += (ssz - cur_sz)
    tmp_reclaim = _abandoned_tmp_bytes(root, remove=False)
    rb_need = (peak_need + (2 << 20)) if peak_need > 0 else (64 << 10)
    rb_free = _esp_free_bytes(root) + tmp_reclaim
    if rb_free < rb_need:
        raise OtaError("回退预检失败：macos_esp 剩余空间不足（累计峰值需要至少 %.1f MiB，当前 %.1f MiB）" % (rb_need / 2**20, rb_free / 2**20))
    if reclaim_tmps and tmp_reclaim > 0:
        _abandoned_tmp_bytes(root, remove=True)
    return directory, meta, digest, ordered, cum_net, _snapshot(root, PROTECTED)


def _restore_backup(root, expected_state=None):
    directory, meta, digest, ordered, _, prot_before = _restore_plan(root, expected_state, reclaim_tmps=True)
    is_gzip = _backup_is_gzip(meta)
    comp = meta.get("compressed_files") or {}
    _restore_step_hook("start", "")
    prev_ver_val = _backup_prev_version(meta)
    vf = os.path.join(root, VERSION_FILE)
    binding = _restore_binding(meta, digest)
    _write_state(root, "rolling_back", backup_sha256=digest, **binding)
    do_sync()
    restored = {}
    for rel, h in ordered:
        _restore_step_hook("file", rel)
        dst = os.path.join(root, rel)
        if h is None:
            if _is_reg_file(dst):
                os.unlink(dst)
                fsync_dir(os.path.dirname(os.path.abspath(dst)))
            restored[rel] = None
            _restore_step_hook("after", rel)
            continue
        if _is_reg_file(dst) and sha256_file(dst) == h:
            restored[rel] = h
            _restore_step_hook("after", rel)
            continue
        if is_gzip:
            rs = comp[rel]["raw_size"]
            _gunzip_atomic(_backup_gz_path(root, rel, directory), dst, max_bytes=rs, expected_sha=h, expected_size=rs)
        else:
            src = _backup_src_path(root, rel, directory)
            copy_fsync(src, dst)
            if sha256_file(dst) != h:
                raise OtaError("回退写入校验失败: %s" % rel)
        restored[rel] = h
        _restore_step_hook("after", rel)
    actual = _snapshot(root)
    seeds = _seeds(root)
    if (not _current_esp_payloads_intact(root) or any(actual[r] != v for r, v in restored.items())
            or seeds != meta.get("initrd_sha256", {}) or _snapshot(root, PROTECTED) != prot_before):
        raise OtaError("回退后启动组合或受保护文件复核失败")
    _promote(root, directory)
    if prev_ver_val != "factory":
        version = dict(meta.get("previous_version_file") or {})
        version.update(version=prev_ver_val, files=actual, initrd_sha256=seeds)
        rb_epoch = _strict_version_epoch(version, "备份 previous_version_file")
        write_json_atomic(vf, version)
        if rb_epoch > 0:
            restored_ms = version.get("manifest_sha256")
            if not isinstance(restored_ms, str) or not _HEX64_RE.fullmatch(restored_ms):
                raise OtaError("回退目标包含 version_epoch=%d 但缺少有效 manifest_sha256，拒绝清除状态" % rb_epoch)
            _write_state(root, "rolled_back", prev_ver_val, restored_ms, [], tx_id=binding["tx_id"], target_epoch=rb_epoch, backup_sha256=digest)
        else:
            _clear_state(root)
    else:
        if _is_reg_file(vf):
            os.unlink(vf)
            fsync_dir(os.path.dirname(vf))
        _write_state(root, "rolled_back_factory", "factory", binding["manifest_sha256"],
                     tx_id=binding["tx_id"], backup_sha256=digest, source_files=actual)
    do_sync()
    return restored


def cmd_rollback(a, cfg):
    with UpdateLock():
        esp = find_esp(getattr(a, "esp_dir", None), read_only=False, for_rollback=True)
        try:
            verify_esp_unixnu_confinement(esp.root, require_unixnu_dir=True)
            restored = _restore_backup(esp.root, expected_state=_read_state_strict(esp.root))
            for rel, h in restored.items():
                log("  %-52s %s" % (rel, h))
            v = installed_version(esp.root) or {}
            log("[OK] 已回退到上一版本（%s），所有文件校验通过。重启后生效。" % (v.get("version") or "出厂版本"))
            if a.notify:
                btn = notify_dialog("UniXNU 回退", "已回退到上一版本。重启后生效。\n\n是否现在重启？",
                                    ["稍后重启", "立即重启"], default="稍后重启")
                if btn == "立即重启":
                    request_reboot()
            return 0
        finally:
            esp.close()


def _cmd_out(cmd):
    try:
        r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
        return r.stdout.decode("utf-8", "replace")
    except Exception as e:  # noqa: BLE001
        return "ERROR: %s\n" % e


def cmd_diagnose(a, cfg):
    with UpdateLock():
        return _cmd_diagnose_locked(a, cfg)


def _diag_diskutil_list():
    return _cmd_out(["/usr/sbin/diskutil", "list"])


def _collect_secrets(cfg):
    secs = []
    for s in (
        cfg.get("auth_token"),
        cfg.get("_raw_config_token"),
        os.environ.get("UNIXNU_OTA_TOKEN"),
        os.environ.get("UNIXNU_OTA_AUTH_TOKEN"),
    ):
        if isinstance(s, str) and s and s not in secs:
            secs.append(s)
    return sorted(secs, key=len, reverse=True)


def _pick_safe_redaction_marker(secrets):
    for cand in ("***redacted***", "<MASKED_TOKEN>", "<OTA_SECRET_0>", "<OTA_SECRET_1>", "<X_MASK_99>"):
        if not any(s and s in cand for s in secrets):
            return cand
    return "<M_" + uuid.uuid4().hex[:8] + ">"


def _redact_bytes_single_pass(data: bytes, secrets):
    if not secrets or not data:
        return data
    out = data
    repl = _pick_safe_redaction_marker(secrets).encode("utf-8")
    pats = [re.escape(s.encode("utf-8")) for s in secrets if s]
    if not pats:
        return data
    rx = re.compile(b"|".join(pats))
    return rx.sub(lambda _m: repl, out)


def _redact_text_single_pass(text: str, secrets):
    if not secrets or not text:
        return text
    repl = _pick_safe_redaction_marker(secrets)
    pats = [re.escape(s) for s in secrets if s]
    if not pats:
        return text
    rx = re.compile("|".join(pats))
    return rx.sub(lambda _m: repl, text)


def _cmd_diagnose_locked(a, cfg):
    out = a.out
    if not out:
        desk = os.path.expanduser("~/Desktop")
        os.makedirs(desk, exist_ok=True)
        out = os.path.join(desk, "unixnu-ota-diagnose-%s.zip" % _dt.datetime.now().strftime("%Y%m%d-%H%M%S"))
    out = os.path.abspath(out)
    if os.path.exists(out) or os.path.islink(out):
        raise OtaError("诊断输出路径已存在（拒绝覆盖现有文件/目录/符号链接）: %s" % out)
    parent_dir = os.path.dirname(out)
    if not os.path.isdir(parent_dir):
        raise OtaError("诊断输出目录不存在: %s" % parent_dir)

    secrets = _collect_secrets(cfg)
    esp = None
    err = None
    try:
        esp = find_esp(getattr(a, "esp_dir", None), read_only=True)
    except OtaError as e:
        err = str(e)
    try:
        out_real = os.path.realpath(parent_dir)
        if esp:
            esp_real = os.path.realpath(esp.root)
            if out_real == esp_real or out_real.startswith(esp_real + os.sep):
                raise OtaError("禁止将诊断包写入 macos_esp 分区内部: %s" % out)
        # Even if ESP discovery failed (e.g. corrupt ESP or multi-candidate), refuse writing inside any volume containing EFI/UniXNU
        cur_walk = out_real
        while True:
            try:
                os.lstat(os.path.join(cur_walk, UNIXNU))
            except FileNotFoundError:
                pass
            else:
                raise OtaError("禁止将诊断包写入疑似 macos_esp 分区内部（%s）: %s" % (cur_walk, out))
            nxt_walk = os.path.dirname(cur_walk)
            if nxt_walk == cur_walk:
                break
            cur_walk = nxt_walk
        fd, tmp_zip = tempfile.mkstemp(prefix=".unixnu-ota-diag-", suffix=".zip", dir=parent_dir)
        os.close(fd)
        try:
            with zipfile.ZipFile(tmp_zip, "w", zipfile.ZIP_DEFLATED) as z:
                z.writestr("diagnose-info.txt", _redact_text_single_pass(
                    "generated: %s\nclient: %s\nesp: %s\nesp_error: %s\n" % (
                        _dt.datetime.now().astimezone().isoformat(timespec="seconds"), VERSION_CLIENT,
                        esp.root if esp else None, err), secrets))
                z.writestr("system/uname.txt", _redact_text_single_pass(_cmd_out(["/usr/bin/uname", "-a"]), secrets))
                z.writestr("system/sw_vers.txt", _redact_text_single_pass(_cmd_out(["/usr/bin/sw_vers"]), secrets))
                z.writestr("system/diskutil-list.txt", _redact_text_single_pass(_diag_diskutil_list(), secrets))
                z.writestr("system/mount.txt", _redact_text_single_pass(_cmd_out(["/sbin/mount"]), secrets))
                z.writestr("system/df.txt", _redact_text_single_pass(_cmd_out(["/bin/df", "-h"]), secrets))
                if _is_reg_file(LOG_PATH):
                    with open(LOG_PATH, "rb") as lf:
                        z.writestr("logs/unixnu-ota.log", _redact_bytes_single_pass(lf.read(), secrets))
                safe_cfg = {k: v for k, v in cfg.items() if not k.startswith("_")}
                safe_marker = _pick_safe_redaction_marker(secrets)
                if safe_cfg.get("auth_token"):
                    safe_cfg["auth_token"] = safe_marker
                names = ("config/config.redacted.json", "settings/ota.json", "cfg/c0.txt", "parameters")
                cfg_entry = next((name for name in names if not any(sec in name for sec in secrets)), None)
                if cfg_entry is None:
                    cfg_entry = next(c * 12 for c in "abcdefghijklmno" if not any(sec in c * 12 for sec in secrets))
                z.writestr(cfg_entry, _redact_text_single_pass(
                    json.dumps(safe_cfg, indent=2, ensure_ascii=False), secrets))
                if esp:
                    root = esp.root
                    listing = []
                    hashes = []
                    for dp, dns, fns in os.walk(root):
                        dns[:] = [d for d in dns if not d.startswith(".")]
                        for fn in sorted(fns):
                            p = os.path.join(dp, fn)
                            if not _is_reg_file(p):
                                continue
                            rel = os.path.relpath(p, root)
                            safe_rel = _redact_text_single_pass(rel, secrets)
                            try:
                                st = os.stat(p)
                                listing.append("%12d  %s  %s" % (st.st_size, time.strftime("%Y-%m-%d %H:%M:%S", time.localtime(st.st_mtime)), safe_rel))
                            except OSError:
                                continue
                            low = fn.lower()
                            if st.st_size <= 4 << 20 and (low.endswith((".toml", ".cfg", ".json", ".txt", ".log", ".prev")) or "log" in low):
                                try:
                                    with open(p, "rb") as ef:
                                        z.writestr("macos_esp/" + safe_rel, _redact_bytes_single_pass(ef.read(), secrets))
                                except OSError:
                                    pass
                            if rel.startswith(UNIXNU) and st.st_size <= 512 << 20 and not fn.startswith("._"):
                                try:
                                    hashes.append("%s  %s" % (sha256_file(p), safe_rel))
                                except OSError:
                                    pass
                    z.writestr("macos_esp-listing.txt", "\n".join(sorted(listing, key=lambda s: s.split("  ", 2)[-1])) + "\n")
                    z.writestr("macos_esp-unixnu-sha256.txt", "\n".join(sorted(hashes, key=lambda s: s.split("  ", 1)[1])) + "\n")
            # Verify zip integrity AND scan entry names + contents BEFORE committing to final path
            with zipfile.ZipFile(tmp_zip, "r") as z:
                bad = z.testzip()
                if bad:
                    raise OtaError("诊断包校验失败: %s" % bad)
                names = z.namelist()
                for sec in secrets:
                    sec_b = sec.encode("utf-8")
                    for nm in names:
                        if sec in nm:
                            raise OtaError("诊断包文件名中检测到未脱敏令牌，已中止（未写入目标路径）")
                        if sec_b in z.read(nm):
                            raise OtaError("诊断包内容中检测到未脱敏令牌，已中止（未写入目标路径）")
                n = len(names)
            os.chmod(tmp_zip, 0o600)
            try:
                os.link(tmp_zip, out)
            except FileExistsError:
                raise OtaError("诊断输出目标已存在（可能被并发创建），拒绝覆盖: %s" % out)
            os.unlink(tmp_zip)
            fsync_dir(parent_dir)
            tmp_zip = None
        finally:
            if tmp_zip and os.path.exists(tmp_zip):
                try:
                    os.unlink(tmp_zip)
                except OSError:
                    pass
    finally:
        if esp:
            esp.close()
    log("[OK] 诊断日志已导出: %s（%d 个文件）。请把它发给售后。" % (out, n))
    print(out)
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description="UniXNU sheng macOS OTA client")
    ap.add_argument("--config", default=DEFAULT_CONFIG, help="config.json 路径（默认与本脚本同目录）")
    sub = ap.add_subparsers(dest="cmd", required=True)

    c = sub.add_parser("check", help="检查更新")
    c.add_argument("--json", action="store_true")
    c.add_argument("--notify", action="store_true", help="发现更新时提醒，不安装")

    s = sub.add_parser("status", help="显示当前版本与文件哈希")

    u = sub.add_parser("update", help="下载并安装更新")
    u.add_argument("--dry-run", action="store_true")
    u.add_argument("--notify", action="store_true", help="完成后弹窗询问是否重启")
    u.add_argument("--yes", action="store_true")
    u.add_argument("--force", action="store_true", help="即使版本不比当前新也重新安装")
    u.add_argument("--force-vroot", action="store_true")
    u.add_argument("--allow-modified-config", action="store_true", help="仅当 EFI/UniXNU/unixnu.toml 与 ota-version.json 不一致时，另存备份并按当前配置快照继续更新")

    r = sub.add_parser("rollback", help="回退到上一版本")
    r.add_argument("--notify", action="store_true")

    d = sub.add_parser("diagnose", help="导出诊断日志 zip")
    d.add_argument("--out")

    a = ap.parse_args(argv)
    try:
        try:
            cfg = load_config(a.config)
        except Exception as ce:
            if a.cmd == "rollback":
                log("[!] 警告：读取 config.json 失败（%s），离线回退继续执行" % ce)
                cfg = {}
            else:
                raise OtaError("读取配置失败: %s" % ce)
        if a.cmd == "check":
            result = cmd_check(a, cfg)
            if result == 10 and a.notify:
                notify_dialog("UniXNU 发现新版本", "有可用的系统组件更新，请手动检查并确认安装。", ["好"])
                return 0
            return result
        return {"status": cmd_status, "update": cmd_update,
                "rollback": cmd_rollback, "diagnose": cmd_diagnose}[a.cmd](a, cfg)
    except (OtaError, OSError) as e:
        log("[ERROR] %s" % e)
        if getattr(a, "notify", False) and os.environ.get("UNIXNU_OTA_NO_GUI") != "1" and a.cmd == "rollback":
            notify_dialog("UniXNU 回退失败", str(e), ["好"])
        return 2
    except KeyboardInterrupt:
        return 130


if __name__ == "__main__":
    sys.exit(main())
