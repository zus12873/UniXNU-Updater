#!/usr/bin/env python3
"""Unified acceptance test suite for OTA-01 .. OTA-06 across:
  1. publisher/ota-publish.py
  2. client/unixnu-ota.py (with --test-hooks for fault injection, and without for production isolation)
  3. gui/Sources/*.swift (isolated copies compiled for fault injection, plus production .app binary)

100% offline: synthetic stages + local 127.0.0.1 HTTP servers + mock diskutil.
Never touches real ESPs, real LaunchAgents, or any tablet.
"""
from __future__ import annotations

import fcntl
import gzip
import hashlib
import http.server
import io
import json
import os
import shutil
import subprocess
import sys
import tarfile
import struct
import tempfile
import threading
from pathlib import Path
import unittest
import ota_test_support as fixtures
import zipfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
PUB = os.path.join(ROOT, "publisher", "ota-publish.py")
PY_CLI = os.path.join(ROOT, "client", "unixnu-ota.py")
PY_HARNESS = os.path.join(ROOT, "tests", "ota_py_test_harness.py")
SWIFT_PROD_BIN = os.path.join(ROOT, "gui", "build", "UniXNU Updater.app", "Contents", "MacOS", "UniXNU Updater")
SWIFT_SOURCES = [
    os.path.join(ROOT, "gui", "Sources", name)
    for name in ("Core.swift", "Engine.swift", "Update.swift", "Diag.swift", "CLI.swift", "GUI.swift")
]
PY = sys.executable

WHITELIST = [
    "EFI/UniXNU/Payloads/kernel.macho",
    "EFI/UniXNU/Payloads/kernel.macho.adt",
    "EFI/UniXNU/Payloads/kernel.macho.trustcache",
    "EFI/UniXNU/Payloads/kernel.macho.vroot",
    "EFI/UniXNU/Payloads/kernel.macho.crypto-hmac.json",
    "EFI/UniXNU/Payloads/kernel.macho.gpuaddon",
    "EFI/UniXNU/unixnu.toml",
]
STATE = "EFI/UniXNU/ota-state.json"
VERSION = "EFI/UniXNU/ota-version.json"
LICENSE = "EFI/UniXNU/THIRD_PARTY_LICENSES.txt"
PREV = "EFI/UniXNU/Payloads.prev"
META = "ota-backup.json"
CLIENTS = ("python", "swift")
PROTECTED = ["EFI/UniXNU/Payloads/scratch-data.img", "sharky-boot.cfg"]


def build_minimal_adt(include_gpu_addon=True, gpu_addon_bytes=b"\x00" * 16,
                      include_trustcache=True, include_root_policies=True, ramdisk=None, window=None,
                      extra_chosen=None):
    def prop(name, val):
        nb = (name.encode("ascii") + b"\x00").ljust(32, b"\x00")
        pad = (-len(val)) & 3
        return nb + len(val).to_bytes(4, "little") + val + (b"\x00" * pad)
    mm_props = [prop("name", b"memory-map\x00")]
    if include_gpu_addon:
        mm_props.append(prop("GpuAddon", gpu_addon_bytes))
    if include_trustcache:
        mm_props.append(prop("TrustCache", b"\x00" * 16))
    if include_root_policies:
        mm_props.append(prop("RootPolicies", b"\x00" * 16))
    if ramdisk:
        mm_props.append(prop(ramdisk, bytes(16)))
    mm_node = len(mm_props).to_bytes(4, "little") + (0).to_bytes(4, "little") + b"".join(mm_props)
    chosen = [prop("name", b"chosen\x00")]
    if window:
        chosen.append(prop("darwinboot-memory-size", struct.pack("<Q", window)))
    if extra_chosen:
        chosen.append(prop(*extra_chosen))
    ch_node = struct.pack("<II", len(chosen), 1) + b"".join(chosen) + mm_node
    root_node = (1).to_bytes(4, "little") + (1).to_bytes(4, "little") + prop("name", b"device-tree\x00") + ch_node
    return root_node



def make_valid_kernel_macho(tag: bytes) -> bytes:
    """Build a minimal valid ARM64 Mach-O 64-bit kernel satisfying EFI DarwinBoot.c ParseKernelHeader (lines 149-206)."""
    vmaddr = 0xFFFFFE0007004000
    vmsize = 0x4000
    entry = vmaddr + 0x200
    # LC_SEGMENT_64 (72 bytes, 0 sections): cmd=0x19, cmdsize=72, segname=__TEXT, vmaddr, vmsize, fileoff=0, filesize=vmsize, maxprot=5, initprot=5, nsects=0, flags=0
    seg = (
        (0x19).to_bytes(4, "little")
        + (72).to_bytes(4, "little")
        + b"__TEXT".ljust(16, bytes([0]))
        + vmaddr.to_bytes(8, "little")
        + vmsize.to_bytes(8, "little")
        + (0).to_bytes(8, "little")
        + vmsize.to_bytes(8, "little")
        + (5).to_bytes(4, "little")
        + (5).to_bytes(4, "little")
        + (0).to_bytes(4, "little")
        + (0).to_bytes(4, "little")
    )
    # LC_UNIXTHREAD (288 bytes): cmd=5, cmdsize=288, flavor=6 (ARM_THREAD_STATE64), count=68, entry at +272
    thr = (
        (5).to_bytes(4, "little")
        + (288).to_bytes(4, "little")
        + (6).to_bytes(4, "little")
        + (68).to_bytes(4, "little")
        + bytes(256)
        + entry.to_bytes(8, "little")
        + bytes(8)
    )
    cmds = seg + thr
    hdr = (
        (0xFEEDFACF).to_bytes(4, "little")
        + (0x0100000C).to_bytes(4, "little")
        + (0).to_bytes(4, "little")
        + (2).to_bytes(4, "little")
        + (2).to_bytes(4, "little")
        + len(cmds).to_bytes(4, "little")
        + (0).to_bytes(4, "little")
        + (0).to_bytes(4, "little")
    )
    body = hdr + cmds + (tag * 64)
    return body.ljust(vmsize, bytes([0]))[:vmsize]


def make_valid_trustcache(tag: bytes) -> bytes:
    """Build a minimal valid v2 TrustCache satisfying EFI DarwinBoot.c:432-458 ValidTrustCaches()."""
    import hashlib as _hl
    uuid16 = _hl.sha256(b"tc-uuid:" + tag).digest()[:16]
    h1 = _hl.sha256(b"tc-e1:" + tag).digest()[:20]
    h2 = _hl.sha256(b"tc-e2:" + tag).digest()[:20]
    if h1 == h2:
        h2 = bytes([h2[0] ^ 1]) + h2[1:]
    if h1 > h2:
        h1, h2 = h2, h1
    e1 = h1 + bytes([1, 0, 0, 0])
    e2 = h2 + bytes([2, 0, 0, 0])
    tc_body = (2).to_bytes(4, "little") + uuid16 + (2).to_bytes(4, "little") + e1 + e2
    return (1).to_bytes(4, "little") + (8).to_bytes(4, "little") + tc_body


def make_vroot(payload):
    total = 32 + len(payload)
    return b"VROOTB01" + (1).to_bytes(8, "little") + (1).to_bytes(8, "little") + total.to_bytes(8, "little") + payload

def make_gpuaddon(payload):
    total = 24 + len(payload)
    return b"NGPUADD2" + (0).to_bytes(8, "little") + total.to_bytes(8, "little") + payload


def sha(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def snapshot(root):
    if not os.path.isdir(root):
        raise AssertionError("Missing snapshot directory: " + str(root))
    out = {}
    for dp, _, fns in os.walk(root):
        for fn in fns:
            p = os.path.join(dp, fn)
            out[os.path.relpath(p, root)] = sha(p)
    return out


def run(cmd, env=None):
    e = dict(os.environ)
    for k in list(e.keys()):
        if k in ("http_proxy", "https_proxy", "HTTP_PROXY", "HTTPS_PROXY", "all_proxy", "ALL_PROXY") or k.startswith("UNIXNU_OTA_"):
            e.pop(k, None)
    e["UNIXNU_OTA_NO_GUI"] = "1"
    if env:
        e.update(env)
    return fixtures.run(cmd, e)


def make_toml(default_id="xnu", xnu_args="data-persist=2 log-reserve=1024 owner-vg-vfs=1",
              install_args="data-persist=2 log-reserve=1024",
              confirm="ERASE all user data?",
              confirm_titles='["Erase, skip Hello", "Erase, show Hello"]',
              confirm_args='["data-reset=1", "data-reset=2"]',
              include_default=True, install_id="install"):
    boot_block = "[boot]\ntimeout = 3\n"
    if include_default:
        boot_block += 'default = "%s"\n' % default_id
    inst_block = '[[entry]]\nid = "%s"\ntitle = "Install"\n' % install_id
    if confirm is not None:
        inst_block += 'confirm = "%s"\n' % confirm
    if confirm_titles is not None:
        inst_block += "confirm_titles = %s\n" % confirm_titles
    if confirm_args is not None:
        inst_block += "confirm_args = %s\n" % confirm_args
    inst_block += 'type = "xnu"\npath = "Payloads/kernel.macho"\nargs = "%s"\n' % install_args
    return (
        "version = 1\n"
        + boot_block
        + '\n[[entry]]\nid = "xnu"\ntitle = "Boot"\ntype = "xnu"\n'
        + 'path = "Payloads/kernel.macho"\nargs = "%s"\n\n' % xnu_args
        + inst_block
    )


def make_confirm_no_reset_entry(entry_id, args, initrd=None, confirm_args='["quiet=1"]'):
    """A confirm-menu XNU entry that is NOT an install/reset item (confirm_args have no data-reset)."""
    block = (
        '\n[[entry]]\nid = "%s"\ntitle = "Alt"\nconfirm = "Switch to it?"\n'
        'confirm_titles = ["Switch"]\nconfirm_args = %s\n'
        'type = "xnu"\npath = "Payloads/kernel.macho"\nargs = "%s"\n'
        % (entry_id, confirm_args, args)
    )
    if initrd is not None:
        block += 'initrd = "%s"\n' % initrd
    return block


class StaticServer:
    def __init__(self, directory, token=None, redirect_map=None):
        self.directory = directory
        self.token = token
        self.redirect_map = redirect_map or {}
        self.seen_auth = []
        self.seen_paths = []
        outer = self

        class H(http.server.SimpleHTTPRequestHandler):
            def __init__(self, *a, **kw):
                super().__init__(*a, directory=outer.directory, **kw)

            def log_message(self, *a):
                pass

            def do_GET(self):
                auth = self.headers.get("Authorization")
                outer.seen_auth.append(auth)
                outer.seen_paths.append(self.path)
                if self.path in outer.redirect_map:
                    self.send_response(302)
                    self.send_header("Location", outer.redirect_map[self.path])
                    self.end_headers()
                    return
                if outer.token is not None and auth != "Bearer " + outer.token:
                    self.send_response(401)
                    self.end_headers()
                    return
                return super().do_GET()

        fixtures.listen(self, H)

    @property
    def url(self):
        return "http://127.0.0.1:%d" % self.port

    def stop(self):
        fixtures.stop(self)


class OtaAcceptance(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        assert os.path.isfile(SWIFT_PROD_BIN), "Production Swift binary not built: " + SWIFT_PROD_BIN
        cls.tmp = tempfile.mkdtemp(prefix="ota-accept-")

        # Instrument temporary copies, never production sources.
        cls.swift_test_bin = os.path.join(cls.tmp, "unixnu-ota-test-bin")
        cmd = [
            "swiftc", "-swift-version", "5", "-target", "arm64-apple-macos13.0", "-O", "-parse-as-library",
            "-framework", "AppKit", "-framework", "CryptoKit",
            "-o", cls.swift_test_bin,
        ] + fixtures.swift_sources(SWIFT_SOURCES, cls.tmp)
        r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=180)
        assert r.returncode == 0, "Failed to build Swift test binary:\n" + r.stdout.decode()

        cls.keys = os.path.join(cls.tmp, "keys")
        r = run([PY, PUB, "keygen", "--out-dir", cls.keys])
        assert r.returncode == 0, r.stdout.decode()
        cls.priv = os.path.join(cls.keys, "ota_ed25519")
        cls.pub = os.path.join(cls.keys, "ota_ed25519.pub")

        cls.stage_v0 = cls._make_stage(cls.tmp, "stage-v0", tag=b"V0", toml_text=make_toml(xnu_args="data-persist=2 log-reserve=1024 owner-vg-vfs=1 build-tag=v0"))
        cls.stage_v1 = cls._make_stage(cls.tmp, "stage-v1", tag=b"V1", toml_text=make_toml())
        cls.stage_v2 = cls._make_stage(
            cls.tmp, "stage-v2", tag=b"V2",
            toml_text=make_toml(xnu_args="data-persist=2 log-reserve=1024 owner-vg-vfs=1 build-tag=v2"),
        )
        cls.stage_v3 = cls._make_stage(
            cls.tmp, "stage-v3", tag=b"V3",
            toml_text=make_toml(xnu_args="data-persist=2 log-reserve=1024 owner-vg-vfs=1 build-tag=v3"),
        )

        cls.rel_v1_priv = cls._pack(cls.stage_v1, "27.3.1", "rel-v1-priv", mode="private-full")
        cls.rel_v2_priv = cls._pack(cls.stage_v2, "27.3.2", "rel-v2-priv", mode="private-full")
        cls.rel_v2_pub = cls._pack(cls.stage_v2, "27.3.2", "rel-v2-pub", mode="public-oss")
        cls.rel_v3_priv = cls._pack(cls.stage_v3, "27.3.3", "rel-v3-priv", mode="private-full")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp, ignore_errors=True)

    @classmethod
    def _make_stage(cls, parent, name, tag=b"V1", toml_text=None, vroot_seed=b"VROOT_SHARED_SEED"):
        st = os.path.join(parent, name)
        shutil.rmtree(st, ignore_errors=True)
        pdir = os.path.join(st, "EFI/UniXNU/Payloads")
        os.makedirs(pdir, exist_ok=True)
        for fn, data in [
            ("kernel.macho", make_valid_kernel_macho(tag)),
            ("kernel.macho.adt", build_minimal_adt(include_gpu_addon=True)),
            ("kernel.macho.trustcache", make_valid_trustcache(tag)),
            ("kernel.macho.vroot", make_vroot(vroot_seed * 64)),
            ("kernel.macho.crypto-hmac.json", b'{"tag":"' + tag + b'"}\n'),
            ("kernel.macho.gpuaddon", make_gpuaddon(b"GPUADDON_libCoreFP_" + tag * 64)),
            ("scratch-data.img", b"PROTECTED_USER_DATA_" * 128),
        ]:
            with open(os.path.join(pdir, fn), "wb") as f:
                f.write(data)
        with open(os.path.join(st, "sharky-boot.cfg"), "wb") as f:
            f.write(b"default=macos\n")
        with open(os.path.join(st, "EFI/UniXNU/unixnu.toml"), "w", encoding="utf-8") as f:
            f.write(toml_text if toml_text is not None else make_toml())
        return st

    @classmethod
    def _pack(cls, stage, version, out_name, mode="private-full", extra_args=None):
        out = os.path.join(cls.tmp, out_name)
        shutil.rmtree(out, ignore_errors=True)
        cmd = [PY, PUB, "pack", "--stage", stage, "--version", version, "--out", out,
               "--privkey", cls.priv, "--mode", mode, "--notes", "acceptance " + version]
        if extra_args:
            cmd.extend(extra_args)
        r = run(cmd)
        assert r.returncode == 0, r.stdout.decode()
        return out

    def fresh_esp(self, name, stage=None, with_existing_backup=False):
        src = stage or self.stage_v1
        esp = os.path.join(self.tmp, name)
        shutil.rmtree(esp, ignore_errors=True)
        shutil.copytree(src, esp)
        if with_existing_backup:
            # Seed a realistic existing valid Payloads.prev backup from DISTINCT stage_v0 (27.3.0 -> 27.3.1)
            prev = os.path.join(esp, "EFI/UniXNU/Payloads.prev")
            os.makedirs(prev, exist_ok=True)
            files_map = {}
            for rel in WHITELIST:
                full = os.path.join(self.stage_v0, rel)
                dst = os.path.join(prev, os.path.basename(rel))
                shutil.copy2(full, dst)
                files_map[rel] = sha(full)
            shutil.copy2(os.path.join(self.stage_v0, "EFI/UniXNU/unixnu.toml"), os.path.join(esp, "EFI/UniXNU/unixnu.toml.prev"))
            live_map = {rel: sha(os.path.join(esp, rel)) for rel in WHITELIST if os.path.isfile(os.path.join(esp, rel))}
            live_map["EFI/UniXNU/THIRD_PARTY_LICENSES.txt"] = None
            with open(os.path.join(esp, "EFI/UniXNU/ota-version.json"), "w", encoding="utf-8") as f:
                json.dump({
                    "version": "27.3.1",
                    "channel": "stable",
                    "mode": "private-full",
                    "installed_at": "2026-12-23T00:00:00+08:00",
                    "previous_version": "27.3.0",
                    "files": live_map,
                }, f)
            with open(os.path.join(prev, "ota-backup.json"), "w", encoding="utf-8") as f:
                json.dump({
                    "schema_version": 2,
                    "previous_version": "27.3.0",
                    "from_version": "27.3.0",
                    "tx_id": "seed-tx-2730-to-2731",
                    "target_version": "27.3.1",
                    "manifest_sha256": "a" * 64,
                    "backed_up_at": "2026-12-23T00:00:00Z",
                    "files": files_map,
                }, f)
        return esp

    def write_cfg(self, name, obj):
        d = os.path.join(self.tmp, name)
        shutil.rmtree(d, ignore_errors=True)
        os.makedirs(d, exist_ok=True)
        shutil.copy2(self.pub, os.path.join(d, "ota_ed25519.pub"))
        cfg = {
            "channel": "stable", "github_repo": "", "mirrors": [], "manifest_urls": [],
            "base_url": "", "auth_hosts": [], "auth_token": "", "public_key": "ota_ed25519.pub",
            "timeout_seconds": 10,
        }
        cfg.update(obj)
        p = os.path.join(d, "config.json")
        with open(p, "w", encoding="utf-8") as f:
            json.dump(cfg, f)
        return p

    def resign(self, webdir):
        mp = os.path.join(webdir, "manifest.json")
        if os.path.exists(mp + ".sig"):
            os.remove(mp + ".sig")
        r = subprocess.run(["/usr/bin/ssh-keygen", "-Y", "sign", "-f", self.priv, "-n", "unixnu-ota", mp],
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30)
        assert r.returncode == 0, r.stderr

    def mutate_signed_release(self, name, base_rel, *, toml_bytes=None, drop_member=None, vroot_bytes=None, version=None, kernel_bytes=None, adt_bytes=None):
        wr = os.path.join(self.tmp, name)
        shutil.rmtree(wr, ignore_errors=True)
        shutil.copytree(base_rel, wr)
        mp = os.path.join(wr, "manifest.json")
        with open(mp, "r", encoding="utf-8") as f:
            m = json.load(f)
        if version is not None:
            m["version"] = version
        tp = os.path.join(wr, m["tarball"]["filename"])
        with tarfile.open(tp, "r:gz") as tf:
            members = [(mem, tf.extractfile(mem).read()) for mem in tf.getmembers()]
        with tarfile.open(tp, "w:gz") as tf:
            for mem, data in members:
                if drop_member and mem.name == drop_member:
                    continue
                if toml_bytes is not None and mem.name == "EFI/UniXNU/unixnu.toml":
                    data = toml_bytes
                if vroot_bytes is not None and mem.name == "EFI/UniXNU/Payloads/kernel.macho.vroot":
                    data = vroot_bytes
                if kernel_bytes is not None and mem.name == "EFI/UniXNU/Payloads/kernel.macho":
                    data = kernel_bytes
                if adt_bytes is not None and mem.name == "EFI/UniXNU/Payloads/kernel.macho.adt":
                    data = adt_bytes
                mem.size = len(data)
                tf.addfile(mem, io.BytesIO(data))
                if mem.name in m["files"]:
                    m["files"][mem.name]["sha256"] = hashlib.sha256(data).hexdigest()
                    m["files"][mem.name]["size"] = len(data)
        if vroot_bytes is not None:
            m["required_vroot_sha256"] = hashlib.sha256(vroot_bytes).hexdigest()
        m["tarball"]["sha256"] = sha(tp)
        m["tarball"]["size"] = os.path.getsize(tp)
        with open(mp, "w", encoding="utf-8") as f:
            json.dump(m, f, indent=2, sort_keys=True)
        self.resign(wr)
        return wr

    def run_client(self, kind, cfg, action, esp=None, extra=None, env=None, production=False):
        e = {
            "TMPDIR": self.tmp,
            "OTA_SHARED_DIR": os.path.join(self.tmp, "unixnu-ota-lock"),
            "UNIXNU_OTA_LOG": os.path.join(self.tmp, "accept-%s.log" % kind),
            "UNIXNU_OTA_LOCK_FILE": os.path.join(self.tmp, "accept-%s.lock" % kind),
        }
        if env:
            e.update(env)
        extra = list(extra or [])
        if kind == "python":
            cmd = [PY, PY_CLI if production else PY_HARNESS]
            cmd += ["--config", cfg, action]
            if action == "update":
                cmd.append("--yes")
            if esp is not None:
                cmd += ["--esp-dir", esp]
            cmd += extra
        else:
            binary = SWIFT_PROD_BIN if production else self.swift_test_bin
            cmd = [binary, "--" + action, "--config", cfg]
            if esp is not None:
                if production:
                    cmd += ["--esp-dir", esp]
                else:
                    e["OTA_ESP_ROOT"] = str(esp)
            cmd += extra
        return run(cmd, env=e)

    def config_for(self, name, release):
        server = StaticServer(release)
        self.addCleanup(server.stop)
        return self.write_cfg("cfg-" + name, {"base_url": server.url})

    def rejected(self, kind, cfg, esp, reason, action="update", **kwargs):
        before = snapshot(esp)
        r = self.run_client(kind, cfg, action, esp=str(esp), **kwargs)
        self.assertEqual(r.returncode, 2, r.stdout)
        self.assertIn(reason, r.stdout.decode(), (kind, r.stdout))
        self.assertNotIn(b"Traceback", r.stdout)
        self.assertEqual(snapshot(esp), before)
        return r

    def accepted(self, kind, cfg, esp, action="update", **kwargs):
        r = self.run_client(kind, cfg, action, esp=str(esp), **kwargs)
        self.assertEqual(r.returncode, 0, r.stdout.decode())
        return r

    def publisher_rejects(self, stage, reason, label, good=None, mode="private-full"):
        out = Path(self.tmp, "rejected-" + label)
        args = [PY, PUB, "pack", "--stage", stage, "--version", "27.3.8", "--mode", mode,
                "--privkey", self.priv, "--out", str(out)]
        control = list(args)
        control[4] = good or self.stage_v2
        control[-1] += "-control"
        result = run(control)
        self.assertEqual(result.returncode, 0, result.stdout)
        self.assertTrue(Path(control[-1], "manifest.json").is_file())
        result = run(args)
        self.assertEqual(result.returncode, 2, result.stdout)
        self.assertIn("[ERROR]", result.stdout.decode())
        self.assertIn(reason, result.stdout.decode())
        for bad in (b"usage:", b"required:", b"Traceback", b"unrecognized arguments"):
            self.assertNotIn(bad, result.stdout)
        self.assertFalse((out / "manifest.json").exists())

    # =========================================================================
    # OTA-01: TOML validation + escape/quoted-key/duplicate bypasses
    # =========================================================================
    def test_01_ota01_toml_validation_all_three(self):
        bad_cases = [
            ("default_is_install", make_toml(default_id="install")),
            ("default_has_data_reset", make_toml(xnu_args="data-persist=2 data-reset=2 log-reserve=1024")),
            ("default_has_data_reset_1", make_toml(xnu_args="data-persist=2 data-reset=1 log-reserve=1024")),
            ("default_unicode_escape_reset", make_toml(xnu_args=r"data-persist=2 data\u002dreset=2 log-reserve=1024")),
            ("post_decode_nul_key_bypass", make_toml() + '\n[[entry]]\nid = "sneaky"\ntitle = "S"\ntype = "xnu"\npath = "Payloads/kernel.macho"\n"args\\u0000suffix" = "data-persist=2 data-reset=2"\n'),
            ("post_decode_nul_value_bypass", make_toml(xnu_args=r"-v\u0000 data-persist=2 log-reserve=1024")),
            ("efi_unsupported_escape_b", make_toml(xnu_args=r"data-persist=2 \b log-reserve=1024")),
            ("efi_unsupported_escape_f", make_toml(xnu_args=r"data-persist=2 \f log-reserve=1024")),
            ("efi_unsupported_triple_quote", make_toml().replace('args = "data-persist=2 log-reserve=1024 owner-vg-vfs=1"', 'args = """data-persist=2 log-reserve=1024"""')),
            ("default_uppercase_type_XNU", make_toml().replace('type = "xnu"\npath = "Payloads/kernel.macho"\nargs = "data-persist=2 log-reserve=1024 owner-vg-vfs=1"', 'type = "XNU"\npath = "Payloads/kernel.macho"\nargs = "data-persist=2 log-reserve=1024 owner-vg-vfs=1"')),
            ("default_missing_path", make_toml().replace('path = "Payloads/kernel.macho"\nargs = "data-persist=2 log-reserve=1024 owner-vg-vfs=1"', 'args = "data-persist=2 log-reserve=1024 owner-vg-vfs=1"')),
            ("confirm_args_too_long_no_base_args_1016", make_toml(install_args="", confirm_titles='["A"]', confirm_args='["' + ("x" * 1016) + '"]')),
            ("non_ascii_u00a0_escape", make_toml(xnu_args=r"\u00a0data-persist=2 log-reserve=1024")),
            ("non_ascii_u00e9_default", make_toml(default_id=r"\u00e9")),
            ("post_decode_U00000000_nul", make_toml(xnu_args=r"-v\U00000000 data-persist=2 log-reserve=1024")),
            ("toml_empty_array_subtable", 'a = []\n[a.b]\nc = 1\n' + make_toml()),
            ("xnu_int_underscore_rejected", make_toml(xnu_args="data-persist=2 log-reserve=1_024")),
            ("default_quoted_key_reset", make_toml().replace('args = "data-persist=2 log-reserve=1024 owner-vg-vfs=1"', '"args" = "data-persist=2 data-reset=2 log-reserve=1024"')),
            ("default_missing", make_toml(include_default=False)),
            ("default_top_level_only", 'version = 1\ndefault = "xnu"\n[boot]\ntimeout = 3\n[[entry]]\nid = "xnu"\ntitle = "Boot"\ntype = "xnu"\npath = "Payloads/kernel.macho"\nargs = "data-persist=2 log-reserve=1024"\n'),
            ("default_int_type", make_toml().replace('default = "xnu"', "default = 1")),
            ("default_disabled", make_toml().replace('id = "xnu"\n', 'id = "xnu"\nenabled = false\n')),
            ("default_nonexistent", make_toml(default_id="ghost")),
            ("default_non_xnu", make_toml().replace('type = "xnu"\npath = "Payloads/kernel.macho"\nargs = "data-persist=2 log-reserve=1024 owner-vg-vfs=1"', 'type = "efi"\npath = "EFI/BOOT/BOOTAA64.EFI"\nargs = ""')),
            ("confirm_args_no_confirm", make_toml(confirm=None, confirm_args='["data-reset=1", "data-reset=2"]')),
            ("confirm_whitespace_only", make_toml(confirm=r" 	")),
            ("confirm_missing_titles", make_toml(confirm_titles=None)),
            ("confirm_titles_len_mismatch", make_toml(confirm_titles='["Only one"]')),
            ("confirm_args_too_long", make_toml(confirm_titles='["A"]', confirm_args='["' + ("x" * 1020) + '"]')),
            ("unconfirmed_data_reset", make_toml(confirm=None, confirm_titles=None, confirm_args=None, install_args="data-persist=2 data-reset=2 log-reserve=1024")),
            ("duplicate_key", make_toml().replace('timeout = 3\n', 'timeout = 3\ntimeout = 5\n')),
            ("duplicate_boot_table", make_toml() + '\n[boot]\ntimeout = 9\n'),
            ("duplicate_entry_id", make_toml() + '\n[[entry]]\nid = "xnu"\ntitle = "Dup"\ntype = "xnu"\npath = "Payloads/kernel.macho"\nargs = "data-persist=2 log-reserve=1024"\n'),
            ("unterminated_string", make_toml() + '\nfoo = "unterminated\n'),
        ]
        for label, bad_toml in bad_cases:
            st = self._make_stage(self.tmp, "bad-toml-" + label, tag=b"B", toml_text=bad_toml)
            out_dir = os.path.join(self.tmp, "pub-bad-" + label)
            r_pub = run([PY, PUB, "pack", "--stage", st, "--version", "27.3.9", "--out", out_dir,
                         "--privkey", self.priv, "--mode", "private-full"])
            self.assertNotEqual(r_pub.returncode, 0, "publisher unexpectedly accepted " + label)

            wr = self.mutate_signed_release("wr-bad-" + label, self.rel_v2_priv, toml_bytes=bad_toml.encode("utf-8"))
            srv = StaticServer(wr)
            try:
                cfg = self.write_cfg("cfg-bad-" + label, {"base_url": srv.url})
                for kind in ("python", "swift"):
                    esp = self.fresh_esp("esp-bad-%s-%s" % (label, kind), with_existing_backup=True)
                    before = snapshot(esp)
                    r = self.run_client(kind, cfg, "update", esp=esp)
                    self.assertNotEqual(r.returncode, 0, "%s unexpectedly accepted %s:\n%s" % (kind, label, r.stdout.decode()))
                    self.assertEqual(before, snapshot(esp), "%s modified ESP on %s" % (kind, label))
            finally:
                srv.stop()

    # =========================================================================
    # OTA-01: XNU PE_parse_boot_argn semantics (last-wins, hex, duplicates, corrupt current)
    # =========================================================================
    def test_02_ota01_data_persist_and_log_reserve_guards(self):
        cases = [
            ("drop_data_persist", make_toml(xnu_args="log-reserve=1024 owner-vg-vfs=1")),
            ("data_persist_zero", make_toml(xnu_args="data-persist=0 log-reserve=1024 owner-vg-vfs=1")),
            ("data_persist_last_wins_zero", make_toml(xnu_args="data-persist=2 data-persist=0 log-reserve=1024")),
            ("data_persist_hex_zero", make_toml(xnu_args="data-persist=0x0 log-reserve=1024")),
            ("data_persist_invalid", make_toml(xnu_args="data-persist=abc log-reserve=1024")),
            ("change_log_reserve_dec", make_toml(xnu_args="data-persist=2 log-reserve=512 owner-vg-vfs=1")),
            ("change_log_reserve_hex", make_toml(xnu_args="data-persist=2 log-reserve=0x200 owner-vg-vfs=1")),
            ("change_log_reserve_last_wins", make_toml(xnu_args="data-persist=2 log-reserve=1024 log-reserve=512")),
            ("change_log_reserve_nondefault", make_toml() + "\n[[entry]]\nid = \"xnu-alt\"\ntitle = \"Alt\"\ntype = \"xnu\"\npath = \"Payloads/kernel.macho\"\nargs = \"data-persist=2 log-reserve=512\"\n"),
        ]
        for label, bad_toml in cases:
            wr = self.mutate_signed_release("wr-dp-" + label, self.rel_v2_priv, toml_bytes=bad_toml.encode("utf-8"))
            srv = StaticServer(wr)
            try:
                cfg = self.write_cfg("cfg-dp-" + label, {"base_url": srv.url})
                for kind in ("python", "swift"):
                    esp = self.fresh_esp("esp-dp-%s-%s" % (label, kind), with_existing_backup=True)
                    before = snapshot(esp)
                    r = self.run_client(kind, cfg, "update", esp=esp)
                    self.assertNotEqual(r.returncode, 0, "%s unexpectedly accepted %s:\n%s" % (kind, label, r.stdout.decode()))
                    self.assertEqual(before, snapshot(esp), "%s modified ESP on %s" % (kind, label))
            finally:
                srv.stop()

        # Fail-closed when current ESP unixnu.toml is corrupt/unparseable
        srv = StaticServer(self.rel_v2_priv)
        try:
            cfg = self.write_cfg("cfg-corrupt-cur-toml", {"base_url": srv.url})
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-corrupt-cur-" + kind)
                with open(os.path.join(esp, "EFI/UniXNU/unixnu.toml"), "w", encoding="utf-8") as f:
                    f.write('version = 1\n[boot]\ndefault = "unterminated\n')
                before = snapshot(esp)
                r = self.run_client(kind, cfg, "update", esp=esp)
                self.assertEqual(r.returncode, 2, r.stdout)
                self.assertIn("无法解析本机当前", r.stdout.decode())
                self.assertEqual(before, snapshot(esp), "%s modified ESP with corrupt current TOML" % kind)
        finally:
            srv.stop()

    # =========================================================================
    # OTA-02: Interruptions (every file + mid-backup-swap + corrupt state + target mismatch)
    # =========================================================================
    def test_03_ota02_interrupt_after_every_file_and_retry(self):
        srv = StaticServer(self.rel_v2_priv)
        srv_v1 = StaticServer(self.rel_v1_priv)
        try:
            cfg = self.write_cfg("cfg-int", {"base_url": srv.url})
            cfg_v1 = self.write_cfg("cfg-int-v1", {"base_url": srv_v1.url})
            for kind in ("python", "swift"):
                # (a) Interrupt after EVERY file replacement 1..7 -> retry succeeds -> rollback restores exact v1
                for step in range(1, 8):
                    esp = self.fresh_esp("esp-int-%s-%d" % (kind, step))
                    orig = snapshot(esp)
                    r_fail = self.run_client(kind, cfg, "update", esp=esp, env={"UNIXNU_OTA_TEST_FAIL_AFTER": str(step)})
                    self.assertEqual(r_fail.returncode, 99, r_fail.stdout)
                    st_path = os.path.join(esp, "EFI/UniXNU/ota-state.json")
                    self.assertTrue(os.path.isfile(st_path), "%s step=%d missing ota-state.json" % (kind, step))
                    st = json.loads(Path(st_path).read_bytes())
                    self.assertEqual(st.get("phase"), "writing")
                    self.assertEqual(st["written_files"], WHITELIST[:step])
                    for i, rel in enumerate(WHITELIST):
                        self.assertEqual(sha(Path(esp, rel)), sha(Path(self.stage_v2, rel)) if i < step else orig[rel])
                    self.assertEqual(st["tx_id"], json.loads(Path(esp, PREV, META).read_bytes())["tx_id"])
                    self.assertEqual(st.get("target_version"), "27.3.2")
                    self.assertEqual(sha(os.path.join(esp, PROTECTED[0])), orig[PROTECTED[0]])
                    self.assertEqual(sha(os.path.join(esp, PROTECTED[1])), orig[PROTECTED[1]])

                    r_retry = self.run_client(kind, cfg, "update", esp=esp)
                    self.assertEqual(r_retry.returncode, 0, "%s step=%d retry failed:\n%s" % (kind, step, r_retry.stdout.decode()))
                    st2 = json.loads(Path(st_path).read_bytes())
                    self.assertEqual(st2.get("phase"), "complete")
                    self.assertEqual(st2.get("version"), "27.3.2")
                    self.assertEqual(sha(os.path.join(esp, "EFI/UniXNU/Payloads/kernel.macho")),
                                     sha(os.path.join(self.stage_v2, "EFI/UniXNU/Payloads/kernel.macho")))

                    r_rb = self.run_client(kind, cfg, "rollback", esp=esp)
                    self.assertEqual(r_rb.returncode, 0, "%s step=%d rollback failed:\n%s" % (kind, step, r_rb.stdout.decode()))
                    for rel in WHITELIST + PROTECTED:
                        self.assertEqual(sha(os.path.join(esp, rel)), orig[rel], "%s step=%d mismatch on %s" % (kind, step, rel))

                # (b) Mid-rename backup swap interruption (backing_up + Payloads.prev.old) -> auto-recovers original backup!
                esp_swap = self.fresh_esp("esp-swap-" + kind, with_existing_backup=True)
                orig_backup_kernel = sha(os.path.join(esp_swap, "EFI/UniXNU/Payloads.prev/kernel.macho"))
                r_sw = self.run_client(kind, cfg, "update", esp=esp_swap, env={"UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "after_old"})
                self.assertEqual(r_sw.returncode, 98, r_sw.stdout)
                self.assertTrue(os.path.isdir(os.path.join(esp_swap, "EFI/UniXNU/Payloads.prev.old")))
                self.assertFalse(os.path.exists(os.path.join(esp_swap, "EFI/UniXNU/Payloads.prev")))
                # Retry recovers Payloads.prev.old first, then completes clean update to v2
                r_sw_retry = self.run_client(kind, cfg, "update", esp=esp_swap)
                self.assertEqual(r_sw_retry.returncode, 0, "%s mid-swap retry failed:\n%s" % (kind, r_sw_retry.stdout.decode()))
                self.assertEqual(json.loads(Path(os.path.join(esp_swap, "EFI/UniXNU/ota-state.json")).read_bytes()).get("version"), "27.3.2")
                # Also verify rollback can recover directly from backing_up + Payloads.prev.old!
                esp_swap2 = self.fresh_esp("esp-swap-rb-" + kind, with_existing_backup=True)
                r_sw2 = self.run_client(kind, cfg, "update", esp=esp_swap2, env={"UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "after_old"})
                self.assertEqual(r_sw2.returncode, 98, r_sw2.stdout)
                r_sw2_rb = self.run_client(kind, cfg, "rollback", esp=esp_swap2)
                self.assertEqual(r_sw2_rb.returncode, 0, "%s rollback from backing_up failed:\n%s" % (kind, r_sw2_rb.stdout.decode()))
                self.assertEqual(sha(os.path.join(esp_swap2, "EFI/UniXNU/Payloads/kernel.macho")), orig_backup_kernel)

                # (c) Corrupt ota-state.json -> fail-closed, refuses normal update, zero writes!
                esp_corrupt = self.fresh_esp("esp-corrupt-state-" + kind, with_existing_backup=True)
                with open(os.path.join(esp_corrupt, "EFI/UniXNU/ota-state.json"), "w", encoding="utf-8") as f:
                    f.write("{corrupt json!!!")
                snap_corrupt = snapshot(esp_corrupt)
                r_cs = self.run_client(kind, cfg, "update", esp=esp_corrupt)
                self.assertNotEqual(r_cs.returncode, 0, "%s ignored corrupt ota-state.json" % kind)
                self.assertEqual(snap_corrupt, snapshot(esp_corrupt))

                # (d) Interrupted v2->v3 retry pointed at OLDER v1 (downgrade) -> must restore v2 first & reject downgrade!
                esp_dg = self.fresh_esp("esp-dg-" + kind)
                self.assertEqual(self.run_client(kind, cfg, "update", esp=esp_dg).returncode, 0)  # now at 27.3.2
                srv_v3 = StaticServer(self.rel_v3_priv)
                try:
                    cfg_v3 = self.write_cfg("cfg-v3-" + kind, {"base_url": srv_v3.url})
                    r_half = self.run_client(kind, cfg_v3, "update", esp=esp_dg, env={"UNIXNU_OTA_TEST_FAIL_AFTER": "2"})
                    self.assertEqual(r_half.returncode, 99, r_half.stdout)
                    # Now retry with v1 (downgrade from 27.3.2 -> 27.3.1)!
                    r_dg = self.run_client(kind, cfg_v1, "update", esp=esp_dg)
                    self.assertNotEqual(r_dg.returncode, 0, "%s allowed downgrade on interrupted retry!" % kind)
                    # Verify it restored clean 27.3.2 instead of leaving mixed v2/v3 or installing v1
                    self.assertEqual(sha(os.path.join(esp_dg, "EFI/UniXNU/Payloads/kernel.macho")),
                                     sha(os.path.join(self.stage_v2, "EFI/UniXNU/Payloads/kernel.macho")))
                finally:
                    srv_v3.stop()
        finally:
            srv.stop()
            srv_v1.stop()

    # =========================================================================
    # OTA-02: Rollback pre-check, whitelist, null entries, tail-corrupt, restore failure
    # =========================================================================
    def test_04_ota02_corrupt_backup_and_restore_failure(self):
        srv = StaticServer(self.rel_v2_priv)
        try:
            cfg = self.write_cfg("cfg-rb-err", {"base_url": srv.url})
            for kind in ("python", "swift"):
                # (a) Corrupt LAST file in backup (unixnu.toml) -> pre-check rejects with ZERO writes!
                esp = self.fresh_esp("esp-corrupt-bk-" + kind)
                self.assertEqual(self.run_client(kind, cfg, "update", esp=esp).returncode, 0)
                with open(os.path.join(esp, "EFI/UniXNU/Payloads.prev/unixnu.toml"), "ab") as f:
                    f.write(b"\n# CORRUPTED\n")
                before = snapshot(esp)
                r = self.run_client(kind, cfg, "rollback", esp=esp)
                self.assertNotEqual(r.returncode, 0, "%s accepted corrupt backup" % kind)
                self.assertEqual(before, snapshot(esp), "%s mutated ESP when backup was corrupt" % kind)

                # (b) Rollback pre-check rejects missing required file in ota-backup.json
                esp_miss = self.fresh_esp("esp-miss-bk-" + kind)
                self.assertEqual(self.run_client(kind, cfg, "update", esp=esp_miss).returncode, 0)
                bk_meta_p = os.path.join(esp_miss, "EFI/UniXNU/Payloads.prev/ota-backup.json")
                bk_meta = json.loads(Path(bk_meta_p).read_bytes())
                bk_meta["files"].pop("EFI/UniXNU/Payloads/kernel.macho", None)
                Path(bk_meta_p).write_text(json.dumps(bk_meta))
                before_m = snapshot(esp_miss)
                r_m = self.run_client(kind, cfg, "rollback", esp=esp_miss)
                self.assertNotEqual(r_m.returncode, 0, "%s accepted backup missing required kernel.macho" % kind)
                self.assertEqual(before_m, snapshot(esp_miss))

                # (c) Rollback pre-check rejects null entry for required file (cannot delete existing required file!)
                esp_null = self.fresh_esp("esp-null-bk-" + kind)
                self.assertEqual(self.run_client(kind, cfg, "update", esp=esp_null).returncode, 0)
                bk_meta_p = os.path.join(esp_null, "EFI/UniXNU/Payloads.prev/ota-backup.json")
                bk_meta = json.loads(Path(bk_meta_p).read_bytes())
                bk_meta["files"]["EFI/UniXNU/Payloads/kernel.macho"] = None
                Path(bk_meta_p).write_text(json.dumps(bk_meta))
                before_n = snapshot(esp_null)
                r_n = self.run_client(kind, cfg, "rollback", esp=esp_null)
                self.assertNotEqual(r_n.returncode, 0, "%s accepted null entry for required file" % kind)
                self.assertEqual(before_n, snapshot(esp_null))

                # (d) Rollback pre-check rejects out-of-whitelist path (e.g. sharky-boot.cfg: null)
                esp_wl = self.fresh_esp("esp-wl-bk-" + kind)
                self.assertEqual(self.run_client(kind, cfg, "update", esp=esp_wl).returncode, 0)
                bk_meta_p = os.path.join(esp_wl, "EFI/UniXNU/Payloads.prev/ota-backup.json")
                bk_meta = json.loads(Path(bk_meta_p).read_bytes())
                bk_meta["files"]["sharky-boot.cfg"] = None
                Path(bk_meta_p).write_text(json.dumps(bk_meta))
                before_w = snapshot(esp_wl)
                r_w = self.run_client(kind, cfg, "rollback", esp=esp_wl)
                self.assertNotEqual(r_w.returncode, 0, "%s accepted out-of-whitelist path in ota-backup.json" % kind)
                self.assertEqual(before_w, snapshot(esp_wl))

                # (e) Write failure + restore failure -> reports BOTH errors honestly
                esp2 = self.fresh_esp("esp-double-fail-" + kind)
                r2 = self.run_client(
                    kind, cfg, "update", esp=esp2,
                    env={"UNIXNU_OTA_TEST_FAIL_AFTER": "2", "UNIXNU_OTA_TEST_FAIL_RESTORE": "1"},
                )
                out2 = r2.stdout.decode("utf-8", "replace")
                self.assertNotEqual(r2.returncode, 0)
                self.assertTrue(("回滚也失败" in out2) or ("恢复备份也失败" in out2), "%s did not report restore failure:\n%s" % (kind, out2))
        finally:
            srv.stop()

    # =========================================================================
    # OTA-02: Cross-process flock mutex (update, rollback, background-check)
    # =========================================================================
    def test_05_ota02_cross_process_mutex(self):
        srv = StaticServer(self.rel_v2_priv)
        try:
            cfg = self.write_cfg("cfg-lock", {"base_url": srv.url})
            lock_path = os.path.join(self.tmp, "shared-ota.lock")
            fd = os.open(lock_path, os.O_CREAT | os.O_RDWR, 0o600)
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            try:
                for kind in ("python", "swift"):
                    esp = self.fresh_esp("esp-lock-" + kind)
                    before = snapshot(esp)
                    r = self.run_client(kind, cfg, "update", esp=esp, env={"UNIXNU_OTA_LOCK_FILE": lock_path})
                    out = r.stdout.decode("utf-8", "replace")
                    self.assertNotEqual(r.returncode, 0, "%s ignored active lock on update" % kind)
                    self.assertIn("正在运行", out, "%s lock error missing expected message:\n%s" % (kind, out))
                    self.assertEqual(before, snapshot(esp))

                    r_rb = self.run_client(kind, cfg, "rollback", esp=esp, env={"UNIXNU_OTA_LOCK_FILE": lock_path})
                    self.assertNotEqual(r_rb.returncode, 0, "%s ignored active lock on rollback" % kind)
                    self.assertIn("正在运行", r_rb.stdout.decode("utf-8", "replace"))

                # Swift --background-check also respects the shared mutex
                r_bg = self.run_client("swift", cfg, "background-check", esp=esp, env={"UNIXNU_OTA_LOCK_FILE": lock_path})
                self.assertNotEqual(r_bg.returncode, 0, "Swift --background-check ignored active lock")
                self.assertIn("正在运行", r_bg.stdout.decode("utf-8", "replace"))
            finally:
                fcntl.flock(fd, fcntl.LOCK_UN)
                os.close(fd)
        finally:
            srv.stop()

    # =========================================================================
    # OTA-03: Auth token scope, redirects, bare host port-443 restriction, userinfo
    # =========================================================================
    def test_06_ota03_auth_token_scope_and_redirects(self):
        secret = "s3cr3t-ota-token-999"
        auth_srv = StaticServer(self.rel_v2_priv, token=secret)
        third_srv = StaticServer(self.rel_v2_priv, token=None)
        redir_srv = StaticServer(
            self.rel_v2_priv, token=secret,
            redirect_map={"/manifest.json": third_srv.url + "/manifest.json"},
        )
        esp_auth = self.fresh_esp("esp-auth-dummy")
        try:
            for kind in ("python", "swift"):
                # (1) Authorized host with explicit host:port receives Bearer token
                auth_srv.seen_auth.clear()
                cfg1 = self.write_cfg("cfg-a1-" + kind, {
                    "base_url": auth_srv.url,
                    "auth_hosts": ["127.0.0.1:%d" % auth_srv.port],
                    "auth_token": secret,
                })
                esp1 = self.fresh_esp("esp-a1-" + kind)
                r1 = self.run_client(kind, cfg1, "update", esp=esp1)
                self.assertEqual(r1.returncode, 0, "%s auth_hosts failed:\n%s" % (kind, r1.stdout.decode()))
                self.assertIn("Bearer " + secret, auth_srv.seen_auth)

                # (2) Bare hostname in auth_hosts (without port) MUST NOT send token to non-443 port!
                third_srv.seen_auth.clear()
                cfg_bare = self.write_cfg("cfg-bare-" + kind, {
                    "base_url": third_srv.url,
                    "auth_hosts": ["127.0.0.1"],
                    "auth_token": secret,
                })
                r_bare = self.run_client(kind, cfg_bare, "check", esp=esp_auth)
                self.assertIn(r_bare.returncode, (0, 10), "%s bare-host check failed:\n%s" % (kind, r_bare.stdout.decode()))
                self.assertFalse(any(a is not None for a in third_srv.seen_auth),
                                 "%s sent Bearer token to non-443 port for bare auth_hosts entry!" % kind)

                # (3) Unlisted third-party host NEVER receives Bearer token
                third_srv.seen_auth.clear()
                cfg2 = self.write_cfg("cfg-a2-" + kind, {
                    "base_url": third_srv.url,
                    "auth_hosts": ["127.0.0.1:%d" % auth_srv.port],
                    "auth_token": secret,
                })
                r2 = self.run_client(kind, cfg2, "check", esp=esp_auth)
                self.assertIn(r2.returncode, (0, 10), "%s third-party check failed:\n%s" % (kind, r2.stdout.decode()))
                self.assertFalse(any(a is not None for a in third_srv.seen_auth),
                                 "%s leaked Authorization to unlisted host!" % kind)

                # (4) Redirect from authorized host to third-party host strips Authorization
                redir_srv.seen_auth.clear()
                third_srv.seen_auth.clear()
                cfg3 = self.write_cfg("cfg-a3-" + kind, {
                    "base_url": redir_srv.url,
                    "auth_hosts": ["127.0.0.1:%d" % redir_srv.port],
                    "auth_token": secret,
                })
                r3 = self.run_client(kind, cfg3, "check", esp=esp_auth)
                self.assertIn(r3.returncode, (0, 10), "%s redirect check failed:\n%s" % (kind, r3.stdout.decode()))
                self.assertIn("Bearer " + secret, redir_srv.seen_auth)
                self.assertFalse(any(a is not None for a in third_srv.seen_auth),
                                 "%s leaked Authorization across redirect!" % kind)

                # (5) Cross-host redirect to different host requiring auth fails cleanly (401)
                redir_to_auth = StaticServer(
                    self.rel_v2_priv, token=secret,
                    redirect_map={"/manifest.json": auth_srv.url + "/manifest.json"},
                )
                try:
                    auth_srv.seen_auth.clear()
                    cfg4 = self.write_cfg("cfg-a4-" + kind, {
                        "base_url": redir_to_auth.url,
                        "auth_hosts": ["127.0.0.1:%d" % redir_to_auth.port],
                        "auth_token": secret,
                    })
                    r4 = self.run_client(kind, cfg4, "check", esp=esp_auth)
                    self.assertNotEqual(r4.returncode, 0, "%s unexpectedly succeeded on cross-host 401" % kind)
                    self.assertFalse(any(a is not None for a in auth_srv.seen_auth),
                                     "%s leaked Authorization to unauthorized redirect target!" % kind)
                finally:
                    redir_to_auth.stop()

                # (6) Env token overrides config token and is never printed
                auth_srv.seen_auth.clear()
                cfg5 = self.write_cfg("cfg-a5-" + kind, {
                    "base_url": auth_srv.url,
                    "auth_hosts": ["127.0.0.1:%d" % auth_srv.port],
                    "auth_token": "wrong-token",
                })
                r5 = self.run_client(kind, cfg5, "check", esp=esp_auth, env={"UNIXNU_OTA_TOKEN": secret})
                self.assertIn(r5.returncode, (0, 10), "%s env token failed:\n%s" % (kind, r5.stdout.decode()))
                self.assertNotIn(secret, r5.stdout.decode("utf-8", "replace"))

                # (7) URL with userinfo is rejected
                cfg_ui = self.write_cfg("cfg-ui-" + kind, {
                    "base_url": "http://user:pass@127.0.0.1:%d" % third_srv.port,
                    "auth_hosts": ["127.0.0.1:%d" % third_srv.port],
                    "auth_token": secret,
                })
                third_srv.seen_auth.clear()
                r_ui = self.run_client(kind, cfg_ui, "check", esp=esp_auth)
                self.assertNotIn(r_ui.returncode, (0, 10), "%s accepted URL with userinfo (rc=%d)" % (kind, r_ui.returncode))
                self.assertFalse(any(a is not None for a in third_srv.seen_auth), "%s leaked auth on userinfo URL" % kind)

                # (8) auth_hosts: null MUST NOT fall back to base_url (N10/M3-05)
                auth_srv.seen_auth.clear()
                cfg_null = self.write_cfg("cfg-ah-null-" + kind, {
                    "base_url": auth_srv.url,
                    "auth_hosts": None,
                    "auth_token": secret,
                })
                r_null = self.run_client(kind, cfg_null, "check", esp=esp_auth)
                self.assertNotIn(r_null.returncode, (0, 10), "%s allowed auth_hosts:null fallback to base_url (rc=%d)" % (kind, r_null.returncode))
                self.assertFalse(any(a is not None for a in auth_srv.seen_auth), "%s leaked Bearer when auth_hosts is null!" % kind)
        finally:
            auth_srv.stop()
            third_srv.stop()
            redir_srv.stop()

    # =========================================================================
    # OTA-04: ShengUfs Internal+Virtual acceptance vs External/DiskImage/Non-FAT/Multi rejection
    # =========================================================================
    def test_07_ota04_esp_target_verification(self):
        srv = StaticServer(self.rel_v2_priv)
        try:
            cfg = self.write_cfg("cfg-esp-check", {"base_url": srv.url})
            esp_ok = self.fresh_esp("esp-mock-ok")
            esp_ext = self.fresh_esp("esp-mock-ext")
            esp_dmg = self.fresh_esp("esp-mock-dmg")
            esp_no_vroot = self.fresh_esp("esp-mock-novroot")
            os.remove(os.path.join(esp_no_vroot, "EFI/UniXNU/Payloads/kernel.macho.vroot"))

            def write_mock(name, data):
                p = os.path.join(self.tmp, "mock-%s.json" % name)
                with open(p, "w", encoding="utf-8") as f:
                    json.dump(data, f)
                return p

            # Native ShengUfs NativeUfsEsp: Internal=True + Virtual + Virtual Interface + macos_esp + msdos
            mock_sheng_ok = write_mock("sheng-ok", {
                "disks": [{
                    "DeviceIdentifier": "disk0",
                    "Internal": True,
                    "VirtualOrPhysical": "Virtual",
                    "BusProtocol": "Virtual Interface",
                    "IOServiceClass": "NativeUfsEsp",
                    "MediaName": "macos_esp",
                    "Ejectable": False,
                    "RemovableMedia": False,
                    "Partitions": [{
                        "DeviceIdentifier": "disk0s1",
                        "Content": "EFI",
                        "FilesystemType": "msdos",
                        "MountPoint": esp_ok,
                        "Internal": True,
                        "VirtualOrPhysical": "Virtual",
                        "BusProtocol": "Virtual Interface",
                        "MediaName": "macos_esp",
                        "Ejectable": False,
                        "RemovableMedia": False,
                    }],
                }]
            })
            # Reject: Disk Image (even if Internal=True)
            mock_dmg = write_mock("dmg", {
                "disks": [{
                    "DeviceIdentifier": "disk3",
                    "Internal": True,
                    "VirtualOrPhysical": "Virtual",
                    "BusProtocol": "Disk Image",
                    "MediaName": "Apple Disk Image Media",
                    "Ejectable": False,
                    "RemovableMedia": False,
                    "Partitions": [{
                        "DeviceIdentifier": "disk3s1",
                        "Content": "EFI",
                        "FilesystemType": "msdos",
                        "MountPoint": esp_dmg,
                        "Internal": True,
                        "VirtualOrPhysical": "Virtual",
                        "BusProtocol": "Disk Image",
                        "MediaName": "Apple Disk Image Media",
                        "Ejectable": False,
                        "RemovableMedia": False,
                    }],
                }]
            })
            # Reject: Contradictory parent (parent Internal=False, partition Internal=True)
            mock_parent_ext = write_mock("parent-ext", {
                "disks": [{
                    "DeviceIdentifier": "disk4",
                    "Internal": False,
                    "VirtualOrPhysical": "Physical",
                    "BusProtocol": "USB",
                    "Ejectable": True,
                    "RemovableMedia": True,
                    "Partitions": [{
                        "DeviceIdentifier": "disk4s1",
                        "Content": "EFI",
                        "FilesystemType": "msdos",
                        "MountPoint": esp_ext,
                        "Internal": True,
                        "VirtualOrPhysical": "Physical",
                        "Ejectable": False,
                        "RemovableMedia": False,
                    }],
                }]
            })
            # Reject: Content=EFI but non-FAT filesystem (apfs)
            mock_apfs = write_mock("apfs-efi", {
                "disks": [{
                    "DeviceIdentifier": "disk0",
                    "Internal": True,
                    "VirtualOrPhysical": "Physical",
                    "Ejectable": False,
                    "RemovableMedia": False,
                    "Partitions": [{
                        "DeviceIdentifier": "disk0s1",
                        "Content": "EFI",
                        "FilesystemType": "apfs",
                        "MountPoint": esp_ext,
                        "Internal": True,
                        "VirtualOrPhysical": "Physical",
                        "Ejectable": False,
                        "RemovableMedia": False,
                    }],
                }]
            })
            # Reject: Multiple internal candidates
            mock_multi = write_mock("multi", {
                "disks": [
                    {
                        "DeviceIdentifier": "disk0", "Internal": True, "VirtualOrPhysical": "Virtual",
                        "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp", "MediaName": "macos_esp",
                        "Ejectable": False, "RemovableMedia": False,
                        "Partitions": [{
                            "DeviceIdentifier": "disk0s1", "Content": "EFI", "FilesystemType": "msdos",
                            "MountPoint": esp_ok, "Internal": True, "VirtualOrPhysical": "Virtual",
                            "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp", "MediaName": "macos_esp",
                            "Ejectable": False, "RemovableMedia": False,
                        }],
                    },
                    {
                        "DeviceIdentifier": "disk1", "Internal": True, "VirtualOrPhysical": "Virtual",
                        "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp", "MediaName": "macos_esp",
                        "Ejectable": False, "RemovableMedia": False,
                        "Partitions": [{
                            "DeviceIdentifier": "disk1s1", "Content": "EFI", "FilesystemType": "msdos",
                            "MountPoint": esp_ext, "Internal": True, "VirtualOrPhysical": "Virtual",
                            "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp", "MediaName": "macos_esp",
                            "Ejectable": False, "RemovableMedia": False,
                        }],
                    },
                ]
            })
            # Reject: Missing vroot
            mock_novroot = write_mock("novroot", {
                "disks": [{
                    "DeviceIdentifier": "disk0", "Internal": True, "VirtualOrPhysical": "Virtual",
                    "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp", "MediaName": "macos_esp",
                    "Ejectable": False, "RemovableMedia": False,
                    "Partitions": [{
                        "DeviceIdentifier": "disk0s1", "Content": "EFI", "FilesystemType": "msdos",
                        "MountPoint": esp_no_vroot, "Internal": True, "VirtualOrPhysical": "Virtual",
                        "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp", "MediaName": "macos_esp",
                        "Ejectable": False, "RemovableMedia": False,
                    }],
                }]
            })

            for kind in ("python", "swift"):
                # Negative cases must reject with zero writes
                mock_forged_internal = write_mock("forged-internal", {
                "disks": [{
                    "DeviceIdentifier": "disk1",
                    "Internal": True,
                    "VirtualOrPhysical": "Physical",
                    "BusProtocol": "PCI-Express",
                    "MediaName": "macos_esp",
                    "Ejectable": False,
                    "RemovableMedia": False,
                    "Partitions": [{
                        "DeviceIdentifier": "disk1s1",
                        "Content": "EFI",
                        "FilesystemType": "msdos",
                        "VolumeName": "macos_esp",
                        "MountPoint": esp_ok,
                        "Internal": True,
                        "VirtualOrPhysical": "Physical",
                        "BusProtocol": "PCI-Express",
                        "Ejectable": False,
                        "RemovableMedia": False,
                    }],
                }]
            })
                for label, mp, target_esp in [
                    ("disk-image", mock_dmg, esp_dmg),
                    ("parent-external", mock_parent_ext, esp_ext),
                    ("non-fat-apfs", mock_apfs, esp_ext),
                    ("forged-internal-fat", mock_forged_internal, esp_ok),
                    ("multi", mock_multi, esp_ext),
                    ("novroot", mock_novroot, esp_no_vroot),
                ]:
                    roots = (esp_ok, esp_dmg, esp_no_vroot, esp_ext)
                    before = [snapshot(path) for path in roots]
                    r = self.run_client(kind, cfg, "update", env={"UNIXNU_OTA_DISKUTIL_MOCK": mp})
                    self.assertNotEqual(r.returncode, 0, "%s unexpectedly accepted mock %s" % (kind, label))
                    self.assertEqual(before, [snapshot(path) for path in roots], "%s modified ESP on mock %s" % (kind, label))

                # Positive case: native ShengUfs Internal+Virtual macos_esp is ACCEPTED!
                esp_fresh = self.fresh_esp("esp-sheng-ok-" + kind)
                mock_one = write_mock("sheng-ok-" + kind, {
                    "disks": [{
                        "DeviceIdentifier": "disk0", "Internal": True, "VirtualOrPhysical": "Virtual",
                        "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp", "MediaName": "macos_esp",
                        "Ejectable": False, "RemovableMedia": False,
                        "Partitions": [{
                            "DeviceIdentifier": "disk0s1", "Content": "EFI", "FilesystemType": "msdos",
                            "MountPoint": esp_fresh, "Internal": True, "VirtualOrPhysical": "Virtual",
                            "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp", "MediaName": "macos_esp",
                            "Ejectable": False, "RemovableMedia": False,
                        }],
                    }]
                })
                r_ok = self.run_client(kind, cfg, "update", env={"UNIXNU_OTA_DISKUTIL_MOCK": mock_one})
                self.assertEqual(r_ok.returncode, 0, "%s rejected valid ShengUfs Internal+Virtual ESP:\n%s" % (kind, r_ok.stdout.decode()))
                self.assertEqual(json.loads(Path(os.path.join(esp_fresh, "EFI/UniXNU/ota-state.json")).read_bytes()).get("version"), "27.3.2")

                # Positive case: Windows + macOS shared ESP exposed by NativeUfsEsp (VolumeName=SYSTEM,
                # MediaName="EFI system partition", no "macos_esp" label) is ACCEPTED and EFI/Microsoft is untouched!
                esp_win = self.fresh_esp("esp-win-shared-" + kind)
                ms_boot = os.path.join(esp_win, "EFI/Microsoft/Boot")
                os.makedirs(ms_boot, exist_ok=True)
                ms_efi = os.path.join(ms_boot, "bootmgfw.efi")
                ms_bcd = os.path.join(ms_boot, "BCD")
                Path(ms_efi).write_bytes(b"WIN_BOOTMGFW_BINARY_MARKER" * 64)
                Path(ms_bcd).write_bytes(b"WIN_BCD_STORE_MARKER" * 32)
                ms_efi_sha = sha(ms_efi)
                ms_bcd_sha = sha(ms_bcd)
                mock_win_shared = write_mock("win-shared-" + kind, {
                    "disks": [{
                        "DeviceIdentifier": "disk0", "Internal": True, "VirtualOrPhysical": "Virtual",
                        "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp",
                        "MediaName": "EFI system partition",
                        "Ejectable": False, "RemovableMedia": False,
                        "Partitions": [{
                            "DeviceIdentifier": "disk0s1", "Content": "EFI", "FilesystemType": "msdos",
                            "VolumeName": "SYSTEM", "MediaName": "EFI system partition",
                            "MountPoint": esp_win, "Internal": True, "VirtualOrPhysical": "Virtual",
                            "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp",
                            "Ejectable": False, "RemovableMedia": False,
                        }],
                    }]
                })
                r_win = self.run_client(kind, cfg, "update", env={"UNIXNU_OTA_DISKUTIL_MOCK": mock_win_shared})
                self.assertEqual(r_win.returncode, 0, "%s rejected valid Windows shared NativeUfsEsp: %s" % (kind, r_win.stdout.decode()))
                self.assertEqual(json.loads(Path(os.path.join(esp_win, "EFI/UniXNU/ota-state.json")).read_bytes()).get("version"), "27.3.2")
                self.assertEqual(sha(ms_efi), ms_efi_sha, "%s modified EFI/Microsoft/Boot/bootmgfw.efi!" % kind)
                self.assertEqual(sha(ms_bcd), ms_bcd_sha, "%s modified EFI/Microsoft/Boot/BCD!" % kind)
                r_win_rb = self.run_client(kind, cfg, "rollback", env={"UNIXNU_OTA_DISKUTIL_MOCK": mock_win_shared})
                self.assertEqual(r_win_rb.returncode, 0, "%s rollback failed on Windows shared NativeUfsEsp: %s" % (kind, r_win_rb.stdout.decode()))
                self.assertEqual(sha(ms_efi), ms_efi_sha, "%s rollback modified EFI/Microsoft/Boot/bootmgfw.efi!" % kind)
                self.assertEqual(sha(ms_bcd), ms_bcd_sha, "%s rollback modified EFI/Microsoft/Boot/BCD!" % kind)

                # Negative case: forged non-NativeUfsEsp internal Windows ESP (Content=EFI, VolumeName=SYSTEM) MUST be rejected.
                before_win = snapshot(esp_win)
                mock_forged_win = write_mock("forged-win-" + kind, {
                    "disks": [{
                        "DeviceIdentifier": "disk1", "Internal": True, "VirtualOrPhysical": "Physical",
                        "BusProtocol": "PCI-Express", "MediaName": "EFI system partition",
                        "Ejectable": False, "RemovableMedia": False,
                        "Partitions": [{
                            "DeviceIdentifier": "disk1s1", "Content": "EFI", "FilesystemType": "msdos",
                            "VolumeName": "SYSTEM", "MediaName": "EFI system partition",
                            "MountPoint": esp_win, "Internal": True, "VirtualOrPhysical": "Physical",
                            "BusProtocol": "PCI-Express",
                            "Ejectable": False, "RemovableMedia": False,
                        }],
                    }]
                })
                r_fw = self.run_client(kind, cfg, "update", env={"UNIXNU_OTA_DISKUTIL_MOCK": mock_forged_win})
                self.assertNotEqual(r_fw.returncode, 0, "%s unexpectedly accepted forged non-NativeUfsEsp Windows ESP" % kind)
                self.assertEqual(before_win, snapshot(esp_win), "%s modified ESP on forged Windows ESP mock" % kind)

                # Individual Windows shared ESP identity branches + full non-UniXNU tree immutability
                for bname, part_overrides in (
                    ("vol-system", {"VolumeName": "SYSTEM", "MediaName": "Generic Media", "Content": "Windows_FAT_32"}),
                    ("content-efi", {"VolumeName": "", "MediaName": "Generic Media", "Content": "EFI"}),
                    ("media-esp", {"VolumeName": "", "MediaName": "esp", "Content": "Windows_FAT_32"}),
                ):
                    esp_b = self.fresh_esp("esp-win-" + bname + "-" + kind)
                    os.makedirs(os.path.join(esp_b, "EFI/Microsoft/Boot"), exist_ok=True)
                    os.makedirs(os.path.join(esp_b, "EFI/Microsoft/Recovery"), exist_ok=True)
                    os.makedirs(os.path.join(esp_b, "EFI/Boot"), exist_ok=True)
                    Path(os.path.join(esp_b, "EFI/Microsoft/Boot/bootmgfw.efi")).write_bytes(b"WIN_EFI_" + bname.encode())
                    Path(os.path.join(esp_b, "EFI/Microsoft/Recovery/BCD")).write_bytes(b"WIN_REC_" + bname.encode())
                    Path(os.path.join(esp_b, "EFI/Boot/bootaa64.efi")).write_bytes(b"BOOTAA64_" + bname.encode())
                    non_unixnu_before = {k: v for k, v in snapshot(esp_b).items() if not k.startswith("EFI/UniXNU/")}
                    part = {
                        "DeviceIdentifier": "disk0s1", "FilesystemType": "msdos",
                        "MountPoint": esp_b, "Internal": True, "VirtualOrPhysical": "Virtual",
                        "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp",
                        "Ejectable": False, "RemovableMedia": False,
                    }
                    part.update(part_overrides)
                    mock_b = write_mock("win-" + bname + "-" + kind, {
                        "disks": [{
                            "DeviceIdentifier": "disk0", "Internal": True, "VirtualOrPhysical": "Virtual",
                            "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp",
                            "MediaName": part_overrides["MediaName"],
                            "Ejectable": False, "RemovableMedia": False,
                            "Partitions": [part],
                        }]
                    })
                    r_b = self.run_client(kind, cfg, "update", env={"UNIXNU_OTA_DISKUTIL_MOCK": mock_b})
                    self.assertEqual(r_b.returncode, 0, "%s rejected Windows ESP branch %s: %s" % (kind, bname, r_b.stdout.decode()))
                    non_unixnu_after = {k: v for k, v in snapshot(esp_b).items() if not k.startswith("EFI/UniXNU/")}
                    self.assertEqual(non_unixnu_before, non_unixnu_after, "%s altered non-UniXNU tree on branch %s!" % (kind, bname))

                # Negative case: symlink-redirected EFI/UniXNU/Payloads -> ../Microsoft/Boot MUST fail closed with zero writes.
                esp_sym = self.fresh_esp("esp-win-symlink-" + kind)
                ms_dir = os.path.join(esp_sym, "EFI/Microsoft/Boot")
                os.makedirs(ms_dir, exist_ok=True)
                shutil.move(os.path.join(esp_sym, "EFI/UniXNU/Payloads"), os.path.join(ms_dir, "real_payloads"))
                os.symlink("../Microsoft/Boot/real_payloads", os.path.join(esp_sym, "EFI/UniXNU/Payloads"))
                ms_snap_before = snapshot(ms_dir)
                mock_sym = write_mock("win-symlink-" + kind, {
                    "disks": [{
                        "DeviceIdentifier": "disk0", "Internal": True, "VirtualOrPhysical": "Virtual",
                        "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp",
                        "MediaName": "EFI system partition",
                        "Ejectable": False, "RemovableMedia": False,
                        "Partitions": [{
                            "DeviceIdentifier": "disk0s1", "Content": "EFI", "FilesystemType": "msdos",
                            "VolumeName": "SYSTEM", "MediaName": "EFI system partition",
                            "MountPoint": esp_sym, "Internal": True, "VirtualOrPhysical": "Virtual",
                            "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp",
                            "Ejectable": False, "RemovableMedia": False,
                        }],
                    }]
                })
                r_sym = self.run_client(kind, cfg, "update", env={"UNIXNU_OTA_DISKUTIL_MOCK": mock_sym})
                self.assertNotEqual(r_sym.returncode, 0, "%s unexpectedly accepted symlinked EFI/UniXNU/Payloads!" % kind)
                self.assertEqual(ms_snap_before, snapshot(ms_dir), "%s wrote through symlink into EFI/Microsoft!" % kind)
                r_sym_rb = self.run_client(kind, cfg, "rollback", env={"UNIXNU_OTA_DISKUTIL_MOCK": mock_sym})
                self.assertNotEqual(r_sym_rb.returncode, 0, "%s rollback unexpectedly accepted symlinked EFI/UniXNU/Payloads!" % kind)
                self.assertEqual(ms_snap_before, snapshot(ms_dir), "%s rollback wrote through symlink into EFI/Microsoft!" % kind)

                # Negative case: symlinked BACKUP_META temp file (ota-backup.json.ota-tmp) MUST fail closed.
                esp_btmp = self.fresh_esp("esp-win-btmp-" + kind)
                os.makedirs(os.path.join(esp_btmp, "EFI/UniXNU/Payloads.prev"), exist_ok=True)
                os.makedirs(os.path.join(esp_btmp, "EFI/Microsoft/Boot"), exist_ok=True)
                ms_target = os.path.join(esp_btmp, "EFI/Microsoft/Boot/BCD")
                Path(ms_target).write_bytes(b"WIN_BCD_ORIGINAL")
                os.symlink("../../Microsoft/Boot/BCD", os.path.join(esp_btmp, "EFI/UniXNU/Payloads.prev/ota-backup.json.ota-tmp"))
                mock_btmp = write_mock("win-btmp-" + kind, {
                    "disks": [{
                        "DeviceIdentifier": "disk0", "Internal": True, "VirtualOrPhysical": "Virtual",
                        "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp",
                        "MediaName": "EFI system partition",
                        "Ejectable": False, "RemovableMedia": False,
                        "Partitions": [{
                            "DeviceIdentifier": "disk0s1", "Content": "EFI", "FilesystemType": "msdos",
                            "VolumeName": "SYSTEM", "MediaName": "EFI system partition",
                            "MountPoint": esp_btmp, "Internal": True, "VirtualOrPhysical": "Virtual",
                            "BusProtocol": "Virtual Interface", "IOServiceClass": "NativeUfsEsp",
                            "Ejectable": False, "RemovableMedia": False,
                        }],
                    }]
                })
                r_btmp = self.run_client(kind, cfg, "update", env={"UNIXNU_OTA_DISKUTIL_MOCK": mock_btmp})
                self.assertNotEqual(r_btmp.returncode, 0, "%s accepted symlinked ota-backup.json.ota-tmp!" % kind)
                self.assertEqual(Path(ms_target).read_bytes(), b"WIN_BCD_ORIGINAL", "%s clobbered EFI/Microsoft/Boot/BCD via ota-tmp symlink!" % kind)
        finally:
            srv.stop()

    # =========================================================================
    # OTA-06: Unified acceptance matrix + missing/corrupt GPU addon blocking
    # =========================================================================
    def test_08_ota06_unified_acceptance_matrix(self):
        srv_priv = StaticServer(self.rel_v2_priv)
        srv_pub = StaticServer(self.rel_v2_pub)
        wr_vroot = self.mutate_signed_release("wr-vroot-mismatch", self.rel_v2_priv, vroot_bytes=make_vroot(b"DIFFERENT_VROOT" * 64))
        srv_vroot = StaticServer(wr_vroot)
        wr_missing = self.mutate_signed_release("wr-missing-member", self.rel_v2_priv, drop_member="EFI/UniXNU/Payloads/kernel.macho.adt")
        srv_missing = StaticServer(wr_missing)
        try:
            cfg_priv = self.write_cfg("cfg-m-priv", {"base_url": srv_priv.url})
            cfg_pub = self.write_cfg("cfg-m-pub", {"base_url": srv_pub.url})
            cfg_vroot = self.write_cfg("cfg-m-vroot", {"base_url": srv_vroot.url})
            cfg_missing = self.write_cfg("cfg-m-missing", {"base_url": srv_missing.url})

            for kind in ("python", "swift"):
                # (1) Happy path private-full + rollback
                esp = self.fresh_esp("esp-m-happy-" + kind)
                orig = snapshot(esp)
                r = self.run_client(kind, cfg_priv, "update", esp=esp)
                self.assertEqual(r.returncode, 0, "%s happy path failed:\n%s" % (kind, r.stdout.decode()))
                for p in PROTECTED:
                    self.assertEqual(sha(os.path.join(esp, p)), orig[p])
                self.assertEqual(self.run_client(kind, cfg_priv, "rollback", esp=esp).returncode, 0)
                for rel in WHITELIST + PROTECTED:
                    self.assertEqual(sha(os.path.join(esp, rel)), orig[rel])

                # (2) public-oss preserves valid existing NGPUADD2 gpuaddon
                esp_pub = self.fresh_esp("esp-m-pub-" + kind)
                orig_gpu = sha(os.path.join(esp_pub, "EFI/UniXNU/Payloads/kernel.macho.gpuaddon"))
                r_pub = self.run_client(kind, cfg_pub, "update", esp=esp_pub)
                self.assertEqual(r_pub.returncode, 0, "%s public-oss failed:\n%s" % (kind, r_pub.stdout.decode()))
                self.assertEqual(sha(os.path.join(esp_pub, "EFI/UniXNU/Payloads/kernel.macho.gpuaddon")), orig_gpu)

                # (3) public-oss BLOCKS when existing gpuaddon is MISSING (zero writes, existing backup untouched)
                esp_nogpu = self.fresh_esp("esp-m-nogpu-" + kind)
                os.remove(os.path.join(esp_nogpu, "EFI/UniXNU/Payloads/kernel.macho.gpuaddon"))
                before_ng = snapshot(esp_nogpu)
                r_ng = self.run_client(kind, cfg_pub, "update", esp=esp_nogpu)
                self.assertEqual(r_ng.returncode, 2, r_ng.stdout)
                self.assertIn("GPU addon", r_ng.stdout.decode())
                self.assertEqual(before_ng, snapshot(esp_nogpu))

                # (4) public-oss BLOCKS when existing gpuaddon is CORRUPT (bad NGPUADD2 magic or wrong length)
                for bad_label, bad_bytes in [
                    ("bad-magic", b"BADMAGIC" + (0).to_bytes(8, "little") + (32).to_bytes(8, "little") + b"12345678"),
                    ("bad-len", b"NGPUADD2" + (0).to_bytes(8, "little") + (9999).to_bytes(8, "little") + b"12345678"),
                ]:
                    esp_bg = self.fresh_esp("esp-m-%s-%s" % (bad_label, kind))
                    with open(os.path.join(esp_bg, "EFI/UniXNU/Payloads/kernel.macho.gpuaddon"), "wb") as f:
                        f.write(bad_bytes)
                    before_bg = snapshot(esp_bg)
                    r_bg = self.run_client(kind, cfg_pub, "update", esp=esp_bg)
                    self.assertNotEqual(r_bg.returncode, 0, "%s allowed public-oss with %s gpuaddon!" % (kind, bad_label))
                    self.assertEqual(before_bg, snapshot(esp_bg))

                # (5) vroot mismatch rejected with zero writes (existing backup untouched)
                esp_vr = self.fresh_esp("esp-m-vroot-" + kind, with_existing_backup=True)
                before_vr = snapshot(esp_vr)
                r_vr = self.run_client(kind, cfg_vroot, "update", esp=esp_vr)
                self.assertNotEqual(r_vr.returncode, 0)
                self.assertEqual(before_vr, snapshot(esp_vr))

                # (6) missing required tarball member rejected with zero writes
                esp_ms = self.fresh_esp("esp-m-miss-" + kind, with_existing_backup=True)
                before_ms = snapshot(esp_ms)
                r_ms = self.run_client(kind, cfg_missing, "update", esp=esp_ms)
                self.assertEqual(r_ms.returncode, 2, r_ms.stdout)
                self.assertIn("缺少 manifest", r_ms.stdout.decode())
                self.assertEqual(before_ms, snapshot(esp_ms))

                # (7) insufficient disk space rejected with zero writes
                esp_sp = self.fresh_esp("esp-m-space-" + kind, with_existing_backup=True)
                before_sp = snapshot(esp_sp)
                r_sp = self.run_client(kind, cfg_priv, "update", esp=esp_sp, env={"UNIXNU_OTA_TEST_FREE_BYTES": "1024"})
                self.assertNotEqual(r_sp.returncode, 0)
                self.assertEqual(before_sp, snapshot(esp_sp))

                # (8) tamper tarball rejected with zero writes
                wr_tamp = os.path.join(self.tmp, "wr-tamp-" + kind)
                shutil.rmtree(wr_tamp, ignore_errors=True)
                shutil.copytree(self.rel_v2_priv, wr_tamp)
                tp = os.path.join(wr_tamp, "ota-27.3.2.tar.gz")
                with open(tp, "ab") as f:
                    f.write(b"X")
                srv_tamp = StaticServer(wr_tamp)
                try:
                    cfg_tamp = self.write_cfg("cfg-tamp-" + kind, {"base_url": srv_tamp.url})
                    esp_tp = self.fresh_esp("esp-m-tamp-" + kind, with_existing_backup=True)
                    before_tp = snapshot(esp_tp)
                    r_tp = self.run_client(kind, cfg_tamp, "update", esp=esp_tp)
                    self.assertNotEqual(r_tp.returncode, 0)
                    self.assertEqual(before_tp, snapshot(esp_tp))
                finally:
                    srv_tamp.stop()

                # (9) downgrade refused without --force (after updating to 27.3.2)
                srv_v1 = StaticServer(self.rel_v1_priv)
                try:
                    cfg_v1 = self.write_cfg("cfg-v1-" + kind, {"base_url": srv_v1.url})
                    esp_dg = self.fresh_esp("esp-m-dg-" + kind)
                    self.assertEqual(self.run_client(kind, cfg_priv, "update", esp=esp_dg).returncode, 0)
                    before_dg = snapshot(esp_dg)
                    r_dg = self.run_client(kind, cfg_v1, "update", esp=esp_dg)
                    self.assertNotEqual(r_dg.returncode, 0)
                    self.assertEqual(before_dg, snapshot(esp_dg))
                finally:
                    srv_v1.stop()
        finally:
            srv_priv.stop()
            srv_pub.stop()
            srv_vroot.stop()
            srv_missing.stop()

    # =========================================================================
    # Production binary isolation + --diagnose output safety (ZERO real diskutil!)
    # =========================================================================
    def test_09_production_binary_isolation_and_diag_safety(self):
        # (1) Production Swift binary AND distribution ZIP must contain ZERO test-hook strings and ZERO private keys
        app = Path(SWIFT_PROD_BIN).parents[2]
        archive = Path(self.tmp, "distribution.zip")
        subprocess.run(["ditto", "-c", "-k", "--norsrc", "--keepParent", str(app), str(archive)], check=True, timeout=30)
        forbidden = (b".pem", b".key", b"PRIVATE KEY", b"OTA_TEST", b"SYNTHETIC", b"TEST_HOOK",
                     b"UC3_TEST", b"__test", b"UNIXNU_OTA_DISKUTIL_MOCK", b"UNIXNU_OTA_IOREG_MOCK",
                     b"UNIXNU_OTA_LOCK_FILE", b"--test-hooks", b"--esp-dir", b"OTA_ESP_ROOT", b"OTA_SHARED_DIR")

        def verify(name, data):
            for marker in forbidden:
                self.assertNotIn(marker, name.encode(), name)
                self.assertFalse(marker in data, (name, marker))
            self.assertNotEqual(Path(name).name, "ota_ed25519")

        for src in map(Path, SWIFT_SOURCES):
            verify(src.name, src.read_bytes())
        with zipfile.ZipFile(archive) as dist:
            files = {str(p.relative_to(app.parent)): p for p in app.rglob("*") if p.is_file()}
            self.assertEqual(set(files), {i.filename for i in dist.infolist() if not i.is_dir()})
            for name, path in files.items():
                data = dist.read(name)
                self.assertEqual(data, path.read_bytes(), name)
                verify(name, data)

        # (2) Production Swift & Python MUST reject --esp-dir BEFORE ever touching diskutil
        srv = StaticServer(self.rel_v2_priv)
        try:
            cfg = self.write_cfg("cfg-prod-iso", {"base_url": srv.url})
            esp_prod = self.fresh_esp("esp-prod-reject")
            before = snapshot(esp_prod)
            for kind in ("python", "swift"):
                r = self.run_client(kind, cfg, "update", esp=esp_prod, production=True)
                self.assertEqual(r.returncode, 2, r.stdout)
                self.assertIn(b"--esp-dir", r.stdout)
                self.assertEqual(before, snapshot(esp_prod), "Production %s mutated ESP!" % kind)
        finally:
            srv.stop()

        # (3) Swift --diagnose --out <existing_directory> refuses to delete directory (using isolated directory fixtures, never touching real diskutil)
        diag_dir = os.path.join(self.tmp, "precious-dir")
        os.makedirs(diag_dir, exist_ok=True)
        sentinel = os.path.join(diag_dir, "keep.txt")
        with open(sentinel, "w", encoding="utf-8") as f:
            f.write("do not delete")
        esp_diag = self.fresh_esp("esp-diag-safe")
        cfg_d = self.write_cfg("cfg-diag-safe", {})
        r_d = self.run_client("swift", cfg_d, "diagnose", esp=esp_diag, extra=["--out", diag_dir])
        self.assertNotEqual(r_d.returncode, 0, "Swift --diagnose allowed overwriting an existing directory!")
        self.assertTrue(os.path.isfile(sentinel), "Swift --diagnose deleted contents of existing directory!")

    # =========================================================================
    # Round 2 Regression & Gap Coverage (OTA-01..06)
    # =========================================================================
    def test_10_round2_regressions_and_cross_client(self):
        srv_v2 = StaticServer(self.rel_v2_priv)
        srv_v3 = StaticServer(self.rel_v3_priv)
        try:
            cfg_v2 = self.write_cfg("cfg-r2-v2", {"base_url": srv_v2.url})
            cfg_v3 = self.write_cfg("cfg-r2-v3", {"base_url": srv_v3.url})

            # (A) OTA-01 B02: id="install" WITHOUT confirm menu changing log-reserve MUST be rejected
            bad_inst = make_toml(confirm=None, confirm_titles=None, confirm_args=None,
                                 install_args="data-persist=2 log-reserve=512 owner-vg-vfs=1")
            wr_bi = self.mutate_signed_release("wr-r2-badinst", self.rel_v2_priv, toml_bytes=bad_inst.encode("utf-8"))
            srv_bi = StaticServer(wr_bi)
            try:
                cfg_bi = self.write_cfg("cfg-r2-bi", {"base_url": srv_bi.url})
                for kind in ("python", "swift"):
                    esp = self.fresh_esp("esp-r2-bi-" + kind)
                    r = self.run_client(kind, cfg_bi, "update", esp=esp)
                    self.assertNotEqual(r.returncode, 0, "%s skipped id=install without confirm menu!" % kind)
            finally:
                srv_bi.stop()

            # (B) OTA-01: old-config last-occurrence-wins (data-persist=0 data-persist=2 + octal 01000 / binary 0b1000000000 = 512)
            for label, cur_args, new_args, should_ok in [
                ("old_last_wins_persist2_octal", "data-persist=0 data-persist=2 log-reserve=01000", "data-persist=2 log-reserve=512", True),
                ("old_last_wins_persist2_bin", "data-persist=0 data-persist=2 log-reserve=0b1000000000", "data-persist=2 log-reserve=512", True),
                ("old_last_wins_persist2_mismatch", "data-persist=0 data-persist=2 log-reserve=01000", "data-persist=2 log-reserve=1024", False),
                ("comma_not_separator", "data-persist=2 log-reserve=1024", "data-persist=2 log-reserve=1024 quiet,data-reset=2", True),
            ]:
                wr = self.mutate_signed_release("wr-r2-" + label, self.rel_v2_priv, toml_bytes=make_toml(xnu_args=new_args).encode("utf-8"))
                s = StaticServer(wr)
                try:
                    c = self.write_cfg("cfg-r2-" + label, {"base_url": s.url})
                    for kind in ("python", "swift"):
                        esp = self.fresh_esp("esp-r2-%s-%s" % (label, kind))
                        with open(os.path.join(esp, "EFI/UniXNU/unixnu.toml"), "w", encoding="utf-8") as f:
                            f.write(make_toml(xnu_args=cur_args))
                        r = self.run_client(kind, c, "update", esp=esp, extra=["--dry-run"])
                        if should_ok:
                            self.assertEqual(r.returncode, 0, "%s rejected valid %s:\n%s" % (kind, label, r.stdout.decode()))
                        else:
                            self.assertNotEqual(r.returncode, 0, "%s accepted invalid %s" % (kind, label))
                finally:
                    s.stop()

            # (C) OTA-02 M05: --dry-run MUST NOT mutate ESP even on interrupted state (backing_up or mismatched writing)
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r2-dry-" + kind, with_existing_backup=True)
                with open(os.path.join(esp, "EFI/UniXNU/ota-state.json"), "w", encoding="utf-8") as f:
                    json.dump({"phase": "writing", "target_version": "27.3.9", "manifest_sha256": "a" * 64}, f)
                before = snapshot(esp)
                r = self.run_client(kind, cfg_v2, "update", esp=esp, extra=["--dry-run"])
                self.assertEqual(before, snapshot(esp), "%s --dry-run mutated ESP on interrupted state!" % kind)

            # (D) OTA-02 B03: Missing required file on ESP must NOT overwrite intact Payloads.prev
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r2-keepprev-" + kind, with_existing_backup=True)
                os.remove(os.path.join(esp, "EFI/UniXNU/Payloads/kernel.macho.trustcache"))
                prev_before = snapshot(os.path.join(esp, "EFI/UniXNU/Payloads.prev"))
                r = self.run_client(kind, cfg_v2, "update", esp=esp)
                self.assertNotEqual(r.returncode, 0, "%s overwrote backup when trustcache missing!" % kind)
                self.assertEqual(prev_before, snapshot(os.path.join(esp, "EFI/UniXNU/Payloads.prev")))

            # (E) OTA-02 B04/R2-05: Cross-client rollback preserves real version (Python -> Swift and Swift -> Python)
            for creator, restorer in (("python", "swift"), ("swift", "python")):
                esp = self.fresh_esp("esp-r2-xclient-%s-%s" % (creator, restorer))
                # First install v2 so installed version is 27.3.2
                self.assertEqual(self.run_client(creator, cfg_v2, "update", esp=esp).returncode, 0)
                # Upgrade to v3 with creator (backs up 27.3.2)
                self.assertEqual(self.run_client(creator, cfg_v3, "update", esp=esp).returncode, 0)
                # Rollback with restorer -> MUST restore version 27.3.2 (NOT unknown/factory!)
                r_rb = self.run_client(restorer, cfg_v3, "rollback", esp=esp)
                self.assertEqual(r_rb.returncode, 0, "%s rollback after %s failed:\n%s" % (restorer, creator, r_rb.stdout.decode()))
                with open(os.path.join(esp, "EFI/UniXNU/ota-version.json"), encoding="utf-8") as f:
                    ver_after = json.load(f).get("version")
                self.assertEqual(ver_after, "27.3.2", "Cross-client rollback (%s->%s) corrupted version: %r" % (creator, restorer, ver_after))

            # (F) OTA-02 R2-04/M04: Corrupt state variants ({}, bogus phase, missing manifest_sha256)
            for kind in ("python", "swift"):
                for slabel, sobj in [("empty_dict", {}), ("bogus_phase", {"phase": "bogus"})]:
                    esp = self.fresh_esp("esp-r2-st-%s-%s" % (slabel, kind), with_existing_backup=True)
                    with open(os.path.join(esp, "EFI/UniXNU/ota-state.json"), "w", encoding="utf-8") as f:
                        json.dump(sobj, f)
                    r = self.run_client(kind, cfg_v2, "update", esp=esp)
                    self.assertNotEqual(r.returncode, 0, "%s accepted corrupt state %s" % (kind, slabel))

            # (G) OTA-02 M03/R2-17: Forged null GPU addon in backup metadata rejected
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r2-nullgpu-" + kind, with_existing_backup=True)
                mp = os.path.join(esp, "EFI/UniXNU/Payloads.prev/ota-backup.json")
                with open(mp, encoding="utf-8") as f:
                    meta = json.load(f)
                meta["files"]["EFI/UniXNU/Payloads/kernel.macho.gpuaddon"] = None
                with open(mp, "w", encoding="utf-8") as f:
                    json.dump(meta, f)
                before = snapshot(esp)
                r = self.run_client(kind, cfg_v2, "rollback", esp=esp)
                self.assertNotEqual(r.returncode, 0, "%s accepted forged null gpuaddon!" % kind)
                self.assertEqual(before, snapshot(esp))

            # (H) OTA-02 B03: after_commit interruption with corrupted new prev restores intact .old
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r2-aftercommit-" + kind, with_existing_backup=True)
                v0_kern_sha = sha(os.path.join(self.stage_v0, "EFI/UniXNU/Payloads/kernel.macho"))
                r_int = self.run_client(kind, cfg_v2, "update", esp=esp, env={"UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "after_commit"})
                self.assertEqual(r_int.returncode, 98, r_int.stdout)
                # Corrupt new Payloads.prev while Payloads.prev.old is still intact!
                with open(os.path.join(esp, "EFI/UniXNU/Payloads.prev/kernel.macho"), "wb") as f:
                    f.write(b"CORRUPTED_NEW_PREV")
                r_rb = self.run_client(kind, cfg_v2, "rollback", esp=esp)
                self.assertEqual(r_rb.returncode, 0, "%s failed to recover .old on corrupted .prev:\n%s" % (kind, r_rb.stdout.decode()))
                self.assertEqual(sha(os.path.join(esp, "EFI/UniXNU/Payloads/kernel.macho")), v0_kern_sha)

            # (I) OTA-03 M07: bare string auth_hosts MUST refuse Bearer token
            secret = "r2-secret-token"
            auth_srv = StaticServer(self.rel_v2_priv, token=secret)
            try:
                esp_a = self.fresh_esp("esp-r2-authstr")
                for kind in ("python", "swift"):
                    cfg_str = self.write_cfg("cfg-r2-authstr-" + kind, {
                        "base_url": auth_srv.url,
                        "auth_hosts": "127.0.0.1:%d" % auth_srv.port,
                        "auth_token": secret,
                    })
                    r = self.run_client(kind, cfg_str, "check", esp=esp_a)
                    self.assertEqual(r.returncode, 2, r.stdout)
            finally:
                auth_srv.stop()

            # (J) OTA-04 M08: missing ParentWholeDisk and arbitrary internal EFI without macos_esp rejected
            esp_id = self.fresh_esp("esp-r2-id")
            for mlabel, mdata in [
                ("missing_parent", {"disks": [{
                    "dev": "disk9s1", "DeviceIdentifier": "disk9s1", "ParentWholeDisk": "disk9_missing",
                    "Internal": True, "MediaName": "macos_esp", "FilesystemType": "msdos", "MountPoint": esp_id,
                }]}),
                ("unrelated_efi", {"disks": [{
                    "DeviceIdentifier": "disk0", "Internal": True, "MediaName": "APPLE SSD",
                    "Ejectable": False, "RemovableMedia": False,
                    "Partitions": [{
                        "DeviceIdentifier": "disk0s1", "Content": "EFI", "VolumeName": "EFI",
                        "FilesystemType": "msdos", "MountPoint": esp_id, "Internal": True,
                    }],
                }]}),
            ]:
                mp = os.path.join(self.tmp, "mock-r2-%s.json" % mlabel)
                with open(mp, "w", encoding="utf-8") as f:
                    json.dump(mdata, f)
                for kind in ("python", "swift"):
                    r = self.run_client(kind, cfg_v2, "update", env={"UNIXNU_OTA_DISKUTIL_MOCK": mp})
                    self.assertNotEqual(r.returncode, 0, "%s accepted %s!" % (kind, mlabel))

            # (K) OTA-06 B06: ADT without GpuAddon slot + valid gpuaddon MUST be rejected by publisher & both clients
            st_noslot = self._make_stage(self.tmp, "stage-r2-noslot", tag=b"NS")
            with open(os.path.join(st_noslot, "EFI/UniXNU/Payloads/kernel.macho.adt"), "wb") as f:
                f.write(build_minimal_adt(include_gpu_addon=False))
            r_pub_ns = run([PY, PUB, "pack", "--stage", st_noslot, "--version", "27.3.9",
                            "--out", os.path.join(self.tmp, "pub-r2-noslot"),
                            "--privkey", self.priv, "--mode", "private-full"])
            self.assertNotEqual(r_pub_ns.returncode, 0, "publisher accepted gpuaddon with ADT missing GpuAddon slot!")

            # (L) OTA-06 R2-08: Swift & Python reject archive whose kernel.macho.vroot != manifest.required_vroot_sha256
            wr_vr = self.mutate_signed_release("wr-r2-vrmismatch", self.rel_v2_priv, vroot_bytes=make_vroot(b"DIFFERENT_VROOT" * 64))
            # Tamper required_vroot_sha256 back to local ESP's vroot so local matches required_vroot_sha256,
            # while archive's vroot has a DIFFERENT hash!
            mp_vr = os.path.join(wr_vr, "manifest.json")
            with open(mp_vr, encoding="utf-8") as f:
                m_vr = json.load(f)
            m_vr["required_vroot_sha256"] = sha(os.path.join(self.stage_v1, "EFI/UniXNU/Payloads/kernel.macho.vroot"))
            with open(mp_vr, "w", encoding="utf-8") as f:
                json.dump(m_vr, f, indent=2, sort_keys=True)
            self.resign(wr_vr)
            srv_vr = StaticServer(wr_vr)
            try:
                cfg_vr = self.write_cfg("cfg-r2-vr", {"base_url": srv_vr.url})
                for kind in ("python", "swift"):
                    esp = self.fresh_esp("esp-r2-vr-" + kind)
                    r = self.run_client(kind, cfg_vr, "update", esp=esp)
                    self.assertNotEqual(r.returncode, 0, "%s accepted archive vroot != required_vroot_sha256!" % kind)
            finally:
                srv_vr.stop()
        finally:
            srv_v2.stop()
            srv_v3.stop()


    # =========================================================================
    # Round 3 Regressions & Blocking Fixes Verification
    # =========================================================================
    def test_11_round3_regressions(self):
        srv_v2 = StaticServer(self.rel_v2_priv)
        srv_v3 = StaticServer(self.rel_v3_priv)
        try:
            cfg_v2 = self.write_cfg("cfg-r3-v2", {"base_url": srv_v2.url})
            cfg_v3 = self.write_cfg("cfg-r3-v3", {"base_url": srv_v3.url})

            # (1) N02/B3-02: ADT with trailing garbage bytes rejected by publisher, Python, and Swift
            st_trail = self._make_stage(self.tmp, "st-r3-adt-trail", tag=b"T")
            with open(os.path.join(st_trail, "EFI/UniXNU/Payloads/kernel.macho.adt"), "ab") as f:
                f.write(b"\x00OTA-TEST")
            r_pub_tr = run([PY, PUB, "pack", "--stage", st_trail, "--version", "27.3.9",
                            "--out", os.path.join(self.tmp, "pub-r3-trail"),
                            "--privkey", self.priv, "--mode", "private-full"])
            self.assertNotEqual(r_pub_tr.returncode, 0, "publisher accepted ADT with trailing bytes!")

            # (2) N03/B3-03: Zero-byte kernel.macho rejected by publisher
            st_zero = self._make_stage(self.tmp, "st-r3-zero-kern", tag=b"Z")
            with open(os.path.join(st_zero, "EFI/UniXNU/Payloads/kernel.macho"), "wb") as f:
                pass
            r_pub_z = run([PY, PUB, "pack", "--stage", st_zero, "--version", "27.3.9",
                           "--out", os.path.join(self.tmp, "pub-r3-zero"),
                           "--privkey", self.priv, "--mode", "private-full"])
            self.assertNotEqual(r_pub_z.returncode, 0, "publisher accepted zero-byte kernel.macho!")

            # (3) N04/B3-05: Corrupt ota-version.json MUST refuse update (cannot bypass downgrade protection)
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r3-corrupt-ver-" + kind)
                with open(os.path.join(esp, "EFI/UniXNU/ota-version.json"), "w", encoding="utf-8") as f:
                    f.write("{corrupt json")
                before = snapshot(esp)
                r = self.run_client(kind, cfg_v2, "update", esp=esp)
                self.assertNotEqual(r.returncode, 0, "%s allowed update with corrupt ota-version.json!" % kind)
                self.assertEqual(before, snapshot(esp))

            # (4) N04/B3-05: Schema v2 conflicting version fields rejected during rollback precheck
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r3-ver-conflict-" + kind)
                r = self.run_client(kind, cfg_v2, "update", esp=esp)
                self.assertEqual(r.returncode, 0, r.stdout.decode())
                bm_p = os.path.join(esp, "EFI/UniXNU/Payloads.prev/ota-backup.json")
                with open(bm_p, "r", encoding="utf-8") as f:
                    bm = json.load(f)
                bm["previous_version"] = "27.3.2"
                bm["from_version"] = "27.3.0"
                with open(bm_p, "w", encoding="utf-8") as f:
                    json.dump(bm, f)
                r_rb = self.run_client(kind, cfg_v2, "rollback", esp=esp)
                self.assertNotEqual(r_rb.returncode, 0, "%s accepted conflicting schema v2 backup version fields!" % kind)

            # (5) B3-04: backing_up recovery with corrupt .prev + intact .staging promotes .staging safely
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r3-bkup-stg-" + kind)
                # First create a valid backup by installing v2
                r = self.run_client(kind, cfg_v2, "update", esp=esp)
                self.assertEqual(r.returncode, 0, r.stdout.decode())
                # Move valid Payloads.prev -> Payloads.prev.staging, put corrupt Payloads.prev, set phase=backing_up
                prev_d = os.path.join(esp, "EFI/UniXNU/Payloads.prev")
                stg_d = os.path.join(esp, "EFI/UniXNU/Payloads.prev.staging")
                os.rename(prev_d, stg_d)
                os.makedirs(prev_d, exist_ok=True)
                with open(os.path.join(prev_d, "ota-backup.json"), "w", encoding="utf-8") as f:
                    f.write("{corrupt")
                with open(os.path.join(esp, "EFI/UniXNU/ota-state.json"), "w", encoding="utf-8") as f:
                    json.dump({"phase": "backing_up", "target_version": "27.3.3",
                               "manifest_sha256": "a" * 64}, f)
                # Upgrading to v3 should recover staging -> prev safely and succeed!
                r3 = self.run_client(kind, cfg_v3, "update", esp=esp)
                self.assertEqual(r3.returncode, 0, "%s failed backing_up staging recovery:\n%s" % (kind, r3.stdout.decode()))

            # (6) M3-03: Swift --rollback --dry-run MUST be rejected without touching ESP
            esp_rbdr = self.fresh_esp("esp-r3-rb-dryrun")
            r = self.run_client("swift", cfg_v2, "update", esp=esp_rbdr)
            self.assertEqual(r.returncode, 0, r.stdout.decode())
            before_rbdr = snapshot(esp_rbdr)
            r_rbdr = self.run_client("swift", cfg_v2, "rollback", esp=esp_rbdr, extra=["--dry-run"])
            self.assertNotEqual(r_rbdr.returncode, 0, "Swift --rollback --dry-run was not rejected!")
            self.assertEqual(before_rbdr, snapshot(esp_rbdr), "Swift --rollback --dry-run mutated ESP!")

            # (7) M3-06 Regression 1: Diagnose with token="redacted" completes without infinite loop & redacts secrets
            for kind in ("python", "swift"):
                esp_d = self.fresh_esp("esp-r3-diag-redacted-" + kind)
                # Put a non-UTF8 file containing b"redacted" inside ESP to exercise binary redaction loop
                with open(os.path.join(esp_d, "EFI/UniXNU/bin-redacted.log"), "wb") as f:
                    f.write(b"\xff\xfe\x00redacted\x00binary-tail\xff")
                cfg_red = self.write_cfg("cfg-r3-red-" + kind, {"auth_token": "redacted"})
                out_zip = os.path.join(self.tmp, "diag-r3-red-%s.zip" % kind)
                r_d = self.run_client(kind, cfg_red, "diagnose", esp=esp_d, extra=["--out", out_zip])
                # Note: since replacement "***redacted***" itself contains substring "redacted", post-scan rejects or
                # succeeds without hanging! Verify it finishes promptly (no infinite loop!).
                self.assertIn(r_d.returncode, (0, 2), "%s diagnose unexpected rc=%d:\n%s" % (kind, r_d.returncode, r_d.stdout.decode()))

            # (8) Production Python script rejects --test-hooks
            r_th = run([PY, PY_CLI, "--test-hooks", "status"])
            self.assertNotEqual(r_th.returncode, 0, "Production unixnu-ota.py still accepted --test-hooks!")
        finally:
            srv_v2.stop()
            srv_v3.stop()

    # =========================================================================
    # Round 4 regressions
    # =========================================================================
    def _r4_mock(self, name, esp_path, mounted=False):
        part = {
            "DeviceIdentifier": "disk0s1", "Content": "EFI", "FilesystemType": "msdos",
            "Internal": True, "VirtualOrPhysical": "Virtual", "BusProtocol": "Virtual Interface",
            "MediaName": "macos_esp", "Ejectable": False, "RemovableMedia": False,
        }
        if mounted:
            part["MountPoint"] = esp_path
        else:
            part["UnmountedPath"] = esp_path
        mock = {"disks": [{
            "DeviceIdentifier": "disk0", "Internal": True, "VirtualOrPhysical": "Virtual",
            "BusProtocol": "Virtual Interface", "MediaName": "macos_esp",
            "Ejectable": False, "RemovableMedia": False, "Partitions": [part],
        }]}
        p = os.path.join(self.tmp, "mock-r4-%s.json" % name)
        with open(p, "w", encoding="utf-8") as f:
            json.dump(mock, f)
        return p

    def _r4_ioreg(self, name, cls_key, cls_name="NativeUfsEsp"):
        xml = (
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">\n'
            '<plist version="1.0"><array><dict>'
            '<key>%s</key><string>%s</string>'
            '<key>Protocol Characteristics</key><dict>'
            '<key>Physical Interconnect Location</key><string>Internal</string>'
            '</dict>'
            '<key>IORegistryEntryChildren</key><array><dict>'
            '<key>BSD Name</key><string>disk0s1</string>'
            '</dict></array>'
            '</dict></array></plist>\n' % (cls_key, cls_name)
        )
        p = os.path.join(self.tmp, "ioreg-r4-%s.plist" % name)
        with open(p, "w", encoding="utf-8") as f:
            f.write(xml)
        return p
    def test_12_round4_regressions(self):
        srv_v1 = StaticServer(self.rel_v1_priv)
        srv_v2 = StaticServer(self.rel_v2_priv)
        srv_v3 = StaticServer(self.rel_v3_priv)
        try:
            cfg_v1 = self.write_cfg("cfg-r4-v1", {"base_url": srv_v1.url})
            cfg_v2 = self.write_cfg("cfg-r4-v2", {"base_url": srv_v2.url})
            cfg_v3 = self.write_cfg("cfg-r4-v3", {"base_url": srv_v3.url})
            v1_kern = sha(os.path.join(self.stage_v1, "EFI/UniXNU/Payloads/kernel.macho"))
            v2_kern = sha(os.path.join(self.stage_v2, "EFI/UniXNU/Payloads/kernel.macho"))

            # (1) writable rollback mount vs read-only dry-run mount-arg assertions
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r4-mount-" + kind)
                r = self.run_client(kind, cfg_v2, "update", esp=esp)
                self.assertEqual(r.returncode, 0, "%s setup update failed:\n%s" % (kind, r.stdout.decode()))
                mock = self._r4_mock("mount-" + kind, esp, mounted=False)
                ioreg = self._r4_ioreg("mount-" + kind, "IOObjectClass")
                mlog = os.path.join(self.tmp, "mount-r4-%s.log" % kind)
                env = {"UNIXNU_OTA_DISKUTIL_MOCK": mock, "UNIXNU_OTA_IOREG_MOCK": ioreg, "UNIXNU_OTA_MOUNT_LOG": mlog}
                if os.path.exists(mlog):
                    os.remove(mlog)
                before = snapshot(esp)
                r_dr = self.run_client(kind, cfg_v3, "update", esp=None, extra=["--dry-run"], env=env)
                self.assertEqual(r_dr.returncode, 0, "%s dry-run via mock failed:\n%s" % (kind, r_dr.stdout.decode()))
                self.assertEqual(before, snapshot(esp), "%s dry-run mutated ESP" % kind)
                with open(mlog, "r", encoding="utf-8") as f:
                    lines = f.read()
                self.assertIn("readOnly=true", lines, "%s dry-run did not request read-only mount:\n%s" % (kind, lines))
                self.assertIn("forRollback=false", lines, "%s dry-run wrongly flagged rollback:\n%s" % (kind, lines))
                os.remove(mlog)
                r_rb = self.run_client(kind, cfg_v2, "rollback", esp=None, env=env)
                self.assertEqual(r_rb.returncode, 0, "%s rollback via mock failed:\n%s" % (kind, r_rb.stdout.decode()))
                with open(mlog, "r", encoding="utf-8") as f:
                    lines = f.read()
                self.assertIn("readOnly=false", lines, "%s rollback mounted read-only:\n%s" % (kind, lines))
                self.assertIn("forRollback=true", lines, "%s rollback missing forRollback:\n%s" % (kind, lines))
                self.assertEqual(sha(os.path.join(esp, "EFI/UniXNU/Payloads/kernel.macho")), v1_kern,
                                 "%s rollback did not restore v1 kernel" % kind)

            # (2) IOObjectClass ioreg plist fixture accepted; foreign class rejected
            for kind in ("python", "swift"):
                for cls_key in ("IOObjectClass", "IOClass"):
                    esp = self.fresh_esp("esp-r4-ioreg-%s-%s" % (kind, cls_key))
                    mock = self._r4_mock("ioreg-%s-%s" % (kind, cls_key), esp, mounted=True)
                    ioreg = self._r4_ioreg("%s-%s" % (kind, cls_key), cls_key)
                    r = self.run_client(kind, cfg_v2, "check", esp=None,
                                        env={"UNIXNU_OTA_DISKUTIL_MOCK": mock, "UNIXNU_OTA_IOREG_MOCK": ioreg})
                    self.assertIn(r.returncode, (0, 10), "%s rejected %s fixture:\n%s" % (kind, cls_key, r.stdout.decode()))
                esp = self.fresh_esp("esp-r4-ioreg-foreign-" + kind)
                mock = self._r4_mock("ioreg-foreign-" + kind, esp, mounted=True)
                ioreg = self._r4_ioreg("foreign-" + kind, "IOObjectClass", cls_name="AppleAPFSMedia")
                before = snapshot(esp)
                r = self.run_client(kind, cfg_v2, "update", esp=None,
                                    env={"UNIXNU_OTA_DISKUTIL_MOCK": mock, "UNIXNU_OTA_IOREG_MOCK": ioreg})
                self.assertNotEqual(r.returncode, 0, "%s accepted non-NativeUfsEsp provenance:\n%s" % (kind, r.stdout.decode()))
                self.assertEqual(before, snapshot(esp))

            # (3) abnormal GPU dir precheck
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r4-gpudir-" + kind)
                gp = os.path.join(esp, "EFI/UniXNU/Payloads/kernel.macho.gpuaddon")
                os.remove(gp)
                os.makedirs(gp)
                before = snapshot(esp)
                r = self.run_client(kind, cfg_v2, "update", esp=esp)
                self.assertNotEqual(r.returncode, 0, "%s updated over GPU directory:\n%s" % (kind, r.stdout.decode()))
                self.assertTrue(os.path.isdir(gp), "%s replaced GPU directory" % kind)
                self.assertEqual(before, snapshot(esp), "%s mutated ESP despite GPU directory" % kind)

            # (4) EFI Mach-O / TrustCache / initrd / TOML negative checks (publisher)
            cases = []
            st = self._make_stage(self.tmp, "stage-r4-macho", tag=b"R4")
            with open(os.path.join(st, "EFI/UniXNU/Payloads/kernel.macho"), "wb") as f:
                f.write(b"NOT_A_MACHO" + b"\x00" * 64)
            cases.append(("macho", st))
            st = self._make_stage(self.tmp, "stage-r4-tc", tag=b"R4")
            with open(os.path.join(st, "EFI/UniXNU/Payloads/kernel.macho.trustcache"), "wb") as f:
                f.write(b"\x02\x00\x00\x00")
            cases.append(("trustcache", st))
            base_toml = make_toml()
            needle = 'path = "Payloads/kernel.macho"\nargs = "data-persist=2 log-reserve=1024 owner-vg-vfs=1"'
            self.assertIn(needle, base_toml)
            st = self._make_stage(self.tmp, "stage-r4-initrd", tag=b"R4",
                                  toml_text=base_toml.replace(needle, 'path = "Payloads/kernel.macho"\ninitrd = "Payloads/initrd.img"\nargs = "data-persist=2 log-reserve=1024 owner-vg-vfs=1"', 1))
            cases.append(("initrd", st))
            st = self._make_stage(self.tmp, "stage-r4-toml-us", tag=b"R4",
                                  toml_text=base_toml.replace("timeout = 3", "timeout = _3"))
            cases.append(("toml_underscore", st))
            st = self._make_stage(self.tmp, "stage-r4-toml-arr", tag=b"R4",
                                  toml_text=base_toml + "\n[entry]\nx = 1\n[[entry]]\nid = \"z\"\n")
            cases.append(("toml_header", st))
            for label, st in cases:
                out = os.path.join(self.tmp, "rel-r4-neg-" + label)
                shutil.rmtree(out, ignore_errors=True)
                r = run([PY, PUB, "pack", "--stage", st, "--version", "27.3.8", "--out", out,
                         "--privkey", self.priv, "--mode", "private-full"])
                self.assertNotEqual(r.returncode, 0, "publisher accepted invalid %s:\n%s" % (label, r.stdout.decode()))
                self.assertFalse(os.path.isfile(os.path.join(out, "manifest.json")), "publisher emitted manifest for %s" % label)

            # (5) tx_id binding
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r4-tx-" + kind)
                r = self.run_client(kind, cfg_v2, "update", esp=esp, env={"UNIXNU_OTA_TEST_FAIL_AFTER": "1"})
                self.assertNotEqual(r.returncode, 0, "%s interruption hook did not fire:\n%s" % (kind, r.stdout.decode()))
                sp = os.path.join(esp, "EFI/UniXNU/ota-state.json")
                self.assertTrue(os.path.isfile(sp), "%s missing state after interruption" % kind)
                with open(sp, "r", encoding="utf-8") as f:
                    stt = json.load(f)
                self.assertTrue(stt.get("tx_id"), "%s state lacks tx_id: %r" % (kind, stt))
                bp = os.path.join(esp, "EFI/UniXNU/Payloads.prev/ota-backup.json")
                with open(bp, "r", encoding="utf-8") as f:
                    meta = json.load(f)
                self.assertEqual(meta.get("tx_id"), stt.get("tx_id"), "%s backup tx_id not bound" % kind)
                meta["tx_id"] = "0" * 32
                with open(bp, "w", encoding="utf-8") as f:
                    json.dump(meta, f)
                before = snapshot(esp)
                r2 = self.run_client(kind, cfg_v2, "update", esp=esp)
                self.assertNotEqual(r2.returncode, 0, "%s resumed mismatched tx_id:\n%s" % (kind, r2.stdout.decode()))
                self.assertEqual(before, snapshot(esp), "%s mutated ESP on tx_id mismatch" % kind)

            # (6) missing ota-version.json with complete state
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r4-nover-" + kind)
                r = self.run_client(kind, cfg_v2, "update", esp=esp)
                self.assertEqual(r.returncode, 0, r.stdout.decode())
                vp = os.path.join(esp, "EFI/UniXNU/ota-version.json")
                self.assertTrue(os.path.isfile(vp), "%s did not record ota-version.json" % kind)
                os.remove(vp)
                before = snapshot(esp)
                r2 = self.run_client(kind, cfg_v1, "update", esp=esp)
                self.assertNotEqual(r2.returncode, 0, "%s allowed downgrade after deleting version file:\n%s" % (kind, r2.stdout.decode()))
                self.assertEqual(before, snapshot(esp))

            # (7) first-OTA staging recovery
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r4-firststg-" + kind)
                stg = os.path.join(esp, "EFI/UniXNU/Payloads.prev.staging")
                os.makedirs(stg)
                with open(os.path.join(stg, "kernel.macho"), "wb") as f:
                    f.write(b"partial")
                with open(os.path.join(self.rel_v2_priv, "manifest.json"), "rb") as f:
                    msha = hashlib.sha256(f.read()).hexdigest()
                with open(os.path.join(esp, "EFI/UniXNU/ota-state.json"), "w", encoding="utf-8") as f:
                    json.dump({"schema_version": 2, "phase": "backing_up", "target_version": "27.3.2",
                               "manifest_sha256": msha, "written": [], "tx_id": "a" * 32,
                               "source_version": "factory", "source_version_sha256": None, "history_sha256": "",
                               "source_files": dict({rel: sha(os.path.join(esp, rel)) for rel in WHITELIST},
                                                    **{"EFI/UniXNU/THIRD_PARTY_LICENSES.txt": None}),
                               "initrd_sha256": {}}, f)
                r = self.run_client(kind, cfg_v2, "update", esp=esp)
                self.assertEqual(r.returncode, 0, "%s first-OTA staging recovery failed:\n%s" % (kind, r.stdout.decode()))
                self.assertFalse(os.path.exists(stg), "%s left staging dir" % kind)
                self.assertEqual(sha(os.path.join(esp, "EFI/UniXNU/Payloads/kernel.macho")), v2_kern)

            # (8) downgrade-before-.old-delete
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r4-dgold-" + kind, with_existing_backup=True)
                r = self.run_client(kind, cfg_v2, "update", esp=esp)
                self.assertEqual(r.returncode, 0, r.stdout.decode())
                r = self.run_client(kind, cfg_v3, "update", esp=esp,
                                    env={"UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "after_commit"})
                self.assertNotEqual(r.returncode, 0, "%s after_commit hook did not fire" % kind)
                old = os.path.join(esp, "EFI/UniXNU/Payloads.prev.old")
                self.assertTrue(os.path.isdir(old), "%s after_commit did not leave .old" % kind)
                before = snapshot(esp)
                r2 = self.run_client(kind, cfg_v1, "update", esp=esp)
                self.assertNotEqual(r2.returncode, 0, "%s accepted downgrade during backing_up:\n%s" % (kind, r2.stdout.decode()))
                self.assertTrue(os.path.isdir(old), "%s deleted .old before rejecting downgrade" % kind)
                self.assertEqual(before, snapshot(esp), "%s mutated ESP on rejected downgrade" % kind)

            # (9) dual-token diagnostic redaction
            tok_cfg = "CFGTOKEN_r4_alpha_91"
            tok_env = "ENVTOKEN_r4_beta_37"
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r4-dual-" + kind)
                with open(os.path.join(esp, "EFI/UniXNU/leak-note.txt"), "w", encoding="utf-8") as f:
                    f.write("cfg=%s env=%s\n" % (tok_cfg, tok_env))
                cfg_d = self.write_cfg("cfg-r4-dual-" + kind, {"auth_token": tok_cfg})
                out_zip = os.path.join(self.tmp, "diag-r4-dual-%s.zip" % kind)
                r = self.run_client(kind, cfg_d, "diagnose", esp=esp, extra=["--out", out_zip],
                                    env={"UNIXNU_OTA_TOKEN": tok_env})
                self.assertEqual(r.returncode, 0, r.stdout)
                self.assertTrue(os.path.isfile(out_zip), "%s diagnose produced no zip" % kind)
                blob = r.stdout
                with zipfile.ZipFile(out_zip) as z:
                    self.assertIn("macos_esp/EFI/UniXNU/leak-note.txt", z.namelist())
                    self.assertIn("config/config.redacted.json", z.namelist())
                    for n in z.namelist():
                        blob += n.encode() + z.read(n)
                self.assertNotIn(tok_cfg.encode(), blob, "%s leaked config token" % kind)
                self.assertNotIn(tok_env.encode(), blob, "%s leaked env token" % kind)
        finally:
            srv_v1.stop()
            srv_v2.stop()
            srv_v3.stop()


    # =========================================================================
    # Round 5 regressions
    # =========================================================================
    def test_13_round5_regressions(self):
        srv_v1 = StaticServer(self.rel_v1_priv)
        srv_v2 = StaticServer(self.rel_v2_priv)
        srv_v3 = StaticServer(self.rel_v3_priv)
        try:
            cfg_v1 = self.write_cfg("cfg-r5-v1", {"base_url": srv_v1.url})
            cfg_v2 = self.write_cfg("cfg-r5-v2", {"base_url": srv_v2.url})
            cfg_v3 = self.write_cfg("cfg-r5-v3", {"base_url": srv_v3.url})
            v1_kern = sha(os.path.join(self.stage_v1, "EFI/UniXNU/Payloads/kernel.macho"))
            v2_kern = sha(os.path.join(self.stage_v2, "EFI/UniXNU/Payloads/kernel.macho"))
            v3_kern = sha(os.path.join(self.stage_v3, "EFI/UniXNU/Payloads/kernel.macho"))

            # (1) BLOCKING 1: factory -> v2 -> rollback -> v2 AND factory -> v2 -> rollback -> v3
            #     PLUS first-OTA after_commit interruption -> retry v2
            for kind in ("python", "swift"):
                # 1a. factory -> v2 -> rollback -> v2
                esp = self.fresh_esp("esp-r5-f2rb2-" + kind)
                self.assertEqual(self.run_client(kind, cfg_v2, "update", esp=esp).returncode, 0)
                r_rb = self.run_client(kind, cfg_v2, "rollback", esp=esp)
                self.assertEqual(r_rb.returncode, 0, "%s factory rollback failed:\n%s" % (kind, r_rb.stdout.decode()))
                self.assertEqual(sha(os.path.join(esp, "EFI/UniXNU/Payloads/kernel.macho")), v1_kern)
                self.assertFalse(os.path.exists(os.path.join(esp, "EFI/UniXNU/ota-version.json")))
                r_re = self.run_client(kind, cfg_v2, "update", esp=esp)
                self.assertEqual(r_re.returncode, 0, "%s re-update to v2 after factory rollback failed:\n%s" % (kind, r_re.stdout.decode()))
                self.assertEqual(sha(os.path.join(esp, "EFI/UniXNU/Payloads/kernel.macho")), v2_kern)

                # 1b. factory -> v2 -> rollback -> v3
                esp3 = self.fresh_esp("esp-r5-f2rb3-" + kind)
                self.assertEqual(self.run_client(kind, cfg_v2, "update", esp=esp3).returncode, 0)
                self.assertEqual(self.run_client(kind, cfg_v2, "rollback", esp=esp3).returncode, 0)
                r_u3 = self.run_client(kind, cfg_v3, "update", esp=esp3)
                self.assertEqual(r_u3.returncode, 0, "%s update to v3 after factory rollback failed:\n%s" % (kind, r_u3.stdout.decode()))
                self.assertEqual(sha(os.path.join(esp3, "EFI/UniXNU/Payloads/kernel.macho")), v3_kern)

                # 1c. first-OTA after_commit interruption -> retry v2 succeeds
                esp_ac = self.fresh_esp("esp-r5-first-ac-" + kind)
                r_int = self.run_client(kind, cfg_v2, "update", esp=esp_ac, env={"UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "after_commit"})
                self.assertEqual(r_int.returncode, 98, r_int.stdout)
                r_ok = self.run_client(kind, cfg_v2, "update", esp=esp_ac)
                self.assertEqual(r_ok.returncode, 0, "%s first-OTA after_commit retry failed:\n%s" % (kind, r_ok.stdout.decode()))
                self.assertEqual(sha(os.path.join(esp_ac, "EFI/UniXNU/Payloads/kernel.macho")), v2_kern)

            # (2) BLOCKING 2: Kernel Mach-O negative checks (ncmds=0 rejected by publisher AND both clients)
            ncmds0_macho = (
                (0xFEEDFACF).to_bytes(4, "little")
                + (0x0100000C).to_bytes(4, "little")
                + (0).to_bytes(4, "little")
                + (2).to_bytes(4, "little")
                + (0).to_bytes(4, "little")
                + (0).to_bytes(4, "little")
                + (0).to_bytes(4, "little")
                + (0).to_bytes(4, "little")
                + b"ZERO_CMDS" * 64
            )
            st_z = self._make_stage(self.tmp, "stage-r5-ncmds0", tag=b"Z0")
            with open(os.path.join(st_z, "EFI/UniXNU/Payloads/kernel.macho"), "wb") as f:
                f.write(ncmds0_macho)
            out_z = os.path.join(self.tmp, "rel-r5-ncmds0")
            r_pz = run([PY, PUB, "pack", "--stage", st_z, "--version", "27.3.8", "--out", out_z,
                        "--privkey", self.priv, "--mode", "private-full"])
            self.assertNotEqual(r_pz.returncode, 0, "publisher accepted ncmds=0 Mach-O!")
            wr_z = self.mutate_signed_release("wr-r5-ncmds0", self.rel_v2_priv, kernel_bytes=ncmds0_macho)
            srv_z = StaticServer(wr_z)
            try:
                cfg_z = self.write_cfg("cfg-r5-ncmds0", {"base_url": srv_z.url})
                for kind in ("python", "swift"):
                    esp = self.fresh_esp("esp-r5-ncmds0-" + kind)
                    before = snapshot(esp)
                    r = self.run_client(kind, cfg_z, "update", esp=esp)
                    self.assertNotEqual(r.returncode, 0, "%s accepted resigned ncmds=0 Mach-O!" % kind)
                    self.assertEqual(before, snapshot(esp))
            finally:
                srv_z.stop()

            # (3) BLOCKING 3: Default kernel path normalization (/Payloads/kernel.macho & relative EFI/UniXNU/Payloads/kernel.macho rejected)
            base_toml = make_toml()
            for lbl, bad_path in [("abs_root_payloads", "/Payloads/kernel.macho"), ("rel_double_efi", "EFI/UniXNU/Payloads/kernel.macho")]:
                bt = base_toml.replace('path = "Payloads/kernel.macho"', 'path = "%s"' % bad_path, 1)
                wr_p = self.mutate_signed_release("wr-r5-path-" + lbl, self.rel_v2_priv, toml_bytes=bt.encode("utf-8"))
                srv_p = StaticServer(wr_p)
                try:
                    cfg_p = self.write_cfg("cfg-r5-path-" + lbl, {"base_url": srv_p.url})
                    for kind in ("python", "swift"):
                        esp = self.fresh_esp("esp-r5-path-%s-%s" % (lbl, kind))
                        r = self.run_client(kind, cfg_p, "update", esp=esp)
                        self.assertNotEqual(r.returncode, 0, "%s accepted bad path %s" % (kind, bad_path))
                finally:
                    srv_p.stop()

            # (4) BLOCKING 4: ADT darwinboot-loader-inputs (16B!=64B), memory-size (2MiB<256MiB), TOML bare \r & kext=[]
            def _prop(name, val):
                nb = (name.encode("ascii") + bytes([0])).ljust(32, bytes([0]))
                pad = (-len(val)) & 3
                return nb + len(val).to_bytes(4, "little") + val + bytes(pad)
            def _adt_with_chosen_prop(pname, pval):
                mm_props = [_prop("name", b"memory-map" + bytes([0])), _prop("GpuAddon", bytes(16)),
                            _prop("TrustCache", bytes(16)), _prop("RootPolicies", bytes(16))]
                mm = len(mm_props).to_bytes(4, "little") + (0).to_bytes(4, "little") + b"".join(mm_props)
                ch_props = [_prop("name", b"chosen" + bytes([0])), _prop(pname, pval)]
                ch = len(ch_props).to_bytes(4, "little") + (1).to_bytes(4, "little") + b"".join(ch_props) + mm
                return (1).to_bytes(4, "little") + (1).to_bytes(4, "little") + _prop("name", b"device-tree" + bytes([0])) + ch

            for lbl, bad_adt in [
                ("loader_inputs_16b", _adt_with_chosen_prop("darwinboot-loader-inputs", bytes(16))),
                ("mem_size_2mb", _adt_with_chosen_prop("darwinboot-memory-size", (2 << 20).to_bytes(8, "little"))),
            ]:
                wr_a = self.mutate_signed_release("wr-r5-adt-" + lbl, self.rel_v2_priv, adt_bytes=bad_adt)
                srv_a = StaticServer(wr_a)
                try:
                    cfg_a = self.write_cfg("cfg-r5-adt-" + lbl, {"base_url": srv_a.url})
                    for kind in ("python", "swift"):
                        esp = self.fresh_esp("esp-r5-adt-%s-%s" % (lbl, kind))
                        r = self.run_client(kind, cfg_a, "update", esp=esp)
                        self.assertNotEqual(r.returncode, 0, "%s accepted invalid ADT %s" % (kind, lbl))
                finally:
                    srv_a.stop()

            for lbl, bad_t in [
                ("bare_cr", "version = 1" + chr(13) + base_toml.split(chr(10), 1)[1]),
                ("kext_empty", base_toml.replace('type = "xnu"', 'type = "xnu"\nkext = []', 1)),
            ]:
                wr_t = self.mutate_signed_release("wr-r5-toml-" + lbl, self.rel_v2_priv, toml_bytes=bad_t.encode("utf-8"))
                srv_t = StaticServer(wr_t)
                try:
                    cfg_t = self.write_cfg("cfg-r5-toml-" + lbl, {"base_url": srv_t.url})
                    for kind in ("python", "swift"):
                        esp = self.fresh_esp("esp-r5-toml-%s-%s" % (lbl, kind))
                        r = self.run_client(kind, cfg_t, "update", esp=esp)
                        self.assertNotEqual(r.returncode, 0, "%s accepted invalid TOML %s" % (kind, lbl))
                finally:
                    srv_t.stop()

            # (5) IMPORTANT: Do not delete .old on same-version request after after_commit
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r5-keepold-" + kind, with_existing_backup=True)
                self.assertEqual(self.run_client(kind, cfg_v2, "update", esp=esp).returncode, 0)
                r_int = self.run_client(kind, cfg_v3, "update", esp=esp, env={"UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "after_commit"})
                self.assertEqual(r_int.returncode, 98, r_int.stdout)
                old_dir = os.path.join(esp, "EFI/UniXNU/Payloads.prev.old")
                self.assertTrue(os.path.isdir(old_dir))
                before = snapshot(esp)
                r_same = self.run_client(kind, cfg_v2, "update", esp=esp)
                self.assertEqual(r_same.returncode, 0, "%s same-version check failed:\n%s" % (kind, r_same.stdout.decode()))
                self.assertTrue(os.path.isdir(old_dir), "%s deleted .old on same-version no-op!" % kind)
                self.assertEqual(before, snapshot(esp))

            # (6) IMPORTANT: Complete tx_id + manifest_sha256 binding (same tx_id + mismatched manifest_sha256 rejected)
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r5-txms-" + kind)
                r_int = self.run_client(kind, cfg_v2, "update", esp=esp, env={"UNIXNU_OTA_TEST_FAIL_AFTER": "1"})
                self.assertEqual(r_int.returncode, 99, r_int.stdout)
                bp = os.path.join(esp, "EFI/UniXNU/Payloads.prev/ota-backup.json")
                with open(bp, "r", encoding="utf-8") as f:
                    meta = json.load(f)
                meta["manifest_sha256"] = "f" * 64
                with open(bp, "w", encoding="utf-8") as f:
                    json.dump(meta, f)
                before = snapshot(esp)
                r_x = self.run_client(kind, cfg_v3, "update", esp=esp)
                self.assertNotEqual(r_x.returncode, 0, "%s accepted same tx_id with mismatched manifest_sha256!" % kind)
                self.assertEqual(before, snapshot(esp))

            # (7) IMPORTANT: --force reinstall of identical v2 does NOT overwrite .prev (v1)
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r5-forcesame-" + kind)
                self.assertEqual(self.run_client(kind, cfg_v2, "update", esp=esp).returncode, 0)
                prev_kern_before = sha(os.path.join(esp, "EFI/UniXNU/Payloads.prev/kernel.macho"))
                self.assertEqual(prev_kern_before, v1_kern)
                r_f = self.run_client(kind, cfg_v2, "update", esp=esp, extra=["--force"])
                self.assertEqual(r_f.returncode, 0, "%s --force same version failed:\n%s" % (kind, r_f.stdout.decode()))
                self.assertEqual(sha(os.path.join(esp, "EFI/UniXNU/Payloads.prev/kernel.macho")), v1_kern,
                                 "%s --force same version rotated away v1 backup!" % kind)

            # (8) IMPORTANT: Diagnose refuses writing ZIP onto ESP even when ESP discovery fails
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r5-diag-fail-" + kind, with_existing_backup=True)
                os.remove(os.path.join(esp, "EFI/UniXNU/unixnu.toml"))
                bad_out = os.path.join(esp, "EFI/UniXNU/diag-illegal.zip")
                r_d = self.run_client(kind, cfg_v2, "diagnose", esp=None, extra=["--out", bad_out],
                                      env={"UNIXNU_OTA_DISKUTIL_MOCK": os.path.join(self.tmp, "nonexistent-mock.json")})
                self.assertNotEqual(r_d.returncode, 0, "%s diagnose allowed writing inside ESP when discovery failed!" % kind)
                self.assertFalse(os.path.exists(bad_out))

            # (9) IMPORTANT: Python offline rollback succeeds even with corrupted config.json
            esp_cor = self.fresh_esp("esp-r5-corrupt-cfg")
            self.assertEqual(self.run_client("python", cfg_v2, "update", esp=esp_cor).returncode, 0)
            bad_cfg = os.path.join(self.tmp, "corrupt-config.json")
            with open(bad_cfg, "w", encoding="utf-8") as f:
                f.write("{not valid json")
            r_rbc = self.run_client("python", bad_cfg, "rollback", esp=esp_cor)
            self.assertEqual(r_rbc.returncode, 0, "python rollback failed with corrupt config:\n%s" % r_rbc.stdout.decode())
            self.assertEqual(sha(os.path.join(esp_cor, "EFI/UniXNU/Payloads/kernel.macho")), v1_kern)
        finally:
            srv_v1.stop()
            srv_v2.stop()
            srv_v3.stop()

    # =========================================================================
    # Round-6 Comprehensive Offline Regressions + OTA-03 Real-Request Tests
    # =========================================================================
    def test_14_round6_regressions(self):
        import struct
        srv2 = StaticServer(self.rel_v2_priv)
        srv3 = StaticServer(self.rel_v3_priv)
        srv1 = StaticServer(self.rel_v1_priv)
        try:
            cfg_v2 = self.write_cfg("cfg-r6-v2", {"base_url": srv2.url})
            cfg_v3 = self.write_cfg("cfg-r6-v3", {"base_url": srv3.url})
            cfg_v1 = self.write_cfg("cfg-r6-v1", {"base_url": srv1.url})

            # (1) BLOCKING 1: after_commit interruption (v1->v2->v3) manual rollback restores v1 (NOT v2->v2),
            #     and continuing update with missing live TrustCache preserves .old (v1)!
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r6-b1-rb-" + kind)
                v1_kern = sha(os.path.join(esp, "EFI/UniXNU/Payloads/kernel.macho"))
                self.assertEqual(self.run_client(kind, cfg_v2, "update", esp=esp).returncode, 0)
                v2_kern = sha(os.path.join(esp, "EFI/UniXNU/Payloads/kernel.macho"))
                self.assertNotEqual(v1_kern, v2_kern)
                r_int = self.run_client(kind, cfg_v3, "update", esp=esp, env={"UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "after_commit"})
                self.assertEqual(r_int.returncode, 98, r_int.stdout)
                self.assertTrue(os.path.isdir(os.path.join(esp, "EFI/UniXNU/Payloads.prev.old")))
                self.assertEqual(json.loads(Path(esp, STATE).read_bytes())["phase"], "backing_up")
                self.assertEqual(sha(Path(esp, PREV, "kernel.macho")), v2_kern)
                self.assertEqual(sha(Path(esp, PREV + ".old", "kernel.macho")), v1_kern)
                self.assertFalse(Path(esp, PREV + ".staging").exists())
                # Manual rollback MUST restore v1 (NOT fake-succeed restoring v2->v2!)
                r_rb = self.run_client(kind, cfg_v3, "rollback", esp=esp)
                self.assertEqual(r_rb.returncode, 0, "%s B1 rollback failed:\n%s" % (kind, r_rb.stdout.decode()))
                self.assertEqual(sha(os.path.join(esp, "EFI/UniXNU/Payloads/kernel.macho")), v1_kern,
                                 "%s B1 rollback restored v2 instead of v1!" % kind)

                # Missing live TrustCache after after_commit: update MUST fail AND keep .old (v1) intact!
                esp2 = self.fresh_esp("esp-r6-b1-notc-" + kind)
                self.assertEqual(self.run_client(kind, cfg_v2, "update", esp=esp2).returncode, 0)
                self.assertEqual(self.run_client(kind, cfg_v3, "update", esp=esp2, env={"UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "after_commit"}).returncode, 98)
                os.remove(os.path.join(esp2, "EFI/UniXNU/Payloads/kernel.macho.trustcache"))
                old_snap = snapshot(os.path.join(esp2, "EFI/UniXNU/Payloads.prev.old"))
                r_fail = self.run_client(kind, cfg_v3, "update", esp=esp2)
                self.assertNotEqual(r_fail.returncode, 0, "%s allowed update with missing live trustcache" % kind)
                self.assertEqual(snapshot(os.path.join(esp2, "EFI/UniXNU/Payloads.prev.old")), old_snap,
                                 "%s deleted .old when live trustcache was missing!" % kind)

                self.assertEqual(old_snap["kernel.macho"], v1_kern)
                self.accepted(kind, cfg_v3, esp2, "rollback")
                self.assertEqual(sha(Path(esp2, WHITELIST[0])), v1_kern)
                self.assertEqual(sha(Path(esp2, PREV, META)), old_snap[META])

                # First-ever OTA interrupted at after_commit: manual rollback must NOT fake-succeed
                esp3 = self.fresh_esp("esp-r6-b1-first-" + kind)
                self.assertEqual(self.run_client(kind, cfg_v2, "update", esp=esp3, env={"UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "after_commit"}).returncode, 98)
                r_rb3 = self.run_client(kind, cfg_v2, "rollback", esp=esp3)
                self.assertEqual(r_rb3.returncode, 2, r_rb3.stdout)
                self.assertIn("不同上一版本", r_rb3.stdout.decode())
                self.assertTrue(Path(esp3, PREV, META).is_file())

            # (2) BLOCKING 2: backing_up + missing ota-version.json MUST NOT bypass downgrade protection!
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r6-b2-" + kind)
                self.assertEqual(self.run_client(kind, cfg_v2, "update", esp=esp).returncode, 0)
                self.assertEqual(self.run_client(kind, cfg_v3, "update", esp=esp, env={"UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "after_commit"}).returncode, 98)
                os.remove(os.path.join(esp, "EFI/UniXNU/ota-version.json"))
                before = snapshot(esp)
                r_dg = self.run_client(kind, cfg_v1, "update", esp=esp)
                self.assertNotEqual(r_dg.returncode, 0, "%s bypassed downgrade protection in backing_up without ota-version.json!" % kind)
                self.assertEqual(before, snapshot(esp))

            # (3) BLOCKING 3: Reject initrd="", trailing slash, dtb, non-ASCII paths across ALL 3 ends
            bad_tomls = [
                ("empty-initrd", b'version = 1\n[boot]\ndefault = "macos"\n[[entry]]\nid = "macos"\ntitle = "macOS"\ntype = "xnu"\npath = "Payloads/kernel.macho"\ninitrd = ""\nargs = "data-persist=2"\n'),
                ("trailing-slash", b'version = 1\n[boot]\ndefault = "macos"\n[[entry]]\nid = "macos"\ntitle = "macOS"\ntype = "xnu"\npath = "Payloads/kernel.macho/"\nargs = "data-persist=2"\n'),
                ("dtb-field", b'version = 1\n[boot]\ndefault = "macos"\n[[entry]]\nid = "macos"\ntitle = "macOS"\ntype = "xnu"\npath = "Payloads/kernel.macho"\ndtb = "firmware"\nargs = "data-persist=2"\n'),
                ("non-ascii-initrd", 'version = 1\n[boot]\ndefault = "macos"\n[[entry]]\nid = "macos"\ntitle = "macOS"\ntype = "xnu"\npath = "Payloads/kernel.macho"\ninitrd = "Payloads/数据.img"\nargs = "data-persist=2"\n'.encode("utf-8")),
            ]
            for label, tbytes in bad_tomls:
                st_bad = os.path.join(self.tmp, "stage-r6-b3-" + label)
                shutil.copytree(self.stage_v2, st_bad)
                with open(os.path.join(st_bad, "EFI/UniXNU/unixnu.toml"), "wb") as f:
                    f.write(tbytes)
                reason = {"empty-initrd": "initrd", "trailing-slash": "path", "dtb-field": "dtb",
                          "non-ascii-initrd": "initrd"}[label]
                control = self.fresh_esp("fixed-" + label, st_bad)
                fixed = b"".join(line for line in tbytes.splitlines(keepends=True)
                                 if not line.startswith((b"initrd =", b"dtb =")))
                Path(control, WHITELIST[-1]).write_bytes(fixed.replace(b'kernel.macho/"', b'kernel.macho"'))
                self.publisher_rejects(st_bad, reason, label, control)
                mut = self.mutate_signed_release("mut-r6-b3-" + label, self.rel_v2_priv, toml_bytes=tbytes)
                srv_m = StaticServer(mut)
                try:
                    cfg_m = self.write_cfg("cfg-r6-b3-" + label, {"base_url": srv_m.url})
                    for kind in ("python", "swift"):
                        esp = self.fresh_esp("esp-r6-b3-%s-%s" % (label, kind))
                        before = snapshot(esp)
                        r_c = self.run_client(kind, cfg_m, "update", esp=esp)
                        self.assertEqual(r_c.returncode, 2, r_c.stdout)
                        self.assertIn(reason, r_c.stdout.decode())
                        self.assertEqual(before, snapshot(esp))
                finally:
                    srv_m.stop()

            # (4) BLOCKING 4: DarwinBoot final memory layout (230 MiB kernel span > 224 MiB default 256-32 MiB window)
            big_k = bytearray(make_valid_kernel_macho(b"BIGSPAN"))
            # Patch vmsize of LC_SEGMENT_64 (offset 32 + 32 = 64) to 230 MiB (passes 254 MiB header check, fails 224 MiB PlaceImage!)
            struct.pack_into("<Q", big_k, 32 + 32, 230 * 1024 * 1024)
            st_big = os.path.join(self.tmp, "stage-r6-b4")
            shutil.copytree(self.stage_v2, st_big)
            with open(os.path.join(st_big, "EFI/UniXNU/Payloads/kernel.macho"), "wb") as f:
                f.write(big_k)
            control = self.fresh_esp("fixed-span", st_big)
            Path(control, WHITELIST[0]).write_bytes(make_valid_kernel_macho(b"BIGSPAN"))
            self.publisher_rejects(st_big, "DarwinBoot 最终内存布局超限", "span", control)
            mut_b4 = self.mutate_signed_release("mut-r6-b4", self.rel_v2_priv, kernel_bytes=bytes(big_k))
            srv_b4 = StaticServer(mut_b4)
            try:
                cfg_b4 = self.write_cfg("cfg-r6-b4", {"base_url": srv_b4.url})
                for kind in ("python", "swift"):
                    esp = self.fresh_esp("esp-r6-b4-" + kind)
                    before = snapshot(esp)
                    r_c = self.run_client(kind, cfg_b4, "update", esp=esp)
                    self.assertEqual(r_c.returncode, 2, r_c.stdout)
                    self.assertIn("DarwinBoot 最终内存布局超限", r_c.stdout.decode())
                    self.assertEqual(before, snapshot(esp))
            finally:
                srv_b4.stop()

            # (5) BLOCKING 6: Missing ota-state.json with mixed live payload MUST refuse re-backup over intact .prev!
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r6-b6-" + kind)
                self.assertEqual(self.run_client(kind, cfg_v2, "update", esp=esp).returncode, 0)
                # Overwrite live kernel with v3's valid kernel and delete ota-state.json
                shutil.copy2(os.path.join(self.stage_v3, "EFI/UniXNU/Payloads/kernel.macho"),
                             os.path.join(esp, "EFI/UniXNU/Payloads/kernel.macho"))
                os.remove(os.path.join(esp, "EFI/UniXNU/ota-state.json"))
                prev_before = snapshot(os.path.join(esp, "EFI/UniXNU/Payloads.prev"))
                r_mix = self.run_client(kind, cfg_v3, "update", esp=esp)
                self.assertNotEqual(r_mix.returncode, 0, "%s re-backed up mixed payload after state loss!" % kind)
                self.assertEqual(snapshot(os.path.join(esp, "EFI/UniXNU/Payloads.prev")), prev_before)

            # (6) BLOCKING 7: schema 2 missing tx_id rejected; backup missing target_version rejected; manual rollback verifies tx_id
            for kind in ("python", "swift"):
                esp = self.fresh_esp("esp-r6-b7-" + kind, with_existing_backup=True)
                with open(os.path.join(esp, "EFI/UniXNU/ota-state.json"), "w", encoding="utf-8") as f:
                    json.dump({"schema_version": 2, "phase": "writing", "target_version": "27.3.1", "manifest_sha256": "a" * 64}, f)
                r_st = self.run_client(kind, cfg_v2, "update", esp=esp)
                self.assertEqual(r_st.returncode, 2, r_st.stdout)
                self.assertIn("tx_id", r_st.stdout.decode())
                Path(esp, STATE).unlink()
                path = Path(esp, PREV, META)
                obj = json.loads(path.read_bytes())
                del obj["target_version"]
                path.write_text(json.dumps(obj))
                self.rejected(kind, cfg_v2, esp, "target_version", "rollback")

                # Manual rollback with active writing state having mismatched tx_id must fail without mutating .prev/.old
                esp_rb = self.fresh_esp("esp-r6-b7-rb-" + kind, with_existing_backup=True)
                with open(os.path.join(esp_rb, "EFI/UniXNU/ota-state.json"), "w", encoding="utf-8") as f:
                    json.dump({"schema_version": 2, "phase": "writing", "target_version": "27.3.1",
                               "manifest_sha256": "a" * 64, "tx_id": "wrong-tx-id-9999"}, f)
                before_rb = snapshot(esp_rb)
                r_rb = self.run_client(kind, cfg_v2, "rollback", esp=esp_rb)
                self.assertEqual(r_rb.returncode, 2, r_rb.stdout)
                self.assertIn("tx_id", r_rb.stdout.decode())
                self.assertEqual(before_rb, snapshot(esp_rb))

            # (7) IMPORTANT: OTA-03 real-request tests (base_url="" + auth_hosts=[] + manifest_urls, and mirrors)
            secret = "r6-ota03-secret-token"
            srv_m1 = StaticServer(self.rel_v2_priv)
            srv_m2 = StaticServer(self.rel_v2_priv)
            try:
                cfg_dbl_empty = self.write_cfg("cfg-r6-ota03-empty", {
                    "base_url": "",
                    "auth_hosts": [],
                    "auth_token": secret,
                    "manifest_urls": [srv_m1.url + "/manifest.json"],
                })
                # mirrors are GitHub release proxy prefixes: <mirror>/<https://github.com/<repo>/releases/latest/download/manifest.json>.
                # Serve that exact path from local srv_m1 so the mirror candidate succeeds without any external network call;
                # srv_m2 stands in as an unrelated authorized origin so we can prove the token is not sent cross-site to the mirror.
                gh_repo = "example-owner/example-ota"
                gh_sub = "https:/github.com/%s/releases/latest/download" % gh_repo
                mirror_root = os.path.join(self.tmp, "mirror-root-r6")
                shutil.rmtree(mirror_root, ignore_errors=True)
                os.makedirs(os.path.join(mirror_root, gh_sub), exist_ok=True)
                for fn in os.listdir(self.rel_v2_priv):
                    fp = os.path.join(self.rel_v2_priv, fn)
                    if os.path.isfile(fp):
                        shutil.copy2(fp, os.path.join(mirror_root, gh_sub, fn))
                cfg_mirror = self.write_cfg("cfg-r6-ota03-mirror", {
                    "github_repo": gh_repo,
                    "mirrors": [srv_m1.url + "/"],
                    "base_url": srv_m2.url,
                    "auth_hosts": ["127.0.0.1:%d" % srv_m2.port],
                    "auth_token": secret,
                })
                for kind in ("python", "swift"):
                    esp_a = self.fresh_esp("esp-r6-ota03-" + kind)
                    srv_m1.directory = self.rel_v2_priv
                    srv_m1.seen_paths.clear()
                    srv_m1.seen_auth.clear()
                    r_e = self.run_client(kind, cfg_dbl_empty, "check", esp=esp_a)
                    self.assertEqual(r_e.returncode, 10, "%s OTA-03 double-empty check failed:\n%s" % (kind, r_e.stdout.decode()))
                    self.assertTrue(len(srv_m1.seen_paths) > 0, "%s made no HTTP request" % kind)
                    for path_r, auth_r in zip(srv_m1.seen_paths, srv_m1.seen_auth):
                        self.assertIsNone(auth_r, "%s leaked Authorization to manifest_urls when base_url='' & auth_hosts=[]: %s" % (kind, path_r))

                    srv_m1.seen_paths.clear()
                    srv_m1.seen_auth.clear()
                    srv_m2.seen_paths.clear()
                    srv_m2.seen_auth.clear()
                    srv_m1.directory = mirror_root
                    r_m = self.run_client(kind, cfg_mirror, "check", esp=esp_a)
                    self.assertEqual(r_m.returncode, 10, "%s OTA-03 mirror check failed:\n%s" % (kind, r_m.stdout.decode()))
                    self.assertEqual([p.split("/")[-1] for p in srv_m1.seen_paths], ["manifest.json", "manifest.json.sig"])
                    self.assertIn(srv_m1.url, r_m.stdout.decode())
                    self.assertFalse(srv_m2.seen_paths)
                    for path_r, auth_r in zip(srv_m1.seen_paths, srv_m1.seen_auth):
                        self.assertIsNone(auth_r, "%s leaked Authorization to mirror host: %s" % (kind, path_r))
            finally:
                srv_m1.stop()
                srv_m2.stop()

            # (8) IMPORTANT: Swift --background-check MUST NOT auto-install (check & notify only)
            esp_bg = self.fresh_esp("esp-r6-bg")
            before_bg = snapshot(esp_bg)
            r_bg = self.run_client("swift", cfg_v2, "background-check", esp=esp_bg)
            self.assertEqual(r_bg.returncode, 0, "Swift --background-check failed:\n%s" % r_bg.stdout.decode())
            self.assertEqual(before_bg, snapshot(esp_bg), "Swift --background-check silently auto-installed without user approval!")

            # (9) IMPORTANT: check must NOT exit 10 when ESP is missing; diag refuses staging-only ESP; THIRD_PARTY_LICENSES.txt restored on rollback
            for kind in ("python", "swift"):
                r_noesp = self.run_client(kind, cfg_v2, "check", esp=os.path.join(self.tmp, "nonexistent-esp-" + kind))
                self.assertEqual(r_noesp.returncode, 2, "%s check returned %d instead of 2 on missing ESP" % (kind, r_noesp.returncode))

                esp_stg = os.path.join(self.tmp, "esp-r6-diag-stg-" + kind)
                os.makedirs(os.path.join(esp_stg, "EFI/UniXNU/Payloads.prev.staging"), exist_ok=True)
                bad_zip = os.path.join(esp_stg, "diag.zip")
                r_dg_stg = self.run_client(kind, cfg_v2, "diagnose", esp=esp_stg, extra=["--out", bad_zip])
                self.assertNotEqual(r_dg_stg.returncode, 0, "%s diagnose allowed writing inside staging-only ESP" % kind)
                self.assertFalse(os.path.exists(bad_zip))

                # THIRD_PARTY_LICENSES.txt backed up and restored on rollback
                esp_lic = self.fresh_esp("esp-r6-lic-" + kind)
                lic_p = os.path.join(esp_lic, "EFI/UniXNU/THIRD_PARTY_LICENSES.txt")
                with open(lic_p, "wb") as lf:
                    lf.write(b"ORIGINAL_LIC_V1\n")
                self.assertEqual(self.run_client(kind, cfg_v2, "update", esp=esp_lic).returncode, 0)
                with open(lic_p, "wb") as lf:
                    lf.write(b"MODIFIED_LIC_V2\n")
                self.assertEqual(self.run_client(kind, cfg_v2, "rollback", esp=esp_lic).returncode, 0)
                self.assertEqual(Path(lic_p).read_bytes(), b"ORIGINAL_LIC_V1\n", "%s rollback failed to restore THIRD_PARTY_LICENSES.txt!" % kind)

            # Exercise the default lock in an isolated shared directory, with no file override.
            shared = os.path.join(self.tmp, "unixnu-ota-lock")
            os.makedirs(shared, exist_ok=True)
            for kind in ("python", "swift"):
                env = {"HOME": os.path.join(self.tmp, "alt-home-" + kind), "UNIXNU_OTA_LOCK_FILE": ""}
                os.makedirs(env["HOME"], exist_ok=True)
                esp_lk = self.fresh_esp("esp-r6-lock-" + kind)
                before = snapshot(esp_lk)
                with open(os.path.join(shared, "ota.lock"), "a+") as lf:
                    fcntl.flock(lf.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
                    busy = self.run_client(kind, cfg_v2, "update", esp=esp_lk, env=env)
                    self.assertEqual(busy.returncode, 2, busy.stdout)
                    self.assertIn("另一个 UniXNU OTA", busy.stdout.decode())
                    self.assertEqual(before, snapshot(esp_lk))
                released = self.run_client(kind, cfg_v2, "update", esp=esp_lk, env=env)
                self.assertEqual(released.returncode, 0, released.stdout)
        finally:
            srv2.stop()
            srv3.stop()
            srv1.stop()


    def test_15_darwinboot_boundaries(self):
        limit = (224 << 20) - 5 * 16384
        # Offset 4 keeps the instruction pointer aligned but violates 4 KiB base alignment.
        for offset in (0, 4096, 8192, 12288, 4):
            aligned = limit - offset
            for delta in ((0, 4096) if offset != 4 else (0,)):
                base = 0x100000000 + offset
                reason = "入口点" if offset == 4 else "DarwinBoot 最终内存布局超限" if delta else None
                self.layout_case(str(offset) + "-" + str(delta), base, aligned + delta, None, reason)
        self.layout_case("top", 0xffffffffe0000000, 16384, 1 << 30, "实际窗口相加溢出")
        self.layout_case("top-small", 0xffffffffe0000000, 16384, 256 << 20, None)

    def layout_case(self, name, base, span, window, reason):
        stage = self.fresh_esp("layout-" + name, self.stage_v2)
        kernel = bytearray(make_valid_kernel_macho(b"LAYOUT"))
        struct.pack_into("<QQ", kernel, 56, base, span)
        struct.pack_into("<Q", kernel, 32 + 72 + 272, base + 512)
        adt = build_minimal_adt(window=window)
        Path(stage, WHITELIST[0]).write_bytes(kernel)
        Path(stage, WHITELIST[1]).write_bytes(adt)
        if reason:
            self.publisher_rejects(stage, reason, name)
            if name == "4096-4096":
                self.publisher_rejects(stage, reason, name + "-retained", mode="public-oss")
            release = self.mutate_signed_release("layout-bad-" + name, self.rel_v2_priv, kernel_bytes=bytes(kernel), adt_bytes=adt)
        else:
            release = self._pack(stage, "27.3.8", "layout-ok-" + name)
        cfg = self.config_for("layout-" + name, release)
        for kind in CLIENTS:
            esp = self.fresh_esp("layout-esp-" + name + kind)
            if reason:
                self.rejected(kind, cfg, esp, reason)
            else:
                self.accepted(kind, cfg, esp, extra=["--dry-run"])

    def test_16_boot_dependencies_and_seed_identity(self):
        def packed(tag):
            return struct.pack("<8sIIQQQQ", b"DBRDISK1", 1, 4096, 1 << 30, 1, 4096, 4096) + tag * 4096

        def config(seed, alternate=None, persist=2):
            args = "data-persist=%d log-reserve=1024" % persist
            entry = '\n[[entry]]\nid="alt"\ntitle="Alt"\ntype="xnu"\npath="Payloads/kernel.macho"\nargs="%s"\n' % args
            if alternate:
                entry += 'initrd="%s"\n' % alternate
            return make_toml(xnu_args=args).replace('title = "Boot"', 'title = "Boot"\ninitrd="%s"' % seed) + entry

        def stage(name, toml, mode="PackedRAMDisk"):
            root = self._make_stage(self.tmp, name, toml_text=toml)
            Path(root, WHITELIST[1]).write_bytes(build_minimal_adt(ramdisk=mode))
            for leaf in ("seed.img", "second.img"):
                Path(root, "EFI/UniXNU/Payloads", leaf).write_bytes(packed(b"A") if mode == "PackedRAMDisk" else b"image")
            return root

        rd = "Payloads/seed.img"
        other = "Payloads/second.img"
        good = stage("seed-good", config(rd, rd))
        release = self._pack(good, "27.3.8", "seed-rel")
        cfg = self.config_for("seed", release)
        for kind in CLIENTS:
            esp = self.fresh_esp("seed-esp-" + kind, good)
            seed = Path(esp, "EFI/UniXNU", rd)
            seed.write_bytes(packed(b"B"))
            self.rejected(kind, cfg, esp, "seed 内容身份")
            seed.write_bytes(packed(b"A"))
            self.accepted(kind, cfg, esp)
            for p in (Path(esp, VERSION), Path(esp, PREV, META)):
                self.assertEqual(json.loads(p.read_bytes())["initrd_sha256"], {"efi/unixnu/payloads/seed.img": sha(seed)})
            seed.write_bytes(packed(b"B"))
            self.rejected(kind, cfg, esp, "seed 内容身份", "rollback")
            self.rejected(kind, cfg, esp, "seed 内容身份", extra=["--force"])
            legacy = stage("seed-legacy-" + kind, config(rd, other))
            self.rejected(kind, cfg, legacy, "initrd seed")

        for idx, path in enumerate(["Payloads/kernel.macho.ota-tmp", "Payloads/.ota-tmp.extra",
                                    "Payloads/kernel.macho.crypto-hmac.json", "Payloads.prev/seed.img",
                                    "ota-state.json", "unixnu.toml.prev", "Payloads/seed\x7f.img"]):
            toml = config(path, path)
            invalid = stage("seed-invalid-" + str(idx), toml)
            dest = Path(invalid, "EFI/UniXNU", path)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(packed(b"B"))
            self.publisher_rejects(invalid, "initrd", "seed-invalid-" + str(idx), good)
            mutated = self.mutate_signed_release("seed-mut-" + str(idx), release, toml_bytes=toml.encode())
            bad_cfg = self.config_for("invalid-" + str(idx), mutated)
            for kind in CLIENTS:
                self.rejected(kind, bad_cfg, self.fresh_esp("seed-client-" + kind, good), "initrd")

        plain = stage("plain-good", config(rd, other, 0), "RAMDisk")
        plain_rel = self._pack(plain, "27.3.8", "plain-rel")
        plain_cfg = self.config_for("plain", plain_rel)
        for kind in CLIENTS:
            esp = self.fresh_esp("plain-live-" + kind, plain)
            self.accepted(kind, plain_cfg, esp, extra=["--dry-run"])
            Path(esp, "EFI/UniXNU", other).unlink()
            self.rejected(kind, plain_cfg, esp, "initrd")
        for idx, (toml, reason) in enumerate([
                (config(rd, None, 0), "未指定 initrd"),
                (config(rd, "Payloads/kernel.macho.ota-tmp", 0), "initrd"),
                (config(rd, other, 0).replace('path="Payloads/kernel.macho"', 'path="Payloads/kernel.macho/"'), "path")]):
            invalid = stage("alt-" + str(idx), toml, "RAMDisk")
            self.publisher_rejects(invalid, reason, "alt-" + str(idx), plain)
            mutated = self.mutate_signed_release("alt-mut-" + str(idx), plain_rel, toml_bytes=toml.encode())
            bad_cfg = self.config_for("alt-" + str(idx), mutated)
            for kind in CLIENTS:
                self.rejected(kind, bad_cfg, self.fresh_esp("alt-esp-" + kind, plain), reason)

        chosen = make_toml().replace("\n[[entry]]\nid = \"install\"", "\n[entry.chosen]\nflag = 1\n[[entry]]\nid = \"install\"")
        chosen += "\n[entry.chosen]\nflag = 2\n"
        valid = self._make_stage(self.tmp, "chosen-valid", toml_text=chosen)
        rel = self._pack(valid, "27.3.8", "chosen-rel")
        cfg = self.config_for("chosen", rel)
        duplicate = chosen + "[entry.chosen]\nextra = 1\n"
        invalid = self._make_stage(self.tmp, "chosen-invalid", toml_text=duplicate)
        self.publisher_rejects(invalid, "重复定义表", "chosen", valid)
        bad = self.config_for("dup", self.mutate_signed_release("dup", rel, toml_bytes=duplicate.encode()))
        for kind in CLIENTS:
            esp = self.fresh_esp("chosen-" + kind)
            self.accepted(kind, cfg, esp, extra=["--dry-run"])
            self.rejected(kind, bad, esp, "重复定义表")

    def test_17_transaction_generations_and_factory(self):
        # All versions have byte-identical boot files, but distinct version and license identities.
        rel2 = self._pack(self.stage_v1, "27.3.2", "same-2")
        cfg2 = self.config_for("same-2", rel2)
        cfg3 = self.config_for("same-3", self.rel_v3_priv)
        cfg1 = self.config_for("same-1", self.rel_v1_priv)
        sizes = [x["size"] for x in json.loads(Path(self.rel_v3_priv, "manifest.json").read_bytes())["files"].values()]
        reusable_space = sum(sizes) + max(sizes) + (4 << 20)
        for kind, other in zip(CLIENTS, reversed(CLIENTS)):
            esp = self.fresh_esp("identical-" + kind)
            Path(esp, LICENSE).write_bytes(b"factory")
            self.accepted(kind, cfg2, esp)
            version = json.loads(Path(esp, VERSION).read_bytes())
            license_bytes = Path(esp, LICENSE).read_bytes()
            for point in ("before_staging", "after_staging"):
                root = self.fresh_esp("same-" + point + kind, esp)
                r = self.run_client(kind, cfg3, "update", esp=root, env={"UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": point})
                self.assertEqual(r.returncode, 98, r.stdout)
                state = json.loads(Path(root, STATE).read_bytes())
                self.assertEqual(state["phase"], "backing_up")
                self.assertEqual(state["source_version_sha256"], sha(Path(root, VERSION)))
                self.assertEqual(state["history_sha256"], sha(Path(root, PREV, META)))
                stag = Path(root, PREV + ".staging")
                if point == "before_staging":
                    self.assertFalse(stag.exists())
                    Path(root, VERSION).unlink()
                    self.rejected(other, cfg1, root, "ota-version.json")
                    self.rejected(kind, cfg1, root, "ota-version.json", "check")
                    continue
                staged = json.loads((stag / META).read_bytes())
                self.assertEqual(staged["tx_id"], state["tx_id"])
                self.assertEqual(staged["previous_version_file"], version)
                for field, invalid in (("tx_id", "foreign"), ("previous_version_file", dict(version, channel="other"))):
                    (stag / META).write_text(json.dumps(dict(staged, **{field: invalid})))
                    self.rejected(other, cfg3, root, "备份")
                (stag / META).write_text(json.dumps(staged))
                self.assertNotEqual(staged["tx_id"], json.loads(Path(root, PREV, META).read_bytes())["tx_id"])
                # Reusable backing_up computes exact step-by-step forward/rollback peak (plus TOML_PREV)
                # and credits reclaimable outgoing PREV_DIR when PREV_OLD_DIR is absent.
                rel3_m = json.loads(Path(self.rel_v3_priv, "manifest.json").read_bytes())["files"]
                ord3 = [r for r in WHITELIST if r != "EFI/UniXNU/unixnu.toml"] + ["EFI/UniXNU/unixnu.toml"]
                tp_cur = Path(root, "EFI/UniXNU/unixnu.toml.prev").stat().st_size if Path(root, "EFI/UniXNU/unixnu.toml.prev").exists() else 0
                t_old = Path(root, "EFI/UniXNU/unixnu.toml").stat().st_size
                cum = t_old - tp_cur
                pk = t_old
                for r3 in ord3:
                    nsz = rel3_m[r3]["size"]
                    csz = Path(root, r3).stat().st_size
                    pk = max(pk, cum + nsz)
                    cum += nsz - csz
                if "THIRD_PARTY_LICENSES.txt" in rel3_m:
                    nsz = rel3_m["THIRD_PARTY_LICENSES.txt"]["size"]
                    csz = Path(root, LICENSE).stat().st_size if Path(root, LICENSE).exists() else 0
                    pk = max(pk, cum + nsz)
                reuse_need = max(pk, 0) + (4 << 20)
                prev_reclaim = sum(p.stat().st_size for p in Path(root, PREV).rglob("*") if p.is_file())
                self.rejected(other, cfg3, root, "空间不足", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(max(2 << 20, reuse_need - prev_reclaim - 1))})
                self.accepted(other, cfg3, root, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(max(2 << 20, reuse_need - prev_reclaim))})
                self.assertEqual(json.loads(Path(root, PREV, META).read_bytes()), staged)
                self.accepted(kind, cfg3, root, "rollback")
                self.assertEqual(json.loads(Path(root, VERSION).read_bytes()), version)
                self.assertEqual(Path(root, LICENSE).read_bytes(), license_bytes)
            # The durable writing marker precedes removal of the outgoing generation.
            window = self.fresh_esp("writing-window-" + kind, esp)
            r = self.run_client(kind, cfg3, "update", esp=window, env={"UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "after_writing"})
            self.assertEqual(r.returncode, 98, r.stdout)
            marker = json.loads(Path(window, STATE).read_bytes())
            self.assertEqual((marker["phase"], marker["written_files"]), ("writing", []))
            self.assertEqual(marker["tx_id"], json.loads(Path(window, PREV, META).read_bytes())["tx_id"])
            self.assertEqual(snapshot(Path(window, PREV + ".old")), snapshot(Path(esp, PREV)))
            manual = self.fresh_esp("writing-manual-" + kind, window)
            self.accepted(other, cfg3, manual, "rollback")
            self.assertEqual(json.loads(Path(manual, VERSION).read_bytes()), version)
            self.accepted(kind, cfg3, manual)
            self.accepted(other, cfg3, window)
            self.assertFalse(Path(window, PREV + ".old").exists())

            # Loss of the version alone must not reclassify a historical backup as factory.
            Path(esp, STATE).unlink()
            Path(esp, VERSION).unlink()
            self.rejected(kind, cfg1, esp, "ota-version.json")
            legacy = Path(esp, PREV, META)
            legacy.write_text(json.dumps({"schema_version": 1, "previous_version": "27.3.0",
                                          "files": json.loads(legacy.read_bytes())["files"]}))
            self.rejected(other, cfg1, esp, "ota-version.json")
            legacy.write_text("{")
            self.rejected(kind, cfg1, esp, "ota-version.json")

            first = self.fresh_esp("first-reuse-" + kind)
            r = self.run_client(kind, cfg3, "update", esp=first, env={"UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "after_commit"})
            self.assertEqual(r.returncode, 98, r.stdout)
            self.accepted(other, cfg3, first, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(reusable_space)})
            self.accepted(kind, cfg3, first, "rollback")
            r = self.run_client(kind, cfg3, "update", esp=first, env={"UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "after_commit"})
            self.assertEqual(r.returncode, 98, r.stdout)
            self.assertTrue(Path(first, PREV + ".old", META).is_file())
            self.accepted(other, cfg3, first)

    def test_18_mixed_gpu_and_incomplete_versions(self):
        cfg = self.config_for("public", self.rel_v2_pub)
        # Private package differs from the installed public version only at GPU and TOML.
        stage = self.fresh_esp("gpu-switch", self.stage_v2)
        Path(stage, WHITELIST[-1]).write_text(make_toml() + "\n# v3\n")
        cfg3 = self.config_for("gpu-switch", self._pack(stage, "27.3.3", "gpu-switch-rel"))
        for kind, other in zip(CLIENTS, reversed(CLIENTS)):
            root = self.fresh_esp("gpu-switch-" + kind)
            self.accepted(kind, cfg, root)
            vp = Path(root, VERSION)
            version = json.loads(vp.read_bytes())
            self.assertEqual(version["files"][WHITELIST[5]], sha(Path(self.stage_v1, WHITELIST[5])))
            for invalid in (None, [], {}, "missing", "partial", "bad-digest"):
                obj = dict(version)
                if invalid == "missing":
                    del obj["files"]
                elif invalid == "partial":
                    obj["files"] = {k: v for k, v in version["files"].items() if k != WHITELIST[5]}
                elif invalid == "bad-digest":
                    obj["files"] = dict(version["files"], **{WHITELIST[5]: "illegal"})
                else:
                    obj["files"] = invalid
                vp.write_text(json.dumps(obj))
                self.rejected(other, cfg3, root, "files")
            vp.write_text(json.dumps(version))
            r = self.run_client(other, cfg3, "update", esp=root, env={"UNIXNU_OTA_TEST_FAIL_AFTER": "6"})
            self.assertEqual(r.returncode, 99, r.stdout)
            self.assertEqual(json.loads(Path(root, STATE).read_bytes())["written_files"], WHITELIST[:6])
            self.assertNotEqual(sha(Path(root, WHITELIST[5])), version["files"][WHITELIST[5]])
            self.assertEqual(sha(Path(root, WHITELIST[-1])), version["files"][WHITELIST[-1]])
            Path(root, STATE).unlink()
            self.rejected(kind, cfg3, root, "混合载荷")
            self.accepted(other, cfg3, root, "rollback")
            self.assertEqual(json.loads(vp.read_bytes()), version)

    def test_19_legacy_cross_client_restore(self):
        cfg = self.config_for("legacy", self.rel_v2_priv)
        for kind, other in zip(CLIENTS, reversed(CLIENTS)):
            esp = self.fresh_esp("legacy-" + kind, with_existing_backup=True)
            meta = Path(esp, PREV, META)
            files = json.loads(meta.read_bytes())["files"]
            files[LICENSE] = None
            meta.write_text(json.dumps({"schema_version": 1, "previous_version": "27.3.0", "files": files}))
            for idx, rel in enumerate(WHITELIST[:-1] + [LICENSE, WHITELIST[-1]]):
                actor = kind if idx % 2 == 0 else other
                r = self.run_client(actor, cfg, "rollback", esp=esp, env={"OTA_RESTORE_AFTER": rel})
                self.assertEqual(r.returncode, 97, r.stdout)
                state = json.loads(Path(esp, STATE).read_bytes())
                self.assertEqual(state["phase"], "rolling_back")
                self.assertEqual(state["backup_sha256"], sha(meta))
                self.assertEqual(state["tx_id"], "legacy-" + sha(meta))
                if files[rel]:
                    self.assertEqual(sha(Path(esp, rel)), files[rel])
                if idx == 0:
                    for field in ("tx_id", "manifest_sha256"):
                        broken = dict(state)
                        if field == "tx_id":
                            del broken[field]
                        else:
                            broken[field] = "manual-rollback"
                        Path(esp, STATE).write_text(json.dumps(broken))
                        self.rejected(other, cfg, esp, field, "rollback")
                    Path(esp, STATE).write_text(json.dumps(state))
            self.accepted(kind, cfg, esp, "rollback")
            self.assertEqual(json.loads(Path(esp, VERSION).read_bytes())["files"], files)
            self.assertFalse(Path(esp, STATE).exists())
            self.accepted(other, cfg, esp)

            # Legacy factory backups did not record the license. Preserve the
            # untouched file and bind its actual hash on successful restoration.
            root = self.fresh_esp("old-factory-" + kind, with_existing_backup=True)
            del files[LICENSE]
            Path(root, PREV, META).write_text(json.dumps({"schema_version": 1, "previous_version": "factory", "files": files}))
            Path(root, LICENSE).write_bytes(b"existing")
            self.accepted(kind, cfg, root, "rollback")
            self.assertFalse(Path(root, VERSION).exists())
            self.assertEqual(json.loads(Path(root, STATE).read_bytes())["source_files"][LICENSE], sha(Path(root, LICENSE)))
            self.accepted(other, cfg, root)

    def test_20_recovery_plan_and_space(self):
        cfg2 = self.config_for("plan-2", self.rel_v2_priv)
        cfg3 = self.config_for("plan-3", self.rel_v3_priv)
        for kind, other in zip(CLIENTS, reversed(CLIENTS)):
            esp = self.fresh_esp("plan-" + kind)
            Path(esp, LICENSE).write_bytes(b"")
            self.accepted(kind, cfg2, esp)
            self.accepted(other, cfg2, esp, "rollback")
            self.assertEqual(Path(esp, LICENSE).read_bytes(), b"")
            self.accepted(kind, cfg2, esp)
            for step in ("8", "9", "10"):
                root = self.fresh_esp("late-" + step + kind, esp)
                r = self.run_client(kind, cfg3, "update", esp=root, env={"UNIXNU_OTA_TEST_FAIL_AFTER": step})
                self.assertEqual(r.returncode, 99, r.stdout)
                self.assertEqual(json.loads(Path(root, STATE).read_bytes())["phase"], "complete" if step == "10" else "writing")
                self.accepted(other, cfg3, root, "rollback")
                self.assertEqual(json.loads(Path(root, VERSION).read_bytes())["version"], "27.3.2")
            r = self.run_client(kind, cfg3, "update", esp=esp, env={"UNIXNU_OTA_TEST_FAIL_AFTER": "2"})
            self.assertEqual(r.returncode, 99, r.stdout)
            prev = Path(esp, PREV)
            old = Path(esp, PREV + ".old")
            prev.rename(old)
            prev.mkdir()
            (prev / META).write_text("{")
            for rel in WHITELIST[:4]:
                Path(esp, rel).write_bytes(b"x")
            peak = sum((old / Path(rel).name).stat().st_size for rel in WHITELIST[:4]) - 3 + (2 << 20)
            self.rejected(other, cfg2, esp, "累计峰值", extra=["--dry-run"], env={"UNIXNU_OTA_TEST_FREE_BYTES": str(peak - 1)})
            self.rejected(other, cfg2, esp, "累计峰值", "rollback", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(peak - 1)})
            before = snapshot(esp)
            self.accepted(other, cfg2, esp, extra=["--dry-run"], env={"UNIXNU_OTA_TEST_FREE_BYTES": str(peak)})
            self.assertEqual(before, snapshot(esp))
            # Recovery increases usage. Test the exact post-restore update
            # threshold with the same files used by the real execution.
            sizes = [i["size"] for i in json.loads(Path(self.rel_v2_priv, "manifest.json").read_bytes())["files"].values()]
            recovered = [(old / Path(rel).name).stat().st_size for rel in WHITELIST + [LICENSE]]
            net = sum(recovered) - sum(Path(esp, rel).stat().st_size for rel in WHITELIST + [LICENSE])
            self.assertGreater(net, 0)
            target = self.mutate_signed_release("plan-4-" + kind, self.rel_v2_priv, version="27.3.4")
            cfg4 = self.config_for("plan-4-" + kind, target)
            need = max(sum(sizes) * 2, sum(recovered) + sum(sizes) + max(sizes + recovered)) + (4 << 20)
            self.rejected(other, cfg4, esp, "空间不足", extra=["--dry-run"],
                          env={"UNIXNU_OTA_TEST_FREE_BYTES": str(need + net - 1)})
            self.accepted(other, cfg4, esp, extra=["--dry-run"], env={"UNIXNU_OTA_TEST_FREE_BYTES": str(need + net)})
            self.assertEqual(before, snapshot(esp))
            restored = self.fresh_esp("plan-restored-" + kind, esp)
            self.accepted(other, cfg4, restored, "rollback")
            restored_gz = self.fresh_esp("plan-restored-gz-" + kind, restored)
            self.rejected(kind, cfg4, restored_gz, "空间不足", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(need - 1)})
            self.accepted(kind, cfg4, restored, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(need)})
            self.assertIsNone(json.loads(Path(restored, PREV, META).read_bytes()).get("format"))
            self.accepted(other, cfg2, esp, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(peak)})
            self.assertEqual(json.loads(Path(esp, VERSION).read_bytes())["version"], "27.3.2")

            big = self.fresh_esp("big-lic-" + kind)
            Path(big, LICENSE).write_bytes(self._incompressible_bytes(b"big-lic", 3 << 20))
            # Even with incompressible 3 MiB license, gzip backup (3.0 MiB) + rollback peak (3 MiB + 2 MiB = 5 MiB)
            # fits in 9 MiB (writeAvail = 6 MiB >= 5 MiB) but fails closed at 7 MiB (writeAvail = 4 MiB < 5 MiB)!
            self.rejected(kind, cfg2, big, "空间不足", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(7 << 20)})
            self.accepted(kind, cfg2, big, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(9 << 20)})
            self.assertEqual(json.loads(Path(big, PREV, META).read_bytes()).get("format"), "gzip")
            self.accepted(other, cfg2, big, "rollback")
            self.assertEqual(Path(big, LICENSE).stat().st_size, 3 << 20)
            big_raw = self.fresh_esp("big-lic-raw-" + kind)
            Path(big_raw, LICENSE).write_bytes(self._incompressible_bytes(b"big-lic-raw", 3 << 20))
            self.accepted(kind, cfg2, big_raw, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(11 << 20)})
            self.assertIsNone(json.loads(Path(big_raw, PREV, META).read_bytes()).get("format"))
            self.accepted(other, cfg2, big_raw, "rollback")

            # A complete staging candidate for the wrong transaction must never be promoted.
            state = json.loads(Path(big, STATE).read_bytes())
            state.update(phase="writing", tx_id="wrong", target_version="27.3.2")
            Path(big, STATE).write_text(json.dumps(state))
            Path(big, PREV).rename(Path(big, PREV + ".staging"))
            Path(big, PREV).mkdir()
            Path(big, PREV, META).write_text("{")
            self.rejected(kind, cfg2, big, "tx_id", "rollback")


    def test_21_signed_metadata_archive_and_confirmation(self):
        cfg = self.config_for("signed-input", self.rel_v2_priv)
        esps = {kind: self.fresh_esp("signed-" + kind) for kind in CLIENTS}
        manifest = Path(self.rel_v2_priv, "manifest.json")
        for label, reason in (("missing-product", "本产品"), ("missing-device", "manifest.device"),
                              ("null-device", "manifest.device"), ("numeric-vroot", "required_vroot_sha256"),
                              ("numeric-hash", "manifest files"), ("null-schema", "manifest.schema"),
                              ("pax", "PAX"), ("manifest-only", "缺少必需文件")):
            release = Path(self.tmp, "signed-" + label)
            shutil.copytree(self.rel_v2_priv, release)
            m = json.loads(manifest.read_bytes())
            if label.startswith("missing-"):
                del m[label.split("-")[1]]
            elif label.startswith("null-"):
                m[label.split("-")[1]] = None
            elif label == "numeric-vroot":
                m["required_vroot_sha256"] = int("1" * 64)
            elif label == "numeric-hash":
                m["files"][WHITELIST[0]]["sha256"] = int("1" * 64)
            elif label == "manifest-only":
                del m["files"][WHITELIST[2]]
            else:
                path = release / m["tarball"]["filename"]
                with tarfile.open(path, "r:gz") as src:
                    members = [(item, src.extractfile(item).read()) for item in src]
                with tarfile.open(path, "w:gz", format=tarfile.PAX_FORMAT) as dst:
                    for item, data in members:
                        item.pax_headers = {"size": str(len(data))}
                        dst.addfile(item, io.BytesIO(data))
                m["tarball"].update(size=path.stat().st_size, sha256=sha(path))
            (release / "manifest.json").write_text(json.dumps(m))
            self.resign(release)
            bad = self.config_for(label, str(release))
            for kind in CLIENTS:
                self.rejected(kind, bad, esps[kind], reason)
        for kind in CLIENTS:
            root = esps[kind]
            self.assertEqual(self.run_client(kind, cfg, "check", esp=root).returncode, 10)
            for content in ("{", json.dumps({"version": " 27.3.1 "})):
                Path(root, VERSION).write_text(content)
                self.rejected(kind, cfg, root, "ota-version.json", "check")
            Path(root, VERSION).unlink()
            if kind == "swift":
                confirmed = {"OTA_CONFIRMED_VERSION": "27.3.2", "OTA_CONFIRMED_MANIFEST": sha(manifest)}
                for key, wrong in (("OTA_CONFIRMED_VERSION", "27.3.1"), ("OTA_CONFIRMED_MANIFEST", "1" * 64)):
                    self.rejected(kind, cfg, root, "更新清单已变化", env=dict(confirmed, **{key: wrong}))
                self.accepted(kind, cfg, root, env=confirmed)
            else:
                self.accepted(kind, cfg, root)
            self.accepted(kind, cfg, root, "check")
            path = Path(root, PREV, META)
            meta = json.loads(path.read_bytes())
            meta.update(previous_version="27.3.1", from_version="27.3.1", previous_version_file={"version": " 27.3.1 "})
            path.write_text(json.dumps(meta))
            self.rejected(kind, cfg, root, "previous_version_file.version", "rollback")

    def test_22_ambiguous_device_lock_and_diagnostics(self):
        cfg = self.config_for("device-errors", self.rel_v2_priv)
        valid = self.fresh_esp("valid-device")
        unreadable = Path(self.tmp, "uncertain-device")
        unreadable.mkdir()
        (unreadable / "EFI").symlink_to("EFI")
        mock = Path(self.tmp, "device-errors.json")
        disks = [{"DeviceIdentifier": "disk%d" % i, "MediaName": "macos_esp", "IOServiceClass": "NativeUfsEsp",
                  "Internal": True, "FilesystemType": "msdos", "MountPoint": str(mp)}
                 for i, mp in enumerate((valid, unreadable))]
        mock.write_text(json.dumps({"disks": disks}))
        diag_cfg = self.write_cfg("diag-config-token", {"auth_token": "config"})
        for kind in CLIENTS:
            before = snapshot(valid)
            r = self.run_client(kind, cfg, "update", env={"UNIXNU_OTA_DISKUTIL_MOCK": str(mock)})
            self.assertEqual(r.returncode, 2, r.stdout)
            self.assertIn("无法确认目标唯一性", r.stdout.decode())
            self.assertEqual(snapshot(valid), before)
            block = Path(self.tmp, "blocked-" + kind)
            block.write_bytes(b"")
            options = {"OTA_SHARED_DIR": str(block), "UNIXNU_OTA_LOCK_FILE": ""}
            self.rejected(kind, cfg, valid, "共享更新锁目录", env=options)
            block.unlink()
            block.mkdir()
            (block / "ota.lock").mkdir()
            self.rejected(kind, cfg, valid, "更新锁", env=options)
            (block / "ota.lock").rmdir()
            self.accepted(kind, cfg, valid, extra=["--dry-run"], env=options)
            self.assertEqual((block / "ota.lock").stat().st_mode & 0o777, 0o666)

            volume = Path(self.tmp, "residual-" + kind)
            marker = volume / "EFI/UniXNU/unixnu.toml.prev"
            marker.parent.mkdir(parents=True)
            marker.write_bytes(b"partial")
            before = snapshot(volume)
            r = self.run_client(kind, cfg, "diagnose", extra=["--out", str(volume / "unsafe.zip")])
            self.assertEqual(r.returncode, 2, r.stdout)
            self.assertIn("疑似 macos_esp", r.stdout.decode())
            self.assertEqual(snapshot(volume), before)
            safe = Path(self.tmp, "safe-" + kind + ".zip")
            self.accepted(kind, diag_cfg, valid, "diagnose", extra=["--out", str(safe)])
            with zipfile.ZipFile(safe) as z:
                self.assertIn("diagnose-info.txt", z.namelist())
                self.assertTrue(any(b"auth_token" in z.read(name) for name in z.namelist()))
                for name in z.namelist():
                    self.assertNotIn("config", name)
                    self.assertNotIn(b"config", z.read(name))


    def test_23_expanded_archive_budget(self):
        # All signed members fit. Extra zero padding alone exhausts the stream
        # budget, so a sum of member sizes cannot satisfy this assertion.
        release = Path(self.tmp, "expanded-limit")
        shutil.copytree(self.rel_v2_priv, release)
        mp = release / "manifest.json"
        manifest = json.loads(mp.read_bytes())
        package = release / manifest["tarball"]["filename"]
        with gzip.open(package, "rb") as stream:
            tar = stream.read()
        zeros = bytes(1 << 20)
        with gzip.open(package, "wb", compresslevel=1) as stream:
            stream.write(tar)
            for _ in range(512):
                stream.write(zeros)
        manifest["tarball"].update(size=package.stat().st_size, sha256=sha(package))
        mp.write_text(json.dumps(manifest))
        self.resign(release)
        cfg = self.config_for("expanded-limit", str(release))
        for kind in CLIENTS:
            root = self.fresh_esp("expanded-limit-" + kind)
            r = self.rejected(kind, cfg, root, "展开后超过 512 MiB")
            self.assertIn("下载并校验通过", r.stdout.decode())

    # =========================================================================
    # Real-device shared-ESP NativeUfsEsp whole disk (/dev/disk0 WINESP, BusProtocol="Disk Image")
    # =========================================================================
    def _rd_ioreg(self, name, bsd="disk0", location="Internal"):
        xml = (
            '<?xml version="1.0" encoding="UTF-8"?>\n'
            '<!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" "http://www.apple.com/DTDs/PropertyList-1.0.dtd">\n'
            '<plist version="1.0"><array><dict>'
            '<key>IOObjectClass</key><string>NativeUfsEsp</string>'
            '<key>Protocol Characteristics</key><dict>'
            '<key>Physical Interconnect</key><string>Virtual Interface</string>'
            '<key>Physical Interconnect Location</key><string>%s</string>'
            '</dict>'
            '<key>IORegistryEntryChildren</key><array><dict>'
            '<key>BSD Name</key><string>%s</string>'
            '</dict></array>'
            '</dict></array></plist>\n' % (location, bsd)
        )
        p = os.path.join(self.tmp, "ioreg-rd-%s.plist" % name)
        with open(p, "w", encoding="utf-8") as f:
            f.write(xml)
        return p

    def _rd_mock(self, name, disks):
        p = os.path.join(self.tmp, "mock-rd-%s.json" % name)
        with open(p, "w", encoding="utf-8") as f:
            json.dump({"disks": disks}, f)
        return p

    @staticmethod
    def _rd_whole(esp, post_fs="msdos", **over):
        d = {
            "DeviceIdentifier": "disk0", "Whole": True, "Internal": True, "Removable": False,
            "RemovableMedia": False, "Ejectable": False, "Virtual": True, "VirtualOrPhysical": "Virtual",
            "BusProtocol": "Disk Image", "MediaName": "Native macos_esp Media",
            "IORegistryEntryName": "Native macos_esp Media", "VolumeName": "WINESP",
            "Content": "", "MountPoint": "", "UnmountedPath": esp,
            "MountedOverrides": {"FilesystemType": post_fs} if post_fs is not None else {},
        }
        d.update(over)
        return d

    def test_24_real_device_nativeufsesp_whole_disk(self):
        srv = StaticServer(self.rel_v2_priv)
        try:
            cfg = self.write_cfg("cfg-rd", {"base_url": srv.url})
            for kind in CLIENTS:
                def seed(tag):
                    esp = self.fresh_esp("esp-rd-%s-%s" % (tag, kind))
                    ms = os.path.join(esp, "EFI/Microsoft/Boot")
                    os.makedirs(ms, exist_ok=True)
                    Path(ms, "bootmgfw.efi").write_bytes(b"WIN_BOOTMGFW_MARKER" * 32)
                    os.makedirs(os.path.join(esp, "EFI/Microsoft/Recovery"), exist_ok=True)
                    Path(esp, "EFI/Microsoft/Recovery/BCD").write_bytes(b"WIN_REC_BCD_MARKER" * 16)
                    os.makedirs(os.path.join(esp, "EFI/Boot"), exist_ok=True)
                    Path(esp, "EFI/Boot/bootaa64.efi").write_bytes(b"BOOTAA64_MARKER" * 16)
                    return esp, {k: v for k, v in snapshot(esp).items() if not k.startswith("EFI/UniXNU/")}

                def non_unixnu(esp):
                    return {k: v for k, v in snapshot(esp).items() if not k.startswith("EFI/UniXNU/")}

                def run_mock(tag, disks, ioreg_bsd="disk0", location="Internal", action="update"):
                    mock = self._rd_mock("%s-%s" % (tag, kind), disks)
                    ioreg = self._rd_ioreg("%s-%s" % (tag, kind), ioreg_bsd, location)
                    mlog = os.path.join(self.tmp, "mlog-rd-%s-%s.log" % (tag, kind))
                    if os.path.exists(mlog):
                        os.remove(mlog)
                    r = self.run_client(kind, cfg, action, esp=None, env={
                        "UNIXNU_OTA_DISKUTIL_MOCK": mock, "UNIXNU_OTA_IOREG_MOCK": ioreg,
                        "UNIXNU_OTA_MOUNT_LOG": mlog})
                    lines = Path(mlog).read_text() if os.path.exists(mlog) else ""
                    return r, lines

                def assert_balanced(lines, msg):
                    mounts = [l.split("dev=")[1] for l in lines.splitlines() if l.startswith("mount ")]
                    unmounts = [l.split("dev=")[1] for l in lines.splitlines() if l.startswith("unmount ")]
                    self.assertEqual(sorted(mounts), sorted(unmounts), "%s mount leak:\n%s" % (msg, lines))

                # (A) Real-device profile: unmounted NativeUfsEsp whole disk, BusProtocol="Disk Image",
                #     no FilesystemType -> read-only mounted, post-mount msdos -> ACCEPTED; EFI/Microsoft untouched.
                esp, ms_before = seed("ok")
                before_unixnu = sha(os.path.join(esp, "EFI/UniXNU/Payloads/kernel.macho"))
                r, lines = run_mock("ok", [self._rd_whole(esp)])
                self.assertEqual(r.returncode, 0, "%s rejected real-device NativeUfsEsp whole disk:\n%s" % (kind, r.stdout.decode()))
                self.assertIn("mount readOnly=true", lines, "%s did not probe read-only:\n%s" % (kind, lines))
                self.assertIn("dev=disk0", lines)
                self.assertNotEqual(before_unixnu, sha(os.path.join(esp, "EFI/UniXNU/Payloads/kernel.macho")))
                self.assertEqual(json.loads(Path(esp, "EFI/UniXNU/ota-state.json").read_bytes()).get("version"), "27.3.2")
                self.assertEqual(ms_before, non_unixnu(esp), "%s touched files outside EFI/UniXNU" % kind)
                ops = [l.strip() for l in lines.splitlines() if l.strip()]
                self.assertEqual(ops, [
                    "mount readOnly=true forRollback=false dev=disk0",
                    "unmount dev=disk0",
                    "mount readOnly=false forRollback=false dev=disk0",
                    "unmount dev=disk0",
                ], "%s unexpected mount lifecycle:\n%s" % (kind, lines))

                # (A2) Same profile, already mounted read-write beforehand (MountPoint set, msdos) -> ACCEPTED.
                esp, ms_before = seed("mounted")
                d = self._rd_whole(esp, FilesystemType="msdos", MountPoint=esp)
                d.pop("UnmountedPath")
                r, lines = run_mock("mounted", [d])
                self.assertEqual(r.returncode, 0, "%s rejected mounted real-device NativeUfsEsp:\n%s" % (kind, r.stdout.decode()))
                self.assertEqual(ms_before, non_unixnu(esp), "%s touched files outside EFI/UniXNU" % kind)
                self.assertEqual(lines.strip(), "", "%s mounted/unmounted an already-mounted target:\n%s" % (kind, lines))

                # (B) Ordinary .dmg (BusProtocol="Disk Image") not in NativeUfsEsp provenance -> REJECTED, never mounted.
                esp, _ = seed("dmg")
                before = snapshot(esp)
                dmg = self._rd_whole(esp, DeviceIdentifier="disk5", MediaName="Apple Disk Image Media",
                                     IORegistryEntryName="Apple Disk Image Media", VolumeName="macos_esp")
                r, lines = run_mock("dmg", [dmg], ioreg_bsd="disk0")
                self.assertEqual(r.returncode, 2, "%s accepted ordinary disk image:\n%s" % (kind, r.stdout.decode()))
                self.assertNotIn("dev=disk5", lines, "%s mounted ordinary disk image:\n%s" % (kind, lines))
                self.assertEqual(snapshot(esp), before)

                # (B2) Disk image whose media name says disk image, even if ioreg lists it as NativeUfsEsp -> REJECTED.
                esp, _ = seed("dmgmedia")
                before = snapshot(esp)
                r, lines = run_mock("dmgmedia", [self._rd_whole(esp, MediaName="Apple Disk Image Media")])
                self.assertEqual(r.returncode, 2, "%s accepted disk-image media under NativeUfsEsp bus exemption:\n%s" % (kind, r.stdout.decode()))
                self.assertEqual(lines.strip(), "", "%s mounted disk-image media:\n%s" % (kind, lines))
                self.assertEqual(snapshot(esp), before)
                assert_balanced(lines, kind + " dmgmedia")

                # (B3) NativeUfsEsp reported at non-internal interconnect location -> REJECTED.
                esp, _ = seed("extloc")
                before = snapshot(esp)
                r, lines = run_mock("extloc", [self._rd_whole(esp)], location="External")
                self.assertEqual(r.returncode, 2, "%s accepted external-location NativeUfsEsp:\n%s" % (kind, r.stdout.decode()))
                self.assertEqual(lines.strip(), "", "%s mounted rejected external-location NativeUfsEsp:\n%s" % (kind, lines))
                self.assertEqual(snapshot(esp), before)

                # (B4) Real-device profile but Removable=true -> REJECTED.
                esp, _ = seed("remov")
                before = snapshot(esp)
                r, lines = run_mock("remov", [self._rd_whole(esp, Removable=True)])
                self.assertEqual(r.returncode, 2, "%s accepted removable NativeUfsEsp:\n%s" % (kind, r.stdout.decode()))
                self.assertEqual(lines.strip(), "", "%s mounted rejected removable NativeUfsEsp:\n%s" % (kind, lines))
                self.assertEqual(snapshot(esp), before)

                # (C) Verified NativeUfsEsp, post-mount filesystem non-FAT (apfs) or missing -> REJECTED and unmounted.
                for tag, post in (("apfs", "apfs"), ("nofat", None)):
                    esp, _ = seed(tag)
                    before = snapshot(esp)
                    r, lines = run_mock(tag, [self._rd_whole(esp, post_fs=post)])
                    self.assertEqual(r.returncode, 2, "%s accepted post-mount non-FAT (%s):\n%s" % (kind, post, r.stdout.decode()))
                    self.assertIn("mount readOnly=true", lines)
                    self.assertIn("unmount dev=disk0", lines, "%s did not unmount non-FAT probe:\n%s" % (kind, lines))
                    self.assertNotIn("readOnly=false", lines, "%s remounted non-FAT writable:\n%s" % (kind, lines))
                    assert_balanced(lines, kind + " " + tag)
                    self.assertEqual(snapshot(esp), before)

                # (C2) Pre-mount non-empty non-FAT FilesystemType -> REJECTED before mounting.
                esp, _ = seed("preapfs")
                before = snapshot(esp)
                r, lines = run_mock("preapfs", [self._rd_whole(esp, FilesystemType="apfs")])
                self.assertEqual(r.returncode, 2, "%s accepted pre-mount apfs NativeUfsEsp:\n%s" % (kind, r.stdout.decode()))
                self.assertEqual(lines.strip(), "", "%s mounted rejected pre-mount apfs NativeUfsEsp:\n%s" % (kind, lines))
                self.assertNotIn("mount ", lines)
                self.assertEqual(snapshot(esp), before)

                # (D) Non-NativeUfsEsp Whole=true with empty FilesystemType/MountPoint -> SKIPPED/REJECTED.
                esp, _ = seed("nonnative")
                before = snapshot(esp)
                r, lines = run_mock("nonnative", [self._rd_whole(esp, BusProtocol="Disk Image")], ioreg_bsd="disk9")
                self.assertEqual(r.returncode, 2, "%s accepted non-native whole disk:\n%s" % (kind, r.stdout.decode()))
                self.assertNotIn("mount ", lines)
                self.assertEqual(snapshot(esp), before)

                # (E) NativeUfsEsp container whole disk (has disk0s1 child) stays skipped; child partition accepted.
                esp, _ = seed("container")
                container = {
                    "DeviceIdentifier": "disk0", "Internal": True, "BusProtocol": "Virtual Interface",
                    "MediaName": "macos_esp", "Ejectable": False, "RemovableMedia": False,
                    "Partitions": [{
                        "DeviceIdentifier": "disk0s1", "Content": "EFI", "FilesystemType": "msdos",
                        "MountPoint": esp, "Internal": True, "BusProtocol": "Virtual Interface",
                        "MediaName": "macos_esp", "Ejectable": False, "RemovableMedia": False,
                    }],
                }
                mock = self._rd_mock("container-" + kind, [container])
                ioreg = self._rd_ioreg("container-" + kind, "disk0")
                mlog = os.path.join(self.tmp, "mlog-rd-container-%s.log" % kind)
                if os.path.exists(mlog):
                    os.remove(mlog)
                r = self.run_client(kind, cfg, "update", esp=None, env={
                    "UNIXNU_OTA_DISKUTIL_MOCK": mock, "UNIXNU_OTA_IOREG_MOCK": ioreg, "UNIXNU_OTA_MOUNT_LOG": mlog})
                self.assertEqual(r.returncode, 0, "%s container whole disk broke child partition discovery:\n%s" % (kind, r.stdout.decode()))
                lines = Path(mlog).read_text() if os.path.exists(mlog) else ""
                self.assertNotIn("dev=disk0\n", lines, "%s mounted container whole disk:\n%s" % (kind, lines))
                # (F) Parent chain: NativeUfsEsp whole disk (Disk Image bus) with child disk0s1 also on
                #     Disk Image bus; child inherits provenance from its NativeUfsEsp parent -> ACCEPTED,
                #     and the container whole disk itself is never mounted.
                esp, ms_before = seed("child")
                child_disk = {
                    "DeviceIdentifier": "disk0", "Internal": True, "Removable": False, "Ejectable": False,
                    "BusProtocol": "Disk Image", "MediaName": "Native macos_esp Media",
                    "Partitions": [{
                        "DeviceIdentifier": "disk0s1", "Content": "EFI", "FilesystemType": "msdos",
                        "MountPoint": esp, "Internal": True, "Removable": False, "Ejectable": False,
                        "BusProtocol": "Disk Image", "MediaName": "Native macos_esp Media",
                    }],
                }
                r, lines = run_mock("child", [child_disk])
                self.assertEqual(r.returncode, 0, "%s rejected Disk Image bus child of NativeUfsEsp parent:\n%s" % (kind, r.stdout.decode()))
                self.assertNotIn("dev=disk0\n", lines, "%s mounted container whole disk:\n%s" % (kind, lines))
                self.assertEqual(ms_before, non_unixnu(esp))

                # (F2) Same layout but parent NOT NativeUfsEsp (ordinary disk image) -> REJECTED.
                esp, _ = seed("childdmg")
                before = snapshot(esp)
                child_dmg = json.loads(json.dumps(child_disk))
                child_dmg["Partitions"][0]["MountPoint"] = esp
                r, lines = run_mock("childdmg", [child_dmg], ioreg_bsd="disk7")
                self.assertEqual(r.returncode, 2, "%s accepted child of ordinary disk image:\n%s" % (kind, r.stdout.decode()))
                self.assertEqual(lines.strip(), "", "%s mounted child of ordinary disk image:\n%s" % (kind, lines))
                self.assertEqual(snapshot(esp), before)
        finally:
            srv.stop()

    def _make_large_kernel_macho(self, tag: bytes, size_bytes: int = 10 << 20) -> bytes:
        vmaddr = 0xFFFFFE0007004000
        entry = vmaddr + 0x200
        seg = (
            (0x19).to_bytes(4, "little") + (72).to_bytes(4, "little") + b"__TEXT".ljust(16, b"\x00")
            + vmaddr.to_bytes(8, "little") + size_bytes.to_bytes(8, "little")
            + (0).to_bytes(8, "little") + size_bytes.to_bytes(8, "little")
            + (5).to_bytes(4, "little") + (5).to_bytes(4, "little")
            + (0).to_bytes(4, "little") + (0).to_bytes(4, "little")
        )
        thr = (
            (5).to_bytes(4, "little") + (288).to_bytes(4, "little")
            + (6).to_bytes(4, "little") + (68).to_bytes(4, "little")
            + bytes(256) + entry.to_bytes(8, "little") + bytes(8)
        )
        cmds = seg + thr
        hdr = (
            (0xFEEDFACF).to_bytes(4, "little") + (0x0100000C).to_bytes(4, "little")
            + (0).to_bytes(4, "little") + (2).to_bytes(4, "little")
            + (2).to_bytes(4, "little") + len(cmds).to_bytes(4, "little")
            + (0).to_bytes(4, "little") + (0).to_bytes(4, "little")
        )
        body = hdr + cmds + (tag * 64)
        pattern = (b"\xd5\x03\x20\x1f" * 1024)  # compressible ARM64 NOPs
        rem = size_bytes - len(body)
        return body + (pattern * (rem // len(pattern))) + pattern[: rem % len(pattern)]

    def _incompressible_bytes(self, seed: bytes, size_bytes: int) -> bytes:
        # Fast deterministic incompressible stream via chained SHA-256 blocks
        out = bytearray()
        ctr = 0
        while len(out) < size_bytes:
            out.extend(hashlib.sha256(seed + ctr.to_bytes(8, "little")).digest())
            ctr += 1
        return bytes(out[:size_bytes])

    def _make_tight_stage(self, name: str, tag: bytes, version_tag: str, k_size: int = 10 << 20, g_size: int = 2 << 20) -> str:
        toml = make_toml(xnu_args="data-persist=2 log-reserve=1024 owner-vg-vfs=1 build-tag=" + version_tag)
        st = self._make_stage(self.tmp, name, tag=tag, toml_text=toml)
        pdir = os.path.join(st, "EFI/UniXNU/Payloads")
        Path(pdir, "kernel.macho").write_bytes(self._make_large_kernel_macho(tag, k_size))
        Path(pdir, "kernel.macho.gpuaddon").write_bytes(make_gpuaddon(self._incompressible_bytes(b"gpu-" + tag, g_size)))
        return st

    def test_25_gzip_backup_and_tight_esp(self):
        # Analogous to 508 MiB WINESP (281.5 MiB free vs ~175 MiB live payload, ~71 MiB gz backup):
        # 10 MiB compressible kernel + 2 MiB incompressible gpuaddon (~12 MiB live, ~2 MiB gz backup).
        st1 = self._make_tight_stage("gz-st1", b"G1", "gz1")
        st2 = self._make_tight_stage("gz-st2", b"G2", "gz2")
        st3 = self._make_tight_stage("gz-st3", b"G3", "gz3")
        rel2 = self._pack(st2, "27.3.2", "gz-rel2", mode="private-full")
        rel3 = self._pack(st3, "27.3.3", "gz-rel3", mode="private-full")
        cfg2 = self.config_for("gz-2", rel2)
        cfg3 = self.config_for("gz-3", rel3)

        st1_snap = {rel: sha(os.path.join(st1, rel)) for rel in WHITELIST}
        st2_snap = {rel: sha(os.path.join(st2, rel)) for rel in WHITELIST}
        st3_snap = {rel: sha(os.path.join(st3, rel)) for rel in WHITELIST}
        st1_sizes = {rel: os.path.getsize(os.path.join(st1, rel)) for rel in WHITELIST}
        st2_sizes = {rel: os.path.getsize(os.path.join(st2, rel)) for rel in WHITELIST}
        rel2_files = json.loads(Path(rel2, "manifest.json").read_bytes())["files"]
        total_v2 = sum(rel2_files[k]["size"] for k in rel2_files)
        uncomp_need = max(int(total_v2 * 2.5), total_v2 * 2 + (4 << 20), sum(st1_sizes.values()) + total_v2 + st2_sizes["EFI/UniXNU/Payloads/kernel.macho"] + (4 << 20))
        order_v2 = [rel for rel in WHITELIST if rel != "EFI/UniXNU/unixnu.toml"] + ["EFI/UniXNU/unixnu.toml"]
        step_cum = st1_sizes["EFI/UniXNU/unixnu.toml"]  # step 0: materialize unixnu.toml.prev
        step_peak = step_cum
        for rel in order_v2:
            nsz = rel2_files[rel]["size"]
            csz = st1_sizes.get(rel, 0)
            step_peak = max(step_peak, step_cum + nsz)
            step_cum += nsz - csz
        lic_key = os.path.basename(LICENSE)
        if lic_key in rel2_files:
            step_peak = max(step_peak, step_cum + rel2_files[lic_key]["size"])
        step_peak_need = max(step_peak, 0) + (4 << 20)
        tight_free = 20 << 20
        self.assertLess(tight_free, uncomp_need)

        def raw_name(rel):
            return "unixnu.toml" if rel == "EFI/UniXNU/unixnu.toml" else os.path.basename(rel)

        for kind, other in zip(CLIENTS, reversed(CLIENTS)):
            # (1) Tight-space auto-switch v1 -> v2 + verify gzip layout + cross-client rollback
            esp = self.fresh_esp("gz-esp-" + kind, stage=st1)
            r = self.accepted(kind, cfg2, esp, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_free)})
            self.assertIn("gzip 压缩备份", r.stdout.decode(), (kind, r.stdout.decode()))
            prev = Path(esp, PREV)
            meta = json.loads((prev / META).read_bytes())
            self.assertEqual(meta.get("format"), "gzip")
            comp = meta.get("compressed_files")
            self.assertIsInstance(comp, dict)
            non_null = {k for k, v in meta["files"].items() if v is not None}
            self.assertEqual(set(comp.keys()), non_null)
            for rel, val in meta["files"].items():
                self.assertFalse((prev / raw_name(rel)).exists(), (kind, rel))
                if val is None:
                    self.assertFalse((prev / (raw_name(rel) + ".gz")).exists(), (kind, rel))
                else:
                    gzp = prev / (raw_name(rel) + ".gz")
                    self.assertTrue(gzp.is_file(), (kind, gzp))
                    self.assertEqual(comp[rel]["path"], raw_name(rel) + ".gz")
                    self.assertEqual(comp[rel]["sha256"], sha(str(gzp)))
                    self.assertEqual(comp[rel]["size"], gzp.stat().st_size)
                    self.assertEqual(comp[rel]["raw_size"], st1_sizes[rel])
            self.assertLess(sum(c["size"] for c in comp.values()), 3 << 20)
            # Plaintext unixnu.toml.prev materialized for legacy visibility
            self.assertEqual(sha(os.path.join(esp, "EFI/UniXNU/unixnu.toml.prev")), st1_snap["EFI/UniXNU/unixnu.toml"])
            # Live files updated to v2; ota-version.json carries raw hashes and no format/compressed_files
            ver_obj = json.loads(Path(esp, VERSION).read_bytes())
            self.assertEqual(ver_obj["version"], "27.3.2")
            self.assertNotIn("format", ver_obj)
            self.assertNotIn("compressed_files", ver_obj)
            for rel, h in st2_snap.items():
                self.assertEqual(sha(os.path.join(esp, rel)), h)
            # Protected files untouched
            for p_rel in PROTECTED:
                self.assertEqual(sha(os.path.join(esp, p_rel)), sha(os.path.join(st1, p_rel)))

            # (2) Second consecutive gzip update v2 -> v3 at tight_free (old gzip kept during staging, .old deleted before write)
            esp_v3 = self.fresh_esp("gz-v3-" + kind, stage=esp)
            r3 = self.accepted(kind, cfg3, esp_v3, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_free)})
            self.assertIn("gzip 压缩备份", r3.stdout.decode())
            self.assertFalse(Path(esp_v3, PREV + ".old").exists())
            meta3 = json.loads(Path(esp_v3, PREV, META).read_bytes())
            self.assertEqual(meta3.get("format"), "gzip")
            self.assertEqual(meta3["previous_version"], "27.3.2")
            for rel, h in st3_snap.items():
                self.assertEqual(sha(os.path.join(esp_v3, rel)), h)
            # Cross-client rollback v3 -> v2 at tight free (just above kernel 10 MiB + 2 MiB margin)
            self.accepted(other, cfg3, esp_v3, "rollback", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(13 << 20)})
            for rel, h in st2_snap.items():
                self.assertEqual(sha(os.path.join(esp_v3, rel)), h)

            # Cross-client rollback v2 -> v1 at tight free (also rejects 10 MiB + 2 MiB - 1)
            rb_need = st1_sizes["EFI/UniXNU/Payloads/kernel.macho"] + (2 << 20)
            self.rejected(other, cfg2, esp, "累计峰值", "rollback", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(rb_need - 1)})
            self.accepted(other, cfg2, esp, "rollback", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(rb_need)})
            for rel, h in st1_snap.items():
                self.assertEqual(sha(os.path.join(esp, rel)), h)

            # (3) Stage/write boundary errors when even gzip does not fit
            esp_bd = self.fresh_esp("gz-bd-" + kind, stage=st1)
            gz_total = sum(c["size"] for c in comp.values())
            gz_reserve = 256 << 10
            stage_need = gz_total + gz_reserve + (2 << 20)
            write_need = step_peak_need
            self.rejected(kind, cfg2, esp_bd, "暂存", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(stage_need - 1)})
            # free >= stage_need but writeAvail = free - (gz_total + gz_reserve) < write_need
            tight_fail_write = gz_total + gz_reserve + write_need - 1
            self.assertGreaterEqual(tight_fail_write, stage_need)
            self.rejected(kind, cfg2, esp_bd, "gzip 压缩备份", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_fail_write)})
            # Exact passing boundary gz_total + gz_reserve + write_need
            esp_bd_ok = self.fresh_esp("gz-bd-ok-" + kind, stage=st1)
            self.accepted(kind, cfg2, esp_bd_ok, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(gz_total + gz_reserve + write_need)})
            self.assertEqual(json.loads(Path(esp_bd_ok, PREV, META).read_bytes())["format"], "gzip")

            # (3b) B1: Forward fits (14 MiB), post-write rollback does NOT (kernel 10->10, gpuaddon 2->8 -> rbReq 18 MiB)
            st_grow = self._make_tight_stage("gz-grow-" + kind, b"GG", "grow", k_size=10 << 20, g_size=8 << 20)
            rel_grow = self._pack(st_grow, "27.3.4", "gz-rel-grow-" + kind, mode="private-full")
            cfg_grow = self.config_for("gz-grow-" + kind, rel_grow)
            esp_b1 = self.fresh_esp("gz-b1-" + kind, stage=st1)
            self.rejected(kind, cfg_grow, esp_b1, "回退", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(17 << 20)})
            self.accepted(kind, cfg_grow, esp_b1, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(21 << 20)})
            self.accepted(other, cfg_grow, esp_b1, "rollback", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(12 << 20)})

            # (3c) M2: Disposable incomplete Payloads.prev.staging (no ota-backup.json) credited and cleaned
            # Run on esp_v2_m2 (already upgraded to v2 with valid ota-version.json + Payloads.prev, realistic crash).
            esp_m2 = self.fresh_esp("gz-m2-" + kind, stage=st1)
            self.accepted(kind, cfg2, esp_m2, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_free)})
            stag_inc = Path(esp_m2, PREV + ".staging")
            stag_inc.mkdir(parents=True, exist_ok=True)
            (stag_inc / "partial.gz").write_bytes(b"Z" * (6 << 20))
            self.accepted(kind, cfg3, esp_m2, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(gz_total + write_need - (4 << 20))})
            self.assertFalse(stag_inc.exists())
            self.assertEqual(json.loads(Path(esp_m2, PREV, META).read_bytes())["format"], "gzip")
            self.assertEqual(json.loads(Path(esp_m2, VERSION).read_bytes())["version"], "27.3.3")

            # (3d) M3: Large unixnu.toml.prev modeled as step 0 of forward peak
            big_toml_text = make_toml(xnu_args="data-persist=2 log-reserve=1024 owner-vg-vfs=1 build-tag=bt") + ("\n" + ("#" * 99 + "\n") * (50 * 1024))
            st_bt = self._make_tight_stage("gz-bt-" + kind, b"BT", "bt", k_size=10 << 20, g_size=2 << 20)
            Path(st_bt, "EFI/UniXNU/unixnu.toml").write_text(big_toml_text, encoding="utf-8")
            st_bt2 = self._make_tight_stage("gz-bt2-" + kind, b"B2", "b2", k_size=10 << 20, g_size=2 << 20)
            rel_bt2 = self._pack(st_bt2, "27.3.5", "gz-rel-bt2-" + kind, mode="private-full")
            cfg_bt2 = self.config_for("gz-bt2-" + kind, rel_bt2)
            esp_m3 = self.fresh_esp("gz-m3-" + kind, stage=st_bt)
            # Without TOML_PREV (~5 MiB), step 0 + kernel (10 MiB) + 4 MiB margin ≈ 19 MiB; gz backup ≈ 2 MiB -> 16.5 MiB must FAIL
            self.rejected(kind, cfg_bt2, esp_m3, "空间不足", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(int(16.5 * (1 << 20)))})

            # (3e) 0-byte THIRD_PARTY_LICENSES.txt gzip backup roundtrip
            esp_zlic = self.fresh_esp("gz-zlic-" + kind, stage=st1)
            Path(esp_zlic, LICENSE).write_bytes(b"")
            self.accepted(kind, cfg2, esp_zlic, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_free)})
            self.assertEqual(json.loads(Path(esp_zlic, PREV, META).read_bytes())["compressed_files"][LICENSE]["raw_size"], 0)
            self.accepted(other, cfg2, esp_zlic, "rollback", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(13 << 20)})
            self.assertEqual(Path(esp_zlic, LICENSE).read_bytes(), b"")

            # (4) Interrupted retry during writing with gzip backup (well below total + maxSingle + 4 MiB)
            esp_int = self.fresh_esp("gz-int-" + kind, stage=st1)
            ri = self.run_client(kind, cfg2, "update", esp=esp_int,
                                 env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_free), "UNIXNU_OTA_TEST_FAIL_AFTER": "2"})
            self.assertEqual(ri.returncode, 99, ri.stdout)
            self.assertEqual(json.loads(Path(esp_int, STATE).read_bytes())["phase"], "writing")
            self.assertEqual(json.loads(Path(esp_int, PREV, META).read_bytes())["format"], "gzip")
            # On interrupted retry, unixnu.toml.prev already exists (step 0 net growth = 0).
            retry_peak_need = step_peak_need - st1_sizes["EFI/UniXNU/unixnu.toml"]
            self.rejected(kind, cfg2, esp_int, "空间不足", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(retry_peak_need - 1)})
            self.accepted(kind, cfg2, esp_int, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(retry_peak_need)})
            self.assertEqual(json.loads(Path(esp_int, VERSION).read_bytes())["version"], "27.3.2")
            for rel, h in st2_snap.items():
                self.assertEqual(sha(os.path.join(esp_int, rel)), h)

            # (4b) Interrupted retry with leftover Payloads.prev.old reclaimed before writing
            esp_old = self.fresh_esp("gz-old-" + kind, stage=st1)
            ri2 = self.run_client(kind, cfg2, "update", esp=esp_old,
                                  env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_free), "UNIXNU_OTA_TEST_FAIL_AFTER": "2"})
            self.assertEqual(ri2.returncode, 99, ri2.stdout)
            old_dir = Path(esp_old, PREV + ".old")
            old_dir.mkdir(exist_ok=True)
            (old_dir / "leftover.bin").write_bytes(b"X" * (2 << 20))
            reclaim_free = retry_peak_need - (1 << 20)
            self.accepted(kind, cfg2, esp_old, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(reclaim_free)})
            self.assertFalse(old_dir.exists())
            for rel, h in st2_snap.items():
                self.assertEqual(sha(os.path.join(esp_old, rel)), h)

            # (4c) R2-B1 / R2-M2: Interrupted retry after step 1 (kernel 10->10 replaced, gpuaddon 2->8 NOT yet written)
            # must evaluate rollback against Payloads.prev (v1), NOT live ESP: forward = 14 MiB, rollback = 18.25 MiB!
            esp_r2b1 = self.fresh_esp("gz-r2b1-" + kind, stage=st1)
            ri_b1 = self.run_client(kind, cfg_grow, "update", esp=esp_r2b1,
                                    env={"UNIXNU_OTA_TEST_FREE_BYTES": str(21 << 20), "UNIXNU_OTA_TEST_FAIL_AFTER": "1"})
            self.assertEqual(ri_b1.returncode, 99, ri_b1.stdout)
            # 15 MiB exceeds forward need (14 MiB) and the old buggy live-ESP rollback calc (~10.25 MiB),
            # so rejecting at 15 MiB strictly proves Payloads.prev rollback admission works!
            self.rejected(kind, cfg_grow, esp_r2b1, "回退峰值", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(15 << 20)})
            self.accepted(kind, cfg_grow, esp_r2b1, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(19 << 20)})
            self.assertEqual(json.loads(Path(esp_r2b1, VERSION).read_bytes())["version"], "27.3.4")

            # (5) Dry-run rollback-first on a gzip backup materializes cleanly and leaves ESP untouched
            esp_dry = self.fresh_esp("gz-dry-" + kind, stage=st1)
            ri3 = self.run_client(kind, cfg2, "update", esp=esp_dry,
                                  env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_free), "UNIXNU_OTA_TEST_FAIL_AFTER": "2"})
            self.assertEqual(ri3.returncode, 99, ri3.stdout)
            snap_before = snapshot(esp_dry)
            self.accepted(other, cfg3, esp_dry, extra=["--dry-run"], env={"UNIXNU_OTA_TEST_FREE_BYTES": str(40 << 20)})
            self.assertEqual(snapshot(esp_dry), snap_before)
            # And when space is below uncompressed need during rollback-first, gzip fallback does NOT activate
            self.rejected(other, cfg3, esp_dry, "空间不足", extra=["--dry-run"], env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_free)})

            # (5b) B2 / R2-B2: Abandoned .ota-tmp file reclaimed ONLY after admission check (no double-count)
            esp_tmp = self.fresh_esp("gz-tmp-" + kind, stage=st1)
            ri4 = self.run_client(kind, cfg2, "update", esp=esp_tmp,
                                  env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_free), "UNIXNU_OTA_TEST_FAIL_AFTER": "2"})
            self.assertEqual(ri4.returncode, 99, ri4.stdout)
            tmp_file = Path(esp_tmp, "EFI/UniXNU/Payloads/kernel.macho.ota-tmp")
            tmp_file.write_bytes(b"T" * (8 << 20))
            # Reject when free + tmp < 12 MiB (and leave tmp_file untouched!)
            self.rejected(other, cfg2, esp_tmp, "累计峰值", "rollback", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(3 << 20)})
            self.assertTrue(tmp_file.exists())
            self.accepted(other, cfg2, esp_tmp, "rollback", env={"UNIXNU_OTA_TEST_FREE_BYTES": str(7 << 20)})
            self.assertFalse(tmp_file.exists())
            for rel, h in st1_snap.items():
                self.assertEqual(sha(os.path.join(esp_tmp, rel)), h)

            # (5c) M1: backup.reuse == PREV_STAGING_DIR credits reclaimable PREV_DIR (before & after_old)
            esp_reuse = self.fresh_esp("gz-reuse-" + kind, stage=st1)
            self.accepted(kind, cfg2, esp_reuse, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_free)})
            rr = self.run_client(kind, cfg3, "update", esp=esp_reuse,
                                 env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_free), "UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "after_staging"})
            self.assertEqual(rr.returncode, 98, rr.stdout)
            self.assertTrue(Path(esp_reuse, PREV + ".staging", META).is_file())
            self.accepted(other, cfg3, esp_reuse, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(13 << 20)})
            for rel, h in st3_snap.items():
                self.assertEqual(sha(os.path.join(esp_reuse, rel)), h)

            esp_old_win = self.fresh_esp("gz-oldwin-" + kind, stage=st1)
            self.accepted(kind, cfg2, esp_old_win, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_free)})
            rr_old = self.run_client(kind, cfg3, "update", esp=esp_old_win,
                                     env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_free), "UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "after_old"})
            self.assertEqual(rr_old.returncode, 98, rr_old.stdout)
            self.assertFalse(Path(esp_old_win, PREV).exists())
            self.assertTrue(Path(esp_old_win, PREV + ".old", META).is_file())
            self.accepted(other, cfg3, esp_old_win, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(13 << 20)})
            for rel, h in st3_snap.items():
                self.assertEqual(sha(os.path.join(esp_old_win, rel)), h)

            # (6) Tamper / fail-closed cases on gzip backups (tested on both clients)
            base_gz = self.fresh_esp("gz-tamper-base-" + kind, stage=st1)
            self.accepted(kind, cfg2, base_gz, env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_free)})

            def tamper(label, fn, reason):
                t = self.fresh_esp("gz-t-%s-%s" % (label, kind), stage=base_gz)
                fn(t)
                self.rejected(other, cfg2, t, reason, "rollback")

            def corrupt_gz(t):
                p = Path(t, PREV, "kernel.macho.gz")
                b = bytearray(p.read_bytes())
                b[len(b) // 2] ^= 0xFF
                p.write_bytes(bytes(b))

            def mut_meta(t, fn):
                mp = Path(t, PREV, META)
                m = json.loads(mp.read_bytes())
                fn(m, t)
                mp.write_text(json.dumps(m))

            def corrupt_gz_stream(t):
                p = Path(t, PREV, "kernel.macho.crypto-hmac.json.gz")
                b = bytearray(p.read_bytes())
                b[len(b) // 2] ^= 0xFF
                data = bytes(b)
                p.write_bytes(data)
                mut_meta(t, lambda m, _: m["compressed_files"]["EFI/UniXNU/Payloads/kernel.macho.crypto-hmac.json"].update(
                    sha256=hashlib.sha256(data).hexdigest(), size=len(data)))

            tamper("corrupt", corrupt_gz, "校验失败")
            tamper("corrupt-stream", corrupt_gz_stream, "解压失败")
            tamper("badsha", lambda t: mut_meta(t, lambda m, _: m["compressed_files"]["EFI/UniXNU/Payloads/kernel.macho"].update(sha256="0" * 64)), "校验失败")
            tamper("badsize", lambda t: mut_meta(t, lambda m, _: m["compressed_files"]["EFI/UniXNU/Payloads/kernel.macho"].update(size=1234)), "校验失败")
            tamper("badraw-big", lambda t: mut_meta(t, lambda m, _: m["compressed_files"]["EFI/UniXNU/Payloads/kernel.macho"].update(raw_size=st1_sizes["EFI/UniXNU/Payloads/kernel.macho"] + 1)), "大小不匹配")
            tamper("missing-key", lambda t: mut_meta(t, lambda m, _: m["compressed_files"].pop("EFI/UniXNU/Payloads/kernel.macho.adt")), "不一致")
            tamper("extra-key", lambda t: mut_meta(t, lambda m, _: m["compressed_files"].__setitem__(LICENSE, {"path": "THIRD_PARTY_LICENSES.txt.gz", "sha256": "0" * 64, "size": 20, "raw_size": 0})), "不一致")
            tamper("stray-raw", lambda t: Path(t, PREV, "kernel.macho").write_bytes(b"stray"), "未压缩文件")
            tamper("stray-null-gz", lambda t: Path(t, PREV, "THIRD_PARTY_LICENSES.txt.gz").write_bytes(b"stray"), "存在 THIRD_PARTY_LICENSES.txt.gz")
            tamper("bad-fmt", lambda t: mut_meta(t, lambda m, _: m.update(format="zstd")), "不支持的备份格式")
            tamper("no-fmt-with-comp", lambda t: mut_meta(t, lambda m, _: m.pop("format")), "缺少 format=gzip")
            tamper("raw-fmt-with-comp", lambda t: mut_meta(t, lambda m, _: m.update(format="raw")), "format=raw")
            tamper("schema-v1-gz", lambda t: mut_meta(t, lambda m, _: m.update(schema_version=1)), "schema_version=2")
            tamper("missing-lic-key", lambda t: mut_meta(t, lambda m, _: m["files"].pop(LICENSE)), "完整受管文件键集合")
            tamper("bad-comp-path", lambda t: mut_meta(t, lambda m, _: m["compressed_files"]["EFI/UniXNU/Payloads/kernel.macho.adt"].update(path="../evil.gz")), "非法")
            tamper("raw-stray-gz", lambda t: (mut_meta(t, lambda m, _: (m.pop("format"), m.pop("compressed_files"))), Path(t, PREV, "kernel.macho.gz").write_bytes(b"stray")), "压缩文件")

            def trailing_nul_gz(t):
                rel = "EFI/UniXNU/Payloads/kernel.macho.crypto-hmac.json"
                gzp = Path(t, PREV, "kernel.macho.crypto-hmac.json.gz")
                data = gzp.read_bytes() + b"\x00\x00\x00\x00"
                gzp.write_bytes(data)
                mut_meta(t, lambda m, _: m["compressed_files"][rel].update(sha256=hashlib.sha256(data).hexdigest(), size=len(data)))

            def bzip2_disguise(t):
                import bz2
                rel = "EFI/UniXNU/Payloads/kernel.macho.crypto-hmac.json"
                raw = Path(st1, rel).read_bytes()
                data = bz2.compress(raw)
                gzp = Path(t, PREV, "kernel.macho.crypto-hmac.json.gz")
                gzp.write_bytes(data)
                mut_meta(t, lambda m, _: m["compressed_files"][rel].update(sha256=hashlib.sha256(data).hexdigest(), size=len(data)))

            tamper("trailing-nul", trailing_nul_gz, "压缩备份")
            tamper("bzip2-disguise", bzip2_disguise, "gzip")

            # (6b) M7: backup_sha256 mismatch in writing state rejected
            esp_m7 = self.fresh_esp("gz-m7-" + kind, stage=st1)
            ri_m7 = self.run_client(kind, cfg2, "update", esp=esp_m7,
                                    env={"UNIXNU_OTA_TEST_FREE_BYTES": str(tight_free), "UNIXNU_OTA_TEST_FAIL_AFTER": "2"})
            self.assertEqual(ri_m7.returncode, 99, ri_m7.stdout)
            st_obj = json.loads(Path(esp_m7, STATE).read_bytes())
            self.assertEqual(st_obj.get("backup_sha256"), sha(str(Path(esp_m7, PREV, META))))
            st_obj["backup_sha256"] = "f" * 64
            Path(esp_m7, STATE).write_text(json.dumps(st_obj))
            self.rejected(other, cfg2, esp_m7, "SHA-256", "rollback")
            self.rejected(other, cfg2, esp_m7, "SHA-256", extra=["--dry-run"])

            def gzip_bomb(t):
                # Valid .gz decompresses to 4096 bytes while declared raw_size is 1024 (with matching sha256/size)
                payload = b"A" * 4096
                gz_bytes = gzip.compress(payload, compresslevel=6, mtime=0)
                rel = "EFI/UniXNU/Payloads/kernel.macho.crypto-hmac.json"
                gzp = Path(t, PREV, "kernel.macho.crypto-hmac.json.gz")
                gzp.write_bytes(gz_bytes)
                mut_meta(t, lambda m, _: (
                    m["files"].__setitem__(rel, hashlib.sha256(payload).hexdigest()),
                    m["compressed_files"][rel].update(
                        sha256=hashlib.sha256(gz_bytes).hexdigest(),
                        size=len(gz_bytes),
                        raw_size=1024,
                    ),
                ))

            tamper("bomb", gzip_bomb, "大小上限")

    def test_26_version_epoch_and_base_os(self):
        base_os = "macOS 27.3 (26C5035r)"
        st_legacy = self._make_tight_stage("ep-legacy", b"L5", "leg2735", k_size=2 << 20, g_size=1 << 20)
        st_001 = self._make_tight_stage("ep-001", b"E1", "ep001", k_size=2 << 20, g_size=1 << 20)
        st_002 = self._make_tight_stage("ep-002", b"E2", "ep002", k_size=2 << 20, g_size=1 << 20)
        st_003 = self._make_tight_stage("ep-003", b"E3", "ep003", k_size=2 << 20, g_size=1 << 20)
        st_leg6 = self._make_tight_stage("ep-leg6", b"L6", "leg2736", k_size=2 << 20, g_size=1 << 20)

        rel_leg5 = self._pack(st_legacy, "27.3.5", "ep-rel-leg5")
        rel_001 = self._pack(st_001, "0.0.1", "ep-rel-001",
                             extra_args=["--version-epoch", "1", "--base-os", base_os])
        rel_001_ep2_only = self._pack(st_001, "0.0.1", "ep-rel-001-ep2-only",
                                      extra_args=["--version-epoch", "2", "--base-os", base_os])
        rel_001_os_only = self._pack(st_001, "0.0.1", "ep-rel-001-os-only",
                                     extra_args=["--version-epoch", "1", "--base-os", "macOS 27.3.1 (26D0001a)"])
        rel_001_nfc = self._pack(st_001, "0.0.1", "ep-rel-001-nfc",
                                 extra_args=["--version-epoch", "1", "--base-os", "Caf\u00e9 27.3"])
        rel_001_nfd = self._pack(st_001, "0.0.1", "ep-rel-001-nfd",
                                 extra_args=["--version-epoch", "1", "--base-os", "Cafe\u0301 27.3"])
        rel_002 = self._pack(st_002, "0.0.2", "ep-rel-002",
                             extra_args=["--version-epoch", "1", "--base-os", base_os])
        rel_003 = self._pack(st_003, "0.0.3", "ep-rel-003",
                             extra_args=["--version-epoch", "1", "--base-os", base_os])
        rel_leg6 = self._pack(st_leg6, "27.3.6", "ep-rel-leg6")

        # Verify publisher emitted fields only when requested, and rejects invalid inputs
        m_leg5 = json.loads(Path(rel_leg5, "manifest.json").read_bytes())
        self.assertNotIn("version_epoch", m_leg5)
        self.assertNotIn("base_os", m_leg5)
        m_001 = json.loads(Path(rel_001, "manifest.json").read_bytes())
        self.assertEqual(m_001["version_epoch"], 1)
        self.assertEqual(m_001["base_os"], base_os)
        self.assertEqual(m_001["tag"], "ota-v0.0.1")
        self.assertEqual(run([PY, PUB, "verify", "--dir", rel_001, "--pubkey", self.pub]).returncode, 0)
        for bad_args in [
            ["--version-epoch", "-1"],
            ["--version-epoch", str((1 << 63))],
            ["--base-os", " bad "],
            ["--base-os", "macOS\u200b"],
            ["--base-os", "macOS\u008527"],
            ["--base-os", "macOS\u202e27"],
        ]:
            br = run([PY, PUB, "pack", "--stage", st_001, "--version", "0.0.1",
                      "--out", os.path.join(self.tmp, "ep-badp-" + hashlib.sha256(" ".join(bad_args).encode()).hexdigest()[:8]),
                      "--privkey", self.priv] + bad_args)
            self.assertNotEqual(br.returncode, 0, bad_args)

        # Verify ota-publish.py verify rejects malformed version_epoch / base_os (incl. >Int64.max and lone surrogate)
        for v_idx, (bf, bv) in enumerate([
            ("version_epoch", 1 << 63), ("version_epoch", True), ("version_epoch", -1),
            ("base_os", "macOS\u200b"), ("base_os", "macOS\u008527"), ("base_os", "\ud800"),
        ]):
            vdir = os.path.join(self.tmp, f"ep-badpubv-{v_idx}")
            shutil.rmtree(vdir, ignore_errors=True)
            shutil.copytree(rel_001, vdir)
            bm = json.loads(Path(vdir, "manifest.json").read_bytes())
            bm[bf] = bv
            mb = (json.dumps(bm, indent=2, ensure_ascii=True, sort_keys=True) + "\n").encode("ascii")
            Path(vdir, "manifest.json").write_bytes(mb)
            sig_r = subprocess.run(
                ["ssh-keygen", "-Y", "sign", "-f", self.priv, "-n", "unixnu-ota", "-"],
                input=mb, capture_output=True, check=True,
            )
            Path(vdir, "manifest.json.sig").write_bytes(sig_r.stdout)
            self.assertNotEqual(run([PY, PUB, "verify", "--dir", vdir, "--pubkey", self.pub]).returncode, 0, (bf, bv))

        cfg_leg5 = self.config_for("ep-leg5", rel_leg5)
        cfg_001 = self.config_for("ep-001", rel_001)
        cfg_001_ep2_only = self.config_for("ep-001-ep2-only", rel_001_ep2_only)
        cfg_001_os_only = self.config_for("ep-001-os-only", rel_001_os_only)
        cfg_001_nfc = self.config_for("ep-001-nfc", rel_001_nfc)
        cfg_001_nfd = self.config_for("ep-001-nfd", rel_001_nfd)
        cfg_002 = self.config_for("ep-002", rel_002)
        cfg_003 = self.config_for("ep-003", rel_003)
        cfg_leg6 = self.config_for("ep-leg6", rel_leg6)

        for kind, other in zip(CLIENTS, reversed(CLIENTS)):
            esp = self.fresh_esp("ep-esp-" + kind, stage=st_legacy)
            # Install legacy 27.3.5 (no version_epoch -> epoch 0)
            self.accepted(kind, cfg_leg5, esp)
            v_leg = json.loads(Path(esp, VERSION).read_bytes())
            self.assertNotIn("version_epoch", v_leg)
            self.assertNotIn("base_os", v_leg)

            # Check sees 0.0.1 (epoch 1) as NEWER than 27.3.5 (epoch 0)
            rc = self.run_client(kind, cfg_001, "check", esp=esp, extra=["--json"])
            self.assertEqual(rc.returncode, 10, rc.stdout)
            cj = json.loads(rc.stdout.decode().strip().splitlines()[-1])
            self.assertTrue(cj["update_available"])
            self.assertEqual(cj["latest"], "0.0.1")
            self.assertEqual(cj["latest_epoch"], 1)
            self.assertEqual(cj["latest_base_os"], base_os)
            self.assertEqual(cj["installed"], "27.3.5")
            self.assertEqual(cj["installed_epoch"], 0)
            self.assertIsNone(cj["installed_base_os"])

            # Upgrade 27.3.5 (epoch 0) -> 0.0.1 (epoch 1)
            self.accepted(kind, cfg_001, esp)
            v001 = json.loads(Path(esp, VERSION).read_bytes())
            self.assertEqual(v001["version"], "0.0.1")
            self.assertEqual(v001["version_epoch"], 1)
            self.assertEqual(v001["base_os"], base_os)
            st001 = json.loads(Path(esp, STATE).read_bytes())
            self.assertEqual(st001.get("target_epoch"), 1)

            # Blocker regression: stripping/downgrading version_epoch in ota-version.json MUST fail state consistency
            esp_tamper = self.fresh_esp("ep-tamper-" + kind, stage=esp)
            v_stripped = dict(v001)
            v_stripped.pop("version_epoch", None)
            Path(esp_tamper, VERSION).write_text(json.dumps(v_stripped))
            self.rejected(other, cfg_leg6, esp_tamper, "不一致")
            v_zero = dict(v001)
            v_zero["version_epoch"] = 0
            Path(esp_tamper, VERSION).write_text(json.dumps(v_zero))
            self.rejected(other, cfg_leg6, esp_tamper, "不一致")
            # m1: tampering or malformed target_epoch directly in ota-state.json MUST fail
            Path(esp_tamper, VERSION).write_text(json.dumps(v001))
            for st_idx, st_mut in enumerate([None, 0, 2, -1, True, "1", 1 << 63]):
                st_bad = dict(st001)
                if st_mut is None:
                    st_bad.pop("target_epoch", None)
                else:
                    st_bad["target_epoch"] = st_mut
                Path(esp_tamper, STATE).write_text(json.dumps(st_bad))
                exp_msg = "不一致" if st_mut in (None, 0, 2) else "target_epoch"
                self.rejected(other, cfg_leg6, esp_tamper, exp_msg)

            # Same version + epoch -> up to date (check rc=0)
            rc_same = self.run_client(other, cfg_001, "check", esp=esp, extra=["--json"])
            self.assertEqual(rc_same.returncode, 0, rc_same.stdout)
            self.assertFalse(json.loads(rc_same.stdout.decode().strip().splitlines()[-1])["update_available"])

            # M1 / m2 regression: epoch-only bump AND forced base_os-only change MUST each persist independently
            esp_ep2 = self.fresh_esp("ep-same-ep-only-" + kind, stage=esp)
            self.accepted(other, cfg_001_ep2_only, esp_ep2)
            v_ep2 = json.loads(Path(esp_ep2, VERSION).read_bytes())
            self.assertEqual((v_ep2["version_epoch"], v_ep2["base_os"]), (2, base_os))
            self.assertEqual(json.loads(Path(esp_ep2, STATE).read_bytes())["target_epoch"], 2)
            self.assertEqual(self.run_client(kind, cfg_001_ep2_only, "check", esp=esp_ep2, extra=["--json"]).returncode, 0)

            esp_os = self.fresh_esp("ep-same-os-only-" + kind, stage=esp)
            self.accepted(other, cfg_001_os_only, esp_os, extra=["--force"])
            v_os = json.loads(Path(esp_os, VERSION).read_bytes())
            self.assertEqual((v_os["version_epoch"], v_os["base_os"]), (1, "macOS 27.3.1 (26D0001a)"))

            # m3: NFC vs NFD base_os must both be treated as unequal on --force
            esp_uni = self.fresh_esp("ep-uni-" + kind, stage=esp)
            self.accepted(kind, cfg_001_nfc, esp_uni, extra=["--force"])
            self.assertEqual(json.loads(Path(esp_uni, VERSION).read_bytes())["base_os"], "Caf\u00e9 27.3")
            self.accepted(other, cfg_001_nfd, esp_uni, extra=["--force"])
            self.assertEqual(json.loads(Path(esp_uni, VERSION).read_bytes())["base_os"], "Cafe\u0301 27.3")

            # Legacy 27.3.6 (epoch 0) < 0.0.1 (epoch 1) -> downgrade rejected
            self.rejected(other, cfg_leg6, esp, "低于已安装版本")
            rc_old = self.run_client(other, cfg_leg6, "check", esp=esp, extra=["--json"])
            self.assertEqual(rc_old.returncode, 0, rc_old.stdout)
            self.assertFalse(json.loads(rc_old.stdout.decode().strip().splitlines()[-1])["update_available"])

            # Upgrade 0.0.1 -> 0.0.2 (both epoch 1), then cross-client rollback restores 0.0.1 WITH epoch/base_os AND state target_epoch=1
            self.accepted(other, cfg_002, esp)
            v002 = json.loads(Path(esp, VERSION).read_bytes())
            self.assertEqual((v002["version"], v002["version_epoch"], v002["base_os"]), ("0.0.2", 1, base_os))
            self.assertEqual(json.loads(Path(esp, STATE).read_bytes()).get("target_epoch"), 1)
            self.accepted(kind, cfg_002, esp, "rollback")
            v_rb = json.loads(Path(esp, VERSION).read_bytes())
            self.assertEqual(v_rb, v001)
            st_rb = json.loads(Path(esp, STATE).read_bytes())
            self.assertEqual((st_rb["phase"], st_rb["target_version"], st_rb.get("target_epoch")), ("rolled_back", "0.0.1", 1))
            self.assertEqual(st_rb.get("backup_sha256"), sha(str(Path(esp, PREV, META))))
            # B1 regression: stripping version_epoch AFTER non-factory rollback MUST still fail consistency
            esp_rb_tamp = self.fresh_esp("ep-rb-tamp-" + kind, stage=esp)
            v_rb_strip = dict(v_rb)
            v_rb_strip.pop("version_epoch", None)
            Path(esp_rb_tamp, VERSION).write_text(json.dumps(v_rb_strip))
            self.rejected(other, cfg_leg6, esp_rb_tamp, "不一致")
            # Tampering retained backup's version_epoch while in rolled_back MUST fail consistency (no downgrade to epoch 0)
            esp_rb_bktamp = self.fresh_esp("ep-rb-bktamp-" + kind, stage=esp)
            bk_p = Path(esp_rb_bktamp, PREV, META)
            bk_d = json.loads(bk_p.read_bytes())
            bk_d["previous_version_file"].pop("version_epoch", None)
            bk_p.write_text(json.dumps(bk_d))
            self.rejected(other, cfg_002, esp_rb_bktamp, "回退备份身份不一致")
            # Forward update AFTER non-factory rollback MUST NOT be wedged by old backup metadata
            esp_rb_fwd = self.fresh_esp("ep-rb-fwd-" + kind, stage=esp)
            self.accepted(other, cfg_002, esp_rb_fwd)
            self.assertEqual(json.loads(Path(esp_rb_fwd, VERSION).read_bytes())["version"], "0.0.2")
            self.assertEqual(json.loads(Path(esp_rb_fwd, STATE).read_bytes())["target_epoch"], 1)
            # Two-generation rolled_back (.prev + .old) interrupted at before_staging MUST retry cleanly
            esp_rb_2g = self.fresh_esp("ep-rb-2g-" + kind, stage=st_legacy)
            self.accepted(kind, cfg_leg5, esp_rb_2g)
            self.accepted(kind, cfg_001, esp_rb_2g)
            self.accepted(kind, cfg_002, esp_rb_2g)
            # Snapshot 0.0.1 backup as .prev.old alongside 0.0.2's .prev after rollback
            esp_rb_2g_old = self.fresh_esp("ep-rb-2g-old-" + kind, stage=st_legacy)
            self.accepted(kind, cfg_leg5, esp_rb_2g_old)
            self.accepted(kind, cfg_001, esp_rb_2g_old)
            self.accepted(kind, cfg_002, esp_rb_2g, "rollback")
            shutil.copytree(Path(esp_rb_2g_old, PREV), Path(esp_rb_2g, PREV + ".old"))
            r_bs = self.run_client(other, cfg_003, "update", esp=esp_rb_2g, env={"UNIXNU_OTA_TEST_FAIL_BACKUP_SWAP": "before_staging"})
            self.assertEqual(r_bs.returncode, 98, r_bs.stdout)
            self.accepted(kind, cfg_003, esp_rb_2g)
            self.assertEqual(json.loads(Path(esp_rb_2g, VERSION).read_bytes())["version"], "0.0.3")
            self.assertEqual(json.loads(Path(esp_rb_2g, STATE).read_bytes())["target_epoch"], 1)

            # Rollback-first dry-run uses previous_version_file epoch=1 even when live ota-version.json was modified to epoch 0
            esp_int = self.fresh_esp("ep-int-" + kind, stage=st_legacy)
            self.accepted(kind, cfg_leg5, esp_int)
            self.accepted(kind, cfg_001, esp_int)
            rf = self.run_client(kind, cfg_002, "update", esp=esp_int, env={"UNIXNU_OTA_TEST_FAIL_AFTER": "2"})
            self.assertEqual(rf.returncode, 99, rf.stdout)
            v_live_zero = dict(v001)
            v_live_zero.pop("version_epoch", None)
            Path(esp_int, VERSION).write_text(json.dumps(v_live_zero))
            self.rejected(other, cfg_leg6, esp_int, "低于已安装版本", extra=["--dry-run"])
            self.accepted(other, cfg_002, esp_int, extra=["--dry-run"])
            # Non-dry-run needRollbackFirst recovery directly to 0.0.3 MUST succeed across rolled_back phase
            esp_int_rec = self.fresh_esp("ep-int-rec-" + kind, stage=esp_int)
            Path(esp_int_rec, VERSION).write_text(json.dumps(v001))
            self.accepted(other, cfg_003, esp_int_rec)
            self.assertEqual(json.loads(Path(esp_int_rec, VERSION).read_bytes())["version"], "0.0.3")
            self.assertEqual(json.loads(Path(esp_int_rec, STATE).read_bytes())["target_epoch"], 1)

            # Corrupt version_epoch / base_os in previous_version_file of backup rejected
            meta_p = Path(esp_int, PREV, META)
            meta_orig = json.loads(meta_p.read_bytes())
            for b_idx, (bf, bv) in enumerate([("version_epoch", None), ("version_epoch", 1 << 63), ("base_os", "macOS\u200b"), ("manifest_sha256", "bad")]):
                meta_bad = json.loads(json.dumps(meta_orig))
                meta_bad["previous_version_file"][bf] = bv
                meta_p.write_text(json.dumps(meta_bad))
                self.rejected(other, cfg_002, esp_int, bf, "rollback")
            # Missing manifest_sha256 on epoch>0 backup must also fail during preflight without entering rolling_back
            meta_noms = json.loads(json.dumps(meta_orig))
            meta_noms["previous_version_file"].pop("manifest_sha256", None)
            meta_p.write_text(json.dumps(meta_noms))
            self.rejected(other, cfg_002, esp_int, "manifest_sha256", "rollback")
            meta_p.write_text(json.dumps(meta_orig))

            # Corrupt version_epoch / base_os in ota-version.json rejected
            for idx, (bad_field, bad_val) in enumerate([
                ("version_epoch", -1), ("version_epoch", True), ("version_epoch", 1.5),
                ("version_epoch", "1"), ("version_epoch", 1 << 63), ("version_epoch", None),
                ("base_os", ""), ("base_os", " macOS "), ("base_os", "macOS\u200b"),
                ("base_os", "macOS\u008527"), ("base_os", "macOS\u202e27"),
                ("base_os", "a\nb"), ("base_os", "x" * 65),
            ]):
                esp_bad = self.fresh_esp(f"ep-bad-{kind}-{idx}", stage=st_001)
                bad_ver = dict(v001)
                bad_ver[bad_field] = bad_val
                Path(esp_bad, VERSION).write_text(json.dumps(bad_ver))
                self.rejected(kind, cfg_002, esp_bad, bad_field)

            # Corrupt version_epoch / base_os in signed manifest rejected (incl. >Int64.max and lone surrogate)
            for idx, (bad_field, bad_val) in enumerate([
                ("version_epoch", "1"), ("version_epoch", True), ("version_epoch", -2),
                ("version_epoch", 1.0), ("version_epoch", 1 << 63), ("version_epoch", None),
                ("base_os", ""), ("base_os", "bad\x00os"), ("base_os", "macOS\u200b"),
                ("base_os", "macOS\u008527"), ("base_os", "macOS\u202e27"),
                ("base_os", "\ud800"), ("base_os", "x" * 65),
            ]):
                bad_dir = os.path.join(self.tmp, f"ep-badm-{kind}-{idx}")
                shutil.rmtree(bad_dir, ignore_errors=True)
                shutil.copytree(rel_001, bad_dir)
                bm = json.loads(Path(bad_dir, "manifest.json").read_bytes())
                bm[bad_field] = bad_val
                mb = (json.dumps(bm, indent=2, ensure_ascii=True, sort_keys=True) + "\n").encode("ascii")
                Path(bad_dir, "manifest.json").write_bytes(mb)
                sig_r = subprocess.run(
                    ["ssh-keygen", "-Y", "sign", "-f", self.priv, "-n", "unixnu-ota", "-"],
                    input=mb, capture_output=True, check=True,
                )
                Path(bad_dir, "manifest.json.sig").write_bytes(sig_r.stdout)
                expect_err = "不是有效 JSON" if (kind == "swift" and bad_val == "\ud800") else bad_field
                self.rejected(kind, self.config_for(f"ep-bm-{kind}-{idx}", bad_dir), esp, expect_err, "check")

            # Rollback from 0.0.1 -> legacy 27.3.5 restores legacy ota-version.json (no epoch/base_os)
            esp_lrb = self.fresh_esp("ep-lrb-" + kind, stage=st_legacy)
            self.accepted(kind, cfg_leg5, esp_lrb)
            v_leg_lrb = json.loads(Path(esp_lrb, VERSION).read_bytes())
            self.accepted(kind, cfg_001, esp_lrb)
            self.accepted(other, cfg_001, esp_lrb, "rollback")
            v_lrb = json.loads(Path(esp_lrb, VERSION).read_bytes())
            self.assertEqual(v_lrb, v_leg_lrb)


    # =========================================================================
    # OTA-01 residual hardening: confirm-menu exemption, data-persist 0 -> >0, verify semantics
    # =========================================================================
    def test_11_ota01_residual_hardening(self):
        # (A) A complete confirm menu whose confirm_args contain NO data-reset is still an ordinary
        # XNU entry for layout and initrd seed checks (publisher pack + all clients).
        layout_cases = [
            ("persist", "data-persist=1 log-reserve=1024", None),
            ("reserve", "data-persist=2 log-reserve=512", None),
            ("ufs", "data-persist=2 log-reserve=1024 ufs-part=userdata", None),
            ("seed", "data-persist=2 log-reserve=1024", "Payloads/seed-alt.dbrdisk"),
        ]
        for label, alt_args, initrd in layout_cases:
            bad_toml = make_toml() + make_confirm_no_reset_entry("alt-" + label, alt_args, initrd=initrd)
            stage = self._make_stage(self.tmp, "r3-confirm-" + label, tag=b"R3", toml_text=bad_toml)
            out_dir = os.path.join(self.tmp, "r3-pub-confirm-" + label)
            rp = run([PY, PUB, "pack", "--stage", stage, "--version", "27.3.11", "--out", out_dir,
                      "--privkey", self.priv, "--mode", "private-full"])
            self.assertNotEqual(rp.returncode, 0, "publisher accepted confirm-without-data-reset entry (%s)" % label)
            expect_reason = "initrd seed" if label == "seed" else "布局"
            self.assertIn(expect_reason, rp.stdout.decode(), (label, rp.stdout))
            wr = self.mutate_signed_release("r3-wr-confirm-" + label, self.rel_v2_priv,
                                            toml_bytes=bad_toml.encode("utf-8"))
            srv = StaticServer(wr)
            try:
                cfg = self.write_cfg("r3-cfg-confirm-" + label, {"base_url": srv.url})
                for kind in ("python", "swift"):
                    esp = self.fresh_esp("r3-esp-confirm-%s-%s" % (label, kind), with_existing_backup=True)
                    before = snapshot(esp)
                    r = self.run_client(kind, cfg, "update", esp=esp)
                    self.assertNotEqual(r.returncode, 0, "%s accepted confirm-without-data-reset entry (%s):\n%s"
                                        % (kind, label, r.stdout.decode()))
                    self.assertIn(expect_reason, r.stdout.decode(), (kind, label, r.stdout))
                    self.assertEqual(before, snapshot(esp), "%s modified ESP on %s" % (kind, label))
            finally:
                srv.stop()

        # (B) Current ordinary data-persist=0 must reject a new ordinary entry with data-persist>0
        # (0 -> 2), while 0 -> 0 remains allowed.
        zero_cur = make_toml(xnu_args="data-persist=0 log-reserve=1024")
        for label, new_args, should_ok in [
            ("zero_to_two", "data-persist=2 log-reserve=1024", False),
            ("zero_to_zero", "data-persist=0 log-reserve=1024", True),
        ]:
            wr = self.mutate_signed_release("r3-wr-" + label, self.rel_v2_priv,
                                            toml_bytes=make_toml(xnu_args=new_args).encode("utf-8"))
            srv = StaticServer(wr)
            try:
                cfg = self.write_cfg("r3-cfg-" + label, {"base_url": srv.url})
                for kind in ("python", "swift"):
                    esp = self.fresh_esp("r3-esp-%s-%s" % (label, kind))
                    with open(os.path.join(esp, "EFI/UniXNU/unixnu.toml"), "w", encoding="utf-8") as f:
                        f.write(zero_cur)
                    r = self.run_client(kind, cfg, "update", esp=esp, extra=["--dry-run"])
                    if should_ok:
                        self.assertEqual(r.returncode, 0, "%s rejected valid data-persist 0->0:\n%s"
                                         % (kind, r.stdout.decode()))
                    else:
                        self.assertNotEqual(r.returncode, 0, "%s accepted ordinary data-persist 0->2" % kind)
            finally:
                srv.stop()

        # (C) publisher verify must reject a correctly signed release whose TOML violates the
        # semantic rules, while still accepting a valid release.
        good_v = run([PY, PUB, "verify", "--dir", self.rel_v2_priv, "--pubkey", self.pub])
        self.assertEqual(good_v.returncode, 0, good_v.stdout.decode())
        verify_cases = [
            ("reset_in_normal_args", make_toml(xnu_args="data-persist=2 data-reset=2 log-reserve=1024")),
            ("confirm_no_reset_layout",
             make_toml() + make_confirm_no_reset_entry("alt-verify", "data-persist=2 log-reserve=512")),
        ]
        for label, bad_toml in verify_cases:
            wr = self.mutate_signed_release("r3-wr-verify-" + label, self.rel_v2_priv,
                                            toml_bytes=bad_toml.encode("utf-8"))
            rv = run([PY, PUB, "verify", "--dir", wr, "--pubkey", self.pub])
            out = rv.stdout.decode()
            self.assertNotEqual(rv.returncode, 0, "verify accepted signed bad TOML (%s):\n%s" % (label, out))
            self.assertIn("[OK] manifest.json Ed25519 签名", out, label)
            self.assertIn("unixnu.toml", out, label)

        # A signed archive with the TOML member removed must also fail semantic verification.
        wr_missing = self.mutate_signed_release("r3-wr-verify-missing-toml", self.rel_v2_priv,
                                                drop_member="EFI/UniXNU/unixnu.toml")
        rv_missing = run([PY, PUB, "verify", "--dir", wr_missing, "--pubkey", self.pub])
        self.assertNotEqual(rv_missing.returncode, 0, "verify accepted a signed archive without unixnu.toml")

        # (D) Legal confirm install/reset entries (confirm_args carry data-reset) remain accepted,
        # even when their install layout differs from the default xnu entry.
        legal_toml = make_toml(install_args="data-persist=1 log-reserve=512",
                               confirm_args='["data-reset=1", "data-reset=2"]')
        legal_stage = self._make_stage(self.tmp, "r3-legal-install", tag=b"R3", toml_text=legal_toml)
        legal_rel = self._pack(legal_stage, "27.3.12", "r3-rel-legal")
        legal_zero_toml = make_toml(xnu_args="data-persist=0 log-reserve=1024",
                                    install_args="data-persist=1 log-reserve=512",
                                    confirm_args='["data-reset=1", "data-reset=2"]')
        legal_zero_stage = self._make_stage(self.tmp, "r3-legal-install-zero", tag=b"R3", toml_text=legal_zero_toml)
        legal_zero_rel = self._pack(legal_zero_stage, "27.3.13", "r3-rel-legal-zero")
        rv_legal = run([PY, PUB, "verify", "--dir", legal_rel, "--pubkey", self.pub])
        self.assertEqual(rv_legal.returncode, 0, rv_legal.stdout.decode())
        srv = StaticServer(legal_rel)
        srv_zero = StaticServer(legal_zero_rel)
        try:
            cfg = self.write_cfg("r3-cfg-legal-install", {"base_url": srv.url})
            cfg_zero = self.write_cfg("r3-cfg-legal-install-zero", {"base_url": srv_zero.url})
            for kind in ("python", "swift"):
                esp = self.fresh_esp("r3-esp-legal-install-" + kind)
                r = self.run_client(kind, cfg, "update", esp=esp, extra=["--dry-run"])
                self.assertEqual(r.returncode, 0, "%s rejected legal data-reset install entry:\n%s"
                                 % (kind, r.stdout.decode()))
                esp0 = self.fresh_esp("r3-esp-legal-install-zero-" + kind)
                with open(os.path.join(esp0, "EFI/UniXNU/unixnu.toml"), "w", encoding="utf-8") as f:
                    f.write(make_toml(xnu_args="data-persist=0 log-reserve=1024"))
                r0 = self.run_client(kind, cfg_zero, "update", esp=esp0, extra=["--dry-run"])
                self.assertEqual(r0.returncode, 0, "%s rejected legal data-reset install entry from data-persist=0:\n%s"
                                 % (kind, r0.stdout.decode()))
        finally:
            srv.stop()
            srv_zero.stop()


class Ota01ResidualPythonTests(unittest.TestCase):
    """Python-only OTA-01 residual checks that run on Linux/WSL without building the Swift app.

    Run with: python3 tests/test_ota_acceptance.py Ota01ResidualPythonTests
    """

    @classmethod
    def setUpClass(cls):
        import importlib.util

        def load(name, path):
            spec = importlib.util.spec_from_file_location(name, path)
            mod = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(mod)
            return mod

        cls.client = load("unixnu_ota_ota01_residual", PY_CLI)
        cls.pub = load("ota_publish_ota01_residual", PUB)

    def test_confirm_menu_without_data_reset_keeps_layout_checks(self):
        current = make_toml().encode("utf-8")
        for label, alt_args in [
            ("persist", "data-persist=1 log-reserve=1024"),
            ("reserve", "data-persist=2 log-reserve=512"),
            ("ufs", "data-persist=2 log-reserve=1024 ufs-part=userdata"),
        ]:
            bad = (make_toml() + make_confirm_no_reset_entry("alt-" + label, alt_args)).encode("utf-8")
            cerrs, _ = self.client.validate_unixnu_toml(bad)
            self.assertTrue(cerrs, label)
            perrs, _ = self.pub.validate_unixnu_toml(bad)
            self.assertTrue(perrs, label)
            with self.assertRaises(self.client.OtaError, msg=label):
                self.client.check_data_store_compat(current, bad)

        # initrd seed consistency must also include confirm entries without data-reset.
        seed_bad = (make_toml() + make_confirm_no_reset_entry(
            "alt-seed", "data-persist=2 log-reserve=1024", initrd="Payloads/seed-alt.dbrdisk")).encode("utf-8")
        for mod in (self.client, self.pub):
            errs, _ = mod.validate_unixnu_toml(seed_bad)
            self.assertTrue(any("initrd seed" in e for e in errs), errs)

    def test_zero_persist_cannot_enable_ordinary_persist(self):
        zero = make_toml(xnu_args="data-persist=0 log-reserve=1024").encode("utf-8")
        two = make_toml(xnu_args="data-persist=2 log-reserve=1024").encode("utf-8")
        with self.assertRaises(self.client.OtaError):
            self.client.check_data_store_compat(zero, two)
        # 0 -> 0 stays allowed (the install entry's data-reset confirm_args are exempt).
        self.client.check_data_store_compat(zero, zero)

    def test_data_reset_confirm_install_entry_still_allowed(self):
        legal = make_toml(install_args="data-persist=1 log-reserve=512",
                          confirm_args='["data-reset=1", "data-reset=2"]').encode("utf-8")
        for mod in (self.client, self.pub):
            errs, _ = mod.validate_unixnu_toml(legal)
            self.assertEqual(errs, [])
        self.client.check_data_store_compat(make_toml().encode("utf-8"), legal)
        zero_cur = make_toml(xnu_args="data-persist=0 log-reserve=1024").encode("utf-8")
        zero_legal = make_toml(xnu_args="data-persist=0 log-reserve=1024",
                               install_args="data-persist=1 log-reserve=512",
                               confirm_args='["data-reset=1", "data-reset=2"]').encode("utf-8")
        self.client.check_data_store_compat(zero_cur, zero_legal)

    def test_publisher_verify_rejects_signed_bad_toml(self):
        if not os.path.exists("/usr/bin/ssh-keygen"):
            self.skipTest("/usr/bin/ssh-keygen not available")
        tmp = tempfile.mkdtemp(prefix="ota01-verify-")
        self.addCleanup(shutil.rmtree, tmp, True)
        key = os.path.join(tmp, "ota_ed25519")
        subprocess.run(["/usr/bin/ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-C", "test", "-f", key],
                       check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        pub = Path(key + ".pub").read_text()
        Path(tmp, "ota_ed25519.pub").write_text(pub + "\n")

        def signed_release(toml_bytes):
            tar_path = os.path.join(tmp, "ota-test.tar.gz")
            with tarfile.open(tar_path, "w:gz") as tf:
                ti = tarfile.TarInfo("EFI/UniXNU/unixnu.toml")
                ti.size = len(toml_bytes)
                ti.mode = 0o644
                tf.addfile(ti, io.BytesIO(toml_bytes))
            manifest = {"tarball": {"filename": "ota-test.tar.gz", "sha256": sha(tar_path)}}
            mb = json.dumps(manifest, sort_keys=True).encode("utf-8")
            Path(tmp, "manifest.json").write_bytes(mb)
            Path(tmp, "manifest.json.sig").write_bytes(self.pub.ssh_sign(key, mb))

        signed_release(make_toml().encode("utf-8"))
        self.assertEqual(self.pub.main(["verify", "--dir", tmp]), 0)

        signed_release(make_toml(xnu_args="data-persist=2 data-reset=2 log-reserve=1024").encode("utf-8"))
        self.assertNotEqual(self.pub.main(["verify", "--dir", tmp]), 0)

        signed_release((make_toml() + make_confirm_no_reset_entry(
            "alt", "data-persist=2 log-reserve=512")).encode("utf-8"))
        self.assertNotEqual(self.pub.main(["verify", "--dir", tmp]), 0)


if __name__ == "__main__":
    unittest.main(verbosity=2)
