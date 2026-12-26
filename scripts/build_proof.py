#!/usr/bin/env python3
"""Isolated Full Rebuild Orchestrator (Empty Build Tree -> PureMathlibMertensLower).

Runs all 15 stages (Preflight, Zeta, Analytic Core, Middle Plan/Lanes, Middle Zeros,
Middle FFT/Cert, Left Narrow Zeros, Left Coverage Zeros, Left Prep + Right Band256,
Left Bands 0-4 + Band1Bridge, and Global Assembly -> PureMathlibMertensLower)
into an isolated relative build tree using ONLY repository inputs and prebuilt Mathlib.

Environment configuration (all optional except Mathlib LEAN_PATH):
  MERTENS_DATA_DIR           Unpacked Release data directory (default: ./data)
  MERTENS_WORK_DIR           Working/output directory (default: ./work)
  MERTENS_BUILD_DIR          Build artifact tree (default: ./work/build)
  MERTENS_LEAN_BIN           Path to lean 4.36.0 binary (default: `which lean`)
  MERTENS_PYTHON_BIN         Path to Python 3 binary (stdlib only; default: current python)
  MERTENS_MATHLIB_LEAN_PATH  Colon-separated prebuilt Mathlib/dependency lib dirs
                             (if unset, auto-resolved from MERTENS_MATHLIB_DIR via `lake env`)
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import datetime
import fcntl
import hashlib
import importlib.util
import json
import os
import pathlib
import re
import resource
import shutil
from struct import Struct
import subprocess
import sys
import threading
import time
from fractions import Fraction
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
DATA_DIR = pathlib.Path(os.environ.get("MERTENS_DATA_DIR", str(REPO_ROOT / "data"))).resolve()
WORK_DIR = pathlib.Path(os.environ.get("MERTENS_WORK_DIR", str(REPO_ROOT / "work"))).resolve()
BUILD_DIR_DEFAULT = pathlib.Path(os.environ.get("MERTENS_BUILD_DIR", str(WORK_DIR / "build"))).resolve()
L = pathlib.Path(os.environ.get("MERTENS_LEAN_BIN") or shutil.which("lean") or "lean")
PY = pathlib.Path(os.environ.get("MERTENS_PYTHON_BIN") or sys.executable)
RUN_ID = os.environ.get("MERTENS_RUN_ID", "mertens-build")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

IMPORT_RE = re.compile(r"^(?P<prefix>(?:(?:public|private|meta) )*)import (?:all )?(?P<name>[\w.]+)[^\n]*$", re.M)
SIMPLE_IMPORT_RE = re.compile(r"^(?:(?:public|private|meta|all) )*import (?:all )?([\w.]+)", re.M)

INPUTS = REPO_ROOT / "inputs"
IN_RUNS = INPUTS / "runs"
IN_P = IN_RUNS / "mertens-full-grid-20261130"
IN_UPSTREAM = INPUTS / "upstream-lean"
IN_RIGHT = INPUTS / "right-static"
IN_AUDIT = INPUTS / "audit"


def utc_now() -> str:
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def _zip_strict(*iterables):
    seqs = [s if hasattr(s, "__len__") else list(s) for s in iterables]
    if len({len(s) for s in seqs}) > 1:
        raise ValueError("zip() argument length mismatch")
    return zip(*seqs)


def read_boot_id() -> str:
    try:
        return pathlib.Path("/proc/sys/kernel/random/boot_id").read_text().strip()
    except OSError:
        return ""


def sha256_file(path: pathlib.Path) -> str | None:
    if not path.is_file():
        return None
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def write_json_atomic(path: pathlib.Path, obj: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(obj, indent=2) + "\n")
    tmp.replace(path)


def read_cgroup_dir() -> pathlib.Path | None:
    try:
        for line in pathlib.Path("/proc/self/cgroup").read_text().splitlines():
            if line.startswith("0::"):
                return pathlib.Path("/sys/fs/cgroup") / line[3:].strip().lstrip("/")
    except OSError:
        pass
    return None


def read_kv(path: pathlib.Path | None) -> dict[str, int]:
    if path is None or not path.is_file():
        return {}
    out = {}
    for line in path.read_text().splitlines():
        parts = line.split()
        if len(parts) == 2 and parts[1].isdigit():
            out[parts[0]] = int(parts[1])
    return out


def read_int(path: pathlib.Path | None) -> int | None:
    if path is None or not path.is_file():
        return None
    s = path.read_text().strip()
    return int(s) if s.isdigit() else None


def read_vfs(path: pathlib.Path) -> dict[str, int]:
    probe = path
    while not probe.exists() and probe != probe.parent:
        probe = probe.parent
    st = os.statvfs(probe)
    return {
        "total_bytes": st.f_blocks * st.f_frsize,
        "avail_bytes": st.f_bavail * st.f_frsize,
        "used_bytes": (st.f_blocks - st.f_bfree) * st.f_frsize,
        "files_avail": st.f_favail,
        "files_used": st.f_files - st.f_ffree,
    }


def ensure_nofile() -> None:
    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        if soft < 65536:
            resource.setrlimit(resource.RLIMIT_NOFILE, (min(65536, hard), hard))
    except (ValueError, OSError):
        pass


def check_axioms_ok(text: str, expected_thms: set[str] | None = None) -> tuple[bool, str]:
    if re.search(r"\berror(?:\(|:)|\bsorryAx\b|declaration uses `sorry`", text):
        return False, "error or sorryAx in Lean output"
    found = re.findall(
        r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
        text,
    )
    for thm, ax_str in found:
        axs = {a.strip() for a in ax_str.split(",") if a.strip()} if ax_str else set()
        bad = axs - ALLOWED_AXIOMS
        if bad:
            return False, f"forbidden axioms on {thm}: {sorted(bad)}"
    if expected_thms is not None:
        got = {t for t, _ in found}
        if not expected_thms.issubset(got):
            return False, f"missing expected axiom lines: expected={sorted(expected_thms)} got={sorted(got)}"
    return True, ""


class D2Context:
    def __init__(self, build_root: pathlib.Path, d2_dir: pathlib.Path, mode: str, dry_run: bool = False):
        self.build_root = build_root.resolve()
        self.d2_dir = d2_dir.resolve()
        self.mode = mode
        self.dry_run = dry_run
        self.receipts_dir = self.d2_dir / "receipts"
        self.logs_dir = self.d2_dir / "logs"
        self.state_dir = WORK_DIR / "state"
        for d in (self.receipts_dir, self.logs_dir, self.state_dir):
            d.mkdir(parents=True, exist_ok=True)
        self.retries_log = self.d2_dir / "retries.jsonl"
        self.cleanup_log = self.d2_dir / "cleanup_manifest.jsonl"
        self.progress_path = self.state_dir / "progress.json"
        self.cg_dir = read_cgroup_dir()
        self.lock = threading.Lock()
        self.stage_retries = 0

        # Load static input manifest (relative SHA-256 list) and prebuilt Mathlib LEAN_PATH
        manifest_path = REPO_ROOT / "inputs_manifest.sha256"
        self.input_manifest: list[tuple[str, str]] = []
        if manifest_path.is_file():
            for line in manifest_path.read_text().splitlines():
                line = line.strip()
                if line and not line.startswith("#"):
                    digest, rel = line.split(None, 1)
                    self.input_manifest.append((digest, rel.strip()))
        self.kept_mathlib = self._resolve_mathlib_dirs()
        self.stripped_lake_lp = ":".join(self.kept_mathlib)
        self.lean_path_bin = f"{L.parent}:{PY.parent}:{os.environ.get('PATH', '/usr/bin:/bin')}"

    @staticmethod
    def _resolve_mathlib_dirs() -> list[str]:
        raw = os.environ.get("MERTENS_MATHLIB_LEAN_PATH", "").strip()
        if not raw:
            mdir = os.environ.get("MERTENS_MATHLIB_DIR", "").strip()
            if mdir:
                lake_cand = L.parent / "lake"
                lake_cmd = str(lake_cand) if lake_cand.is_file() else "lake"
                res = subprocess.run(
                    [lake_cmd, "env", "printenv", "LEAN_PATH"],
                    cwd=mdir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                )
                if res.returncode == 0 and res.stdout.strip():
                    raw = res.stdout.strip()
        if not raw:
            raise RuntimeError(
                "Prebuilt Mathlib LEAN_PATH not configured. Set MERTENS_MATHLIB_LEAN_PATH "
                "(colon-separated Mathlib lib/lean directories) or MERTENS_MATHLIB_DIR "
                "(a Lake workspace with prebuilt Mathlib rev fc4f59e5)."
            )
        dirs = [d for d in raw.split(":") if d and pathlib.Path(d).is_dir() and "/packages/Cli/" not in d]
        if not dirs:
            raise RuntimeError(f"No valid directories found in MERTENS_MATHLIB_LEAN_PATH={raw!r}")
        return dirs

    def make_clean_env(self, extra_lp: list[str]) -> dict[str, str]:
        lp = ":".join([*extra_lp, self.stripped_lake_lp])
        env = dict(os.environ)
        env["LEAN_PATH"] = lp
        env["PATH"] = self.lean_path_bin
        env["LEAN_BIN"] = str(L)
        return env

    def update_progress(self, stage_id: str, substep: str, last_item: str, done: int, total: int, last_error: str = "") -> None:
        if self.dry_run:
            return
        with self.lock:
            write_json_atomic(self.progress_path, {
                "run_id": RUN_ID,
                "updated_utc": utc_now(),
                "stage_id": stage_id,
                "substep": substep,
                "last_completed_item": last_item,
                "items_done": done,
                "items_total": total,
                "items_remaining": max(0, total - done),
                "last_error": last_error,
            })

    def log_retry(self, stage_id: str, module: str, attempt: int, rc: int, out_tail: str) -> None:
        with self.lock:
            self.stage_retries += 1
            with self.retries_log.open("a") as f:
                f.write(json.dumps({
                    "utc": utc_now(),
                    "run_id": RUN_ID,
                    "stage_id": stage_id,
                    "module": module,
                    "attempt": attempt,
                    "exit_code": rc,
                    "stdout_tail": out_tail[-800:],
                }) + "\n")

    def log_cleanup(self, stage_id: str, module: str, removed: list[dict[str, Any]], kept_olean: dict[str, Any]) -> None:
        with self.lock:
            with self.cleanup_log.open("a") as f:
                f.write(json.dumps({
                    "utc": utc_now(),
                    "stage_id": stage_id,
                    "module": module,
                    "kept_public_olean": kept_olean,
                    "removed_regenerable_sidecars": removed,
                }) + "\n")

    def compile_lean(
        self,
        stage_id: str,
        mod_name: str,
        src_path: pathlib.Path,
        out_olean: pathlib.Path,
        log_path: pathlib.Path,
        root_dir: pathlib.Path,
        env: dict[str, str],
        *,
        setup_path: pathlib.Path | None = None,
        extra_flags: list[str] | None = None,
        expected_thms: set[str] | None = None,
        cwd: pathlib.Path | None = None,
        max_retries: int = 5,
        skip_if_valid: bool = False,
        strace_path: pathlib.Path | None = None,
    ) -> dict[str, Any]:
        out_olean.parent.mkdir(parents=True, exist_ok=True)
        log_path.parent.mkdir(parents=True, exist_ok=True)

        if skip_if_valid and out_olean.is_file() and log_path.is_file():
            txt = log_path.read_text(errors="replace")
            ok, _ = check_axioms_ok(txt, expected_thms)
            if ok:
                return {"module": mod_name, "skipped": True, "attempts": 0, "olean_sha256": sha256_file(out_olean)}

        cmd = [str(L), "-j1"]
        if extra_flags:
            cmd.extend(extra_flags)
        if setup_path is not None:
            cmd.append(f"--setup={setup_path}")
        cmd.extend([f"--root={root_dir}", "-o", str(out_olean), str(src_path)])

        run_cwd = cwd or root_dir
        last_out = ""
        prev_out: str | None = None
        last_rc = -1
        for attempt in range(1, max_retries + 1):
            # Remove any stale/partial outputs for this module before compiling
            for suf in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig", ".ilean"):
                p = pathlib.Path(str(out_olean)[:-6] + suf)
                p.unlink(missing_ok=True)
            actual_cmd = cmd
            if strace_path is not None:
                actual_cmd = ["strace", "-f", "-e", "trace=openat", "-o", str(strace_path), "--", *cmd]
            res = subprocess.run(
                actual_cmd, cwd=str(run_cwd), env=env,
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            last_rc = res.returncode
            last_out = res.stdout
            if last_rc == 0 and out_olean.is_file():
                ok, reason = check_axioms_ok(last_out, expected_thms)
                if ok:
                    log_path.write_text(last_out)
                    return {
                        "module": mod_name,
                        "skipped": False,
                        "attempts": attempt,
                        "olean_bytes": out_olean.stat().st_size,
                        "olean_sha256": sha256_file(out_olean),
                    }
                # Axiom/error failure is real (not transient SIGSEGV) — fail immediately!
                log_path.write_text(last_out)
                raise RuntimeError(f"[{stage_id}] {mod_name} failed verification ({reason}):\n{last_out[-1500:]}")

            # Transient Lean 4.36 crash (SIGSEGV/signal/empty stdout/INTERNAL PANIC) or
            # transient single-bit-flip kernel error under sustained all-core load:
            # clean all partial outputs and retry! Deterministic non-crash failures
            # that repeat identically on consecutive attempts abort immediately.
            self.log_retry(stage_id, mod_name, attempt, last_rc, last_out)
            is_crash = (
                last_rc < 0
                or last_rc >= 128
                or not last_out.strip()
                or "INTERNAL PANIC" in last_out
            )
            is_transient_noncrash = (
                (not is_crash)
                and (attempt < min(3, max_retries))
                and (prev_out is None or last_out != prev_out)
            )
            if (not is_crash and not is_transient_noncrash) or attempt == max_retries:
                log_path.write_text(last_out)
                raise RuntimeError(f"[{stage_id}] {mod_name} failed after {attempt} attempt(s) (rc={last_rc}):\n{last_out[-2000:]}")
            prev_out = last_out
            time.sleep(0.5 * attempt)

        raise RuntimeError(f"[{stage_id}] {mod_name} unreachable retry exhaustion")

    def stream_cleanup_shard(self, stage_id: str, lib_dir: pathlib.Path, mod_name: str) -> tuple[int, int]:
        """Record exact pre-delete size & SHA-256 of shard sidecars, then delete them (keeping public .olean)."""
        pub = lib_dir / f"{mod_name}.olean"
        pub_bytes = pub.stat().st_size if pub.is_file() else 0
        kept_info = {"path": str(pub), "bytes": pub_bytes, "sha256": sha256_file(pub)}
        total_gen = pub_bytes
        removed = []
        for suf in (".olean.private", ".olean.server", ".ir", ".ir.sig"):
            p = lib_dir / f"{mod_name}{suf}"
            if p.is_file():
                sz = p.stat().st_size
                total_gen += sz
                removed.append({"suffix": suf, "bytes": sz, "sha256": sha256_file(p)})
                p.unlink()
        self.log_cleanup(stage_id, mod_name, removed, kept_info)
        return total_gen, pub_bytes

    def run_stage(self, stage_id: str, workers: int, fn, verify_outputs: list[pathlib.Path]) -> dict[str, Any]:
        rcp_path = self.receipts_dir / f"{stage_id}.json"
        if self.mode == "resume" and rcp_path.is_file():
            old = json.loads(rcp_path.read_text())
            if old.get("status") == "ok" and all(p.exists() for p in verify_outputs):
                # Verify recorded output hashes match on disk!
                hashes_ok = True
                for oh in old.get("output_hashes", []):
                    p = pathlib.Path(oh["path"])
                    if p.is_file() and sha256_file(p) != oh["sha256"]:
                        hashes_ok = False
                if hashes_ok:
                    print(f"[D2 RESUME] Skipping verified completed stage {stage_id}", flush=True)
                    return old

        print(f"\n==================== [D2] START {stage_id} (workers={workers}) ====================", flush=True)
        self.stage_retries = 0
        t0_utc = utc_now()
        m0 = time.monotonic()
        cpu0 = read_kv(self.cg_dir / "cpu.stat") if self.cg_dir else {}
        vfs0 = read_vfs(self.build_root)

        # Background sampler for stage-local sampled memory lower bound
        stop_evt = threading.Event()
        peak_cur = 0
        peak_anon = 0
        peak_file = 0

        def _samp():
            nonlocal peak_cur, peak_anon, peak_file
            while not stop_evt.is_set():
                if self.cg_dir:
                    mc = read_int(self.cg_dir / "memory.current") or 0
                    if mc > peak_cur:
                        peak_cur = mc
                    ms = read_kv(self.cg_dir / "memory.stat")
                    if ms.get("anon", 0) > peak_anon:
                        peak_anon = ms["anon"]
                    if ms.get("file", 0) > peak_file:
                        peak_file = ms["file"]
                stop_evt.wait(2.0)

        t_mon = threading.Thread(target=_samp, daemon=True)
        t_mon.start()
        try:
            detail = fn()
            status = "ok"
            err = ""
        except Exception as exc:
            status = "failed"
            err = f"{type(exc).__name__}: {exc}"
            detail = {}
            self.update_progress(stage_id, "FAILED", "", 0, 1, last_error=err[:500])
            fail_wall = time.monotonic() - m0
            fail_cpu1 = read_kv(self.cg_dir / "cpu.stat") if self.cg_dir else {}
            fail_ts = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")
            write_json_atomic(self.receipts_dir / f"failed_{stage_id}_{fail_ts}.json", {
                "run_id": RUN_ID,
                "stage_id": stage_id,
                "status": "failed",
                "workers": workers,
                "started_utc": t0_utc,
                "finished_utc": utc_now(),
                "wall_s": round(fail_wall, 3),
                "cg_cpu_usage_s": round((fail_cpu1.get("usage_usec", 0) - cpu0.get("usage_usec", 0)) / 1e6, 6) if (cpu0 and fail_cpu1) else None,
                "stage_sampled_mem_peak_lower_bound_bytes": peak_cur,
                "parent_cg_cumulative_memory_peak_bytes": read_int(self.cg_dir / "memory.peak") if self.cg_dir else None,
                "retries": self.stage_retries,
                "error": err[:1500],
            })
            raise
        finally:
            stop_evt.set()
            t_mon.join(timeout=3.0)

        wall_s = time.monotonic() - m0
        cpu1 = read_kv(self.cg_dir / "cpu.stat") if self.cg_dir else {}
        vfs1 = read_vfs(self.build_root)
        cg_mem_peak_cum = read_int(self.cg_dir / "memory.peak") if self.cg_dir else None
        cg_swap_peak_cum = read_int(self.cg_dir / "memory.swap.peak") if self.cg_dir else None

        cpu_s = round((cpu1.get("usage_usec", 0) - cpu0.get("usage_usec", 0)) / 1e6, 6) if (cpu0 and cpu1) else None
        user_s = round((cpu1.get("user_usec", 0) - cpu0.get("user_usec", 0)) / 1e6, 6) if (cpu0 and cpu1) else None
        sys_s = round((cpu1.get("system_usec", 0) - cpu0.get("system_usec", 0)) / 1e6, 6) if (cpu0 and cpu1) else None

        out_hashes = []
        for p in verify_outputs:
            assert p.exists(), f"[{stage_id}] Required output missing after stage: {p}"
            if p.is_file():
                out_hashes.append({"path": str(p), "bytes": p.stat().st_size, "sha256": sha256_file(p)})

        rec = {
            "run_id": RUN_ID,
            "stage_id": stage_id,
            "status": status,
            "workers": workers,
            "lean_threads": 1,
            "started_utc": t0_utc,
            "finished_utc": utc_now(),
            "wall_s": round(wall_s, 3),
            "cg_cpu_usage_s": cpu_s,
            "cg_cpu_user_s": user_s,
            "cg_cpu_sys_s": sys_s,
            "stage_sampled_mem_peak_lower_bound_bytes": peak_cur,
            "stage_sampled_anon_peak_lower_bound_bytes": peak_anon,
            "stage_sampled_file_peak_lower_bound_bytes": peak_file,
            "parent_cg_cumulative_memory_peak_bytes": cg_mem_peak_cum,
            "parent_cg_cumulative_swap_peak_bytes": cg_swap_peak_cum,
            "vfs_used_delta_bytes": vfs1["used_bytes"] - vfs0["used_bytes"],
            "vfs_avail_after_bytes": vfs1["avail_bytes"],
            "vfs_files_avail_after": vfs1["files_avail"],
            "retries": self.stage_retries,
            "output_hashes": out_hashes,
            "detail": detail,
            "error": err,
        }
        write_json_atomic(rcp_path, rec)
        print(
            f"==================== [D2] DONE {stage_id}: wall={wall_s:.1f}s "
            f"cpu={cpu_s or 0:.1f}s sampled_mem_lb={peak_cur/(1024**3):.2f}GiB "
            f"cum_peak={(cg_mem_peak_cum or 0)/(1024**3):.2f}GiB retries={self.stage_retries} ====================",
            flush=True,
        )
        return rec


# ---------------------------------------------------------------------------
# Stage implementations (100% isolated; reading ONLY from REPO_ROOT/inputs)
# ---------------------------------------------------------------------------
def stage_s01_preflight(ctx: D2Context) -> dict[str, Any]:
    ctx.update_progress("S01_preflight", "verifying_inputs", "", 0, len(ctx.input_manifest))
    checked = 0
    for expected_sha, rel_path in ctx.input_manifest:
        fp = REPO_ROOT / rel_path
        assert fp.is_file(), f"Missing input file: {fp}"
        h = sha256_file(fp)
        assert h == expected_sha, f"Input SHA mismatch for {fp}: expected {expected_sha} got {h}"
        checked += 1

    if ctx.mode == "fresh":
        if ctx.build_root.exists():
            existing = list(ctx.build_root.rglob("*"))
            assert len(existing) == 0, f"Fresh build root {ctx.build_root} is NOT empty ({len(existing)} items)!"
        ctx.build_root.mkdir(parents=True, exist_ok=True)
    else:
        ctx.build_root.mkdir(parents=True, exist_ok=True)

    # Write stripped lake_lean_path.txt strictly inside build_root/left-cert/
    lc_dir = ctx.build_root / "left-cert"
    lc_dir.mkdir(parents=True, exist_ok=True)
    (lc_dir / "lake_lean_path.txt").write_text(ctx.stripped_lake_lp + "\n")
    ctx.update_progress("S01_preflight", "done", "lake_lean_path.txt", checked, checked)
    return {"whitelisted_inputs_verified": checked, "start_level": "P", "kept_mathlib_dirs": len(ctx.kept_mathlib)}


def stage_s02_zeta(ctx: D2Context, jobs: int = 16) -> dict[str, Any]:
    buthe = IN_RUNS / "mertens-buthe-20261129"
    zeta_src = buthe / "zeta-1e4"
    pnt_src = buthe / "PrimeNumberTheoremAnd"
    arch_src = buthe / "LeanArchitect"
    out = ctx.build_root / "zeta-replay-436"
    logs = ctx.build_root / "zeta-logs"
    out.mkdir(parents=True, exist_ok=True)
    logs.mkdir(parents=True, exist_ok=True)

    env = ctx.make_clean_env([str(out)])
    sources: dict[str, tuple[pathlib.Path, pathlib.Path]] = {}
    imports: dict[str, set[str]] = {}

    def discover(mod: str) -> bool:
        if mod in imports:
            return True
        rel = pathlib.Path(*mod.split(".")).with_suffix(".lean")
        root = next((rt for rt in (zeta_src, pnt_src, arch_src) if (rt / rel).is_file()), None)
        if root is None:
            return False
        fp = root / rel
        sources[mod] = (root, fp)
        imports[mod] = {d for d in SIMPLE_IMPORT_RE.findall(fp.read_text()) if discover(d)}
        return True

    for req in ("Zeta.Zeros.BuildCerts", "Zeta.Zeros.BuildCertsRS"):
        assert discover(req), f"Missing source for {req}"

    done: set[str] = set()
    total = len(imports)
    ctx.update_progress("S02_zeta", "compiling", "", 0, total)

    def build_one(mod: str) -> str:
        root, src = sources[mod]
        tgt = out / pathlib.Path(*mod.split(".")).with_suffix(".olean")
        log = logs / pathlib.Path(*mod.split(".")).with_suffix(".log")
        ctx.compile_lean("S02_zeta", mod, src, tgt, log, root, env, skip_if_valid=(ctx.mode == "resume"))
        return mod

    while len(done) < total:
        ready = sorted(m for m, deps in imports.items() if m not in done and deps <= done)
        assert ready, f"Cyclic Zeta deps: {set(imports) - done}"
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for mod in pool.map(build_one, ready):
                done.add(mod)
                ctx.update_progress("S02_zeta", "compiling", mod, len(done), total)

    return {"modules_compiled": len(done)}


def load_py_module(name: str, path: pathlib.Path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def stage_s03_analytic_core(ctx: D2Context, jobs: int = 16) -> dict[str, Any]:
    sys.path.insert(0, str(IN_P / "remote"))
    sys.path.insert(0, str(IN_P / "zeros"))
    sys.path.insert(0, str(IN_P / "left-cert"))
    sys.path.insert(0, str(IN_P / "fft"))
    ra = load_py_module("d2_replay_analytic", IN_P / "remote/replay-analytic.py")
    zstream = load_py_module("d2_zstream", IN_P / "zeros/stream.py")
    glg = load_py_module("d2_glg", IN_P / "left-cert/gen_left_geometry.py")

    zeta_out = ctx.build_root / "zeta-replay-436"
    an_dir = ctx.build_root / "analytic"
    for sub in ("src", "lib", "logs", "gen_src"):
        (an_dir / sub).mkdir(parents=True, exist_ok=True)

    # 1. Common zero-support modules (MertensZeroReplay, MertensZeroRS non-module + BracketError module)
    common_lib = ctx.build_root / "zeros/000001/lib"
    common_src = ctx.build_root / "zeros/000001/src"
    common_log = ctx.build_root / "zeros/000001/logs"
    for d in (common_lib, common_src, common_log):
        d.mkdir(parents=True, exist_ok=True)
    c_env = ctx.make_clean_env([str(common_lib), str(zeta_out)])
    for cm in ("MertensZeroReplay", "MertensZeroRS"):
        src_p = IN_RUNS / "mertens-kernel-20261130/zeros" / f"{cm}.lean"
        ctx.compile_lean(
            "S03_analytic_core", cm, src_p, common_lib / f"{cm}.olean", common_log / f"{cm}.log",
            src_p.parent, c_env, extra_flags=["-DmaxRecDepth=20000", "-DmaxHeartbeats=5000000"],
            skip_if_valid=(ctx.mode == "resume"),
        )
    be_src = common_src / "BracketError.lean"
    be_src.write_text(zstream.module_source((IN_RUNS / "mertens-adaptive-20261130/zeros/BracketError.lean").read_text()))
    single_map: dict[str, list[list[str]]] = {}
    for d_scan in (common_lib, zeta_out):
        for ol in d_scan.rglob("*.olean"):
            if not ol.with_suffix(".olean.private").exists():
                m = ".".join(ol.relative_to(d_scan).with_suffix("").parts)
                single_map[m] = [[str(ol)]]
    be_setup = common_src / "BracketError.setup.json"
    be_setup.write_text(json.dumps({"name": "BracketError", "isModule": True, "importArts": single_map, "plugins": [], "dynlibs": [], "options": {}}))
    ctx.compile_lean(
        "S03_analytic_core", "BracketError", be_src, common_lib / "BracketError.olean", common_log / "BracketError.log",
        common_src, c_env, setup_path=be_setup, extra_flags=["-DmaxRecDepth=20000", "-DmaxHeartbeats=5000000"],
        skip_if_valid=(ctx.mode == "resume"),
    )

    # 2. Regenerate LeftGeometry.lean from scratch strictly inside an_dir/gen_src/
    gen_src = an_dir / "gen_src"
    geom_lean = f"""module
public import FastFFT
@[expose] public section
namespace MertensFullGrid.LeftCert

open MertensFullGrid.Fast

set_option maxRecDepth 200000 in
def leftGeom10 : Geometry := {glg.make_geom_expr(10)}

set_option maxRecDepth 200000 in
def leftGeom11 : Geometry := {glg.make_geom_expr(11)}

end MertensFullGrid.LeftCert
"""
    (gen_src / "LeftGeometry.lean").write_text(geom_lean)
    shutil.copy2(IN_P / "left-cert/LeftGeometryProof.lean", gen_src / "LeftGeometryProof.lean")

    # 3. Collect ALL static sources strictly from INPUTS (plus gen_src)
    source_roots = [
        gen_src,
        IN_P / "left-cert",
        IN_P / "minimal-rh-audit/src",
        IN_P / "fft",
        IN_P / "margins",
        IN_P / "left",
        IN_P / "zeros",
        IN_RUNS / "mertens-adaptive-20261130/fft",
        IN_RUNS / "mertens-adaptive-20261130/inputs",
        IN_RUNS / "mertens-adaptive-20261130/zeros",
        IN_RUNS / "mertens-adaptive-20261130/left",
        IN_RUNS / "mertens-kernel-20261130/phases",
        IN_RUNS / "mertens-kernel-20261130/zeros",
        IN_RUNS / "mertens-theta-followup-20261130/fourier",
        IN_RUNS / "mertens-buthe-20261129",
    ]
    sources: dict[str, pathlib.Path] = {}
    for rt in reversed(source_roots):
        if rt.is_dir():
            for p in rt.glob("*.lean"):
                if not p.name.startswith("._"):
                    sources[p.stem] = p
    formal = IN_RUNS / "mertens-theta-followup-20261130/formal"

    targets = [
        "Conjectures.Goldbach.RHFourWheelMertensLower",
        "Conjectures.Goldbach.ZetaZeroCountExplicit",
        "MertensPhase",
        "CoeffIngress",
        "CertifiedBudget",
        "FastFFTBridge",
        "CoeffProof",
        "CoeffFiniteSum",
        "CoeffBucket",
        "CoeffBasics",
        "LeftGeometry",
        "LeftGeometryProof",
        "LeftBandAssemble",
        "LeftBandBridge",
        "LeftBucketFast",
        "LeftCoeffBasics",
        "LeftCoeffBucket",
        "LeftCoeffFast",
        "LeftCoeffProof",
        "LeftFFTBridge",
        "LeftHornerCheck",
        "LeftLinkBasics",
        "LeftMassCurv",
        "LeftRowCheck",
        "LeftScreenCoverage",
        "LeftTiltPair",
        "LeftZeroDrift",
        "TiltedDirectTail",
        "ScreenEuler",
        "ScreenAmplitude",
        "ScreenAmplitudePhase",
        "ScreenPhaseDrift",
        "ScreenPoisson",
        "ScreenHorner",
        "ScreenGrid",
    ]

    dag: dict[str, set[str]] = {}
    mod_src: dict[str, pathlib.Path] = {}

    def find_source(mod: str) -> pathlib.Path | None:
        if mod in single_map or mod == "BracketError":
            return None
        rel = pathlib.Path(*mod.split(".")).with_suffix(".lean")
        if mod.startswith("Conjectures."):
            for rt in (formal, IN_UPSTREAM):
                if (rt / rel).is_file():
                    return rt / rel
        return sources.get(mod)

    def discover(mod: str) -> bool:
        if mod in dag:
            return True
        src = find_source(mod)
        if src is None:
            return False
        mod_src[mod] = src
        deps = {m["name"] for m in IMPORT_RE.finditer(src.read_text())}
        dag[mod] = {d for d in deps if discover(d)}
        return True

    for t in targets:
        assert discover(t), f"Could not resolve analytic target {t} from staged INPUTS!"

    env = ctx.make_clean_env([str(an_dir / "lib"), str(common_lib), str(zeta_out)])
    done: set[str] = set()
    total = len(dag)
    ctx.update_progress("S03_analytic_core", "compiling", "", 0, total)

    def compile_one(mod: str) -> str:
        src = mod_src[mod]
        rel = pathlib.Path(*mod.split("."))
        staged = an_dir / "src" / rel.with_suffix(".lean")
        tgt = an_dir / "lib" / rel.with_suffix(".olean")
        log = an_dir / "logs" / rel.with_suffix(".log")
        staged.parent.mkdir(parents=True, exist_ok=True)
        staged.write_text(ra.module_text(mod, src.read_text()))
        setup = staged.with_suffix(".setup.json")
        setup.write_text(json.dumps({"name": mod, "isModule": True, "importArts": single_map, "plugins": [], "dynlibs": [], "options": {}}))
        ctx.compile_lean("S03_analytic_core", mod, staged, tgt, log, an_dir / "src", env, setup_path=setup, skip_if_valid=(ctx.mode == "resume"))
        return mod

    while len(done) < total:
        ready = sorted(m for m, deps in dag.items() if m not in done and deps <= done)
        assert ready, f"Cyclic analytic deps: {set(dag) - done}"
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for mod in pool.map(compile_one, ready):
                done.add(mod)
                ctx.update_progress("S03_analytic_core", "compiling", mod, len(done), total)

    return {"common_zero_modules": 3, "analytic_modules": len(done), "left_geometry_regenerated": True}


def run_subproc_retry(ctx: D2Context, stage_id: str, label: str, cmd: list[str], cwd: pathlib.Path, env: dict[str, str], max_retries: int = 3, clean_unreceipted_dir: pathlib.Path | None = None) -> float:
    t0 = time.monotonic()
    for attempt in range(1, max_retries + 1):
        if clean_unreceipted_dir is not None and clean_unreceipted_dir.is_dir():
            for ol in clean_unreceipted_dir.glob("*.olean"):
                if not ol.with_suffix(".json").is_file():
                    for p in clean_unreceipted_dir.glob(ol.stem + ".*"):
                        p.unlink(missing_ok=True)
        res = subprocess.run(cmd, cwd=str(cwd), env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (ctx.logs_dir / f"{stage_id}_{label}.attempt{attempt}.log").write_text(res.stdout)
        if res.returncode == 0:
            (ctx.logs_dir / f"{stage_id}_{label}.log").write_text(res.stdout)
            return time.monotonic() - t0
        ctx.log_retry(stage_id, label, attempt, res.returncode, res.stdout)
        if attempt == max_retries:
            (ctx.logs_dir / f"{stage_id}_{label}.log").write_text(res.stdout)
            raise RuntimeError(f"[{stage_id}:{label}] failed after {attempt} attempt(s) (rc={res.returncode}):\n{res.stdout[-2000:]}")
        time.sleep(1.0 * attempt)
    raise RuntimeError("unreachable")


def stage_s04_middle_plan_lanes(ctx: D2Context, jobs: int = 16) -> dict[str, Any]:
    midpoints = ctx.build_root / "midpoints"
    inputs = ctx.build_root / "inputs"
    packet = ctx.build_root / "horner.bin"
    lanes = ctx.build_root / "horner-lanes"
    an_lib = ctx.build_root / "analytic/lib"
    env = ctx.make_clean_env([str(lanes), str(an_lib), str(ctx.build_root / "zeta-replay-436")])

    ctx.update_progress("S04_middle_plan_lanes", "copy_release_data", "", 0, 3)
    assert (DATA_DIR / "midpoints").is_dir() and (DATA_DIR / "inputs").is_dir() and (DATA_DIR / "horner.bin").is_file(), (
        f"Missing Range-2 certificate data in {DATA_DIR}. Unpack mertens-data-v1.tar.xz into ./data/ first."
    )
    if not midpoints.is_dir():
        shutil.copytree(DATA_DIR / "midpoints", midpoints)
    if not inputs.is_dir():
        shutil.copytree(DATA_DIR / "inputs", inputs)
    if not packet.is_file():
        shutil.copy2(DATA_DIR / "horner.bin", packet)
    ctx.update_progress("S04_middle_plan_lanes", "horner_lanes", "release_data", 2, 3)
    # Compile all 66 Horner lane modules in-process via ctx.compile_lean
    sys.path.insert(0, str(IN_P / "margins"))
    rlanes = load_py_module("d2_rlanes", IN_P / "margins/replay_lanes.py")
    lanes.mkdir(parents=True, exist_ok=True)
    lsrc = lanes / "_src"
    llog = lanes / "_logs"
    lsrc.mkdir(parents=True, exist_ok=True)
    llog.mkdir(parents=True, exist_ok=True)
    lane_env = ctx.make_clean_env([str(lanes)])

    def build_lane_mod(name: str, raw_text: str):
        imports, body = [], []
        for line in raw_text.splitlines():
            if line.startswith("import "):
                imports.append("public " + line)
            else:
                body.append(line)
        mod_src = lsrc / f"{name}.lean"
        mod_src.write_text("\n".join(["module", *imports, "@[expose] public section", *body, ""]))
        ctx.compile_lean(
            "S04_middle_plan_lanes", name, mod_src, lanes / f"{name}.olean", llog / f"{name}.log",
            lsrc, lane_env, skip_if_valid=(ctx.mode == "resume"),
        )

    words, caps = rlanes.unpack(packet.read_bytes())
    for base_nm in ("HornerBasics", "LaneHorner"):
        build_lane_mod(base_nm, (IN_P / "margins" / f"{base_nm}.lean").read_text())
    build_lane_mod("HornerCapsLiterals", rlanes.cap_source(caps))

    lane_batches = list(range(0, rlanes.LANE_WIDTH, rlanes.LANES_PER_MODULE))
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(lambda fst: build_lane_mod(f"HornerPacket{fst:03d}", rlanes.lane_source(words, fst, fst + rlanes.LANES_PER_MODULE)), lane_batches))
    build_lane_mod("HornerPackets", rlanes.master_source())
    ctx.update_progress("S04_middle_plan_lanes", "done", "HornerPackets", 3, 3)
    return {
        "midpoint_files": len(list(midpoints.glob("*.json"))),
        "horner_bin_bytes": packet.stat().st_size,
        "horner_lane_oleans": len(list(lanes.glob("*.olean"))),
    }


def run_zero_batch(
    ctx: D2Context,
    stage_id: str,
    b_dir: pathlib.Path,
    first: int,
    count: int,
    shard_sz: int,
    rows: list[tuple[int, int, str]],
    jobs: int,
    adaptive,
    zstream,
) -> dict[str, Any]:
    b_tag = f"{first:06d}"
    b_src = b_dir / "src"
    b_lib = b_dir / "lib"
    b_log = b_dir / "logs"
    for d in (b_src, b_lib, b_log):
        d.mkdir(parents=True, exist_ok=True)

    agg_name = f"AdaptiveZeros{b_tag}"
    err_name = f"AdaptiveError{b_tag}"
    manifest_p = b_dir / "manifest.json"
    if ctx.mode == "resume" and manifest_p.is_file() and (b_lib / f"{agg_name}.olean").is_file() and (b_lib / f"{err_name}.olean").is_file():
        return {"tag": b_tag, "skipped": True, "shards": 0, "gen_bytes": 0, "pub_bytes": 0}

    common_lib = ctx.build_root / "zeros/000001/lib"
    zeta_out = ctx.build_root / "zeta-replay-436"
    b_env = ctx.make_clean_env([str(b_lib), str(common_lib), str(zeta_out)])

    shard_specs = []
    shards_edges = []
    error_pieces = []
    used_brackets = []
    for off in range(0, count, shard_sz):
        sl = rows[off : off + shard_sz]
        s_first = first + off
        s_name = f"AdaptiveZero{s_first:06d}"
        s_code = adaptive.render_batch(s_name, sl)
        edges = [(a, b) for a, b, _ in sl]
        used_brackets.extend(edges)
        shards_edges.append((s_name, edges))
        error_pieces.append((s_name, sum(adaptive.phase_loss(a, b, centered=True) for a, b in edges)))
        shard_specs.append((s_name, s_code))

    def build_shard(spec):
        s_name, s_code = spec
        sp = b_src / f"{s_name}.lean"
        sp.write_text(s_code)
        tp = b_lib / f"{s_name}.olean"
        lp = b_log / f"{s_name}.log"
        res = ctx.compile_lean(
            stage_id, s_name, sp, tp, lp, b_src, b_env,
            extra_flags=["-DmaxRecDepth=20000", "-DmaxHeartbeats=5000000"],
            expected_thms={f"MertensZeroReplay.{s_name}.certified"},
            skip_if_valid=(ctx.mode == "resume"),
        )
        if res.get("skipped"):
            gen_b, pub_b = 0, 0
        else:
            gen_b, pub_b = ctx.stream_cleanup_shard(stage_id, b_lib, s_name)
        return s_name, str(tp), gen_b, pub_b

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        shard_out = list(pool.map(build_shard, shard_specs))

    import_arts = {name: [[path]] for name, path, _, _ in shard_out}
    gen_sum = sum(x[2] for x in shard_out)
    pub_sum = sum(x[3] for x in shard_out)

    agg_code = adaptive.render_join(shards_edges).replace("MertensCertifiedZeros", agg_name)
    err_code = zstream.module_source(adaptive.render_error(agg_name, error_pieces))
    loss = sum(l for _, l in error_pieces)
    for nm, code in ((agg_name, agg_code), (err_name, err_code)):
        sp = b_src / f"{nm}.lean"
        sp.write_text(code)
        setup = b_src / f"{nm}.setup.json"
        setup.write_text(json.dumps({"name": nm, "isModule": True, "importArts": import_arts, "dynlibs": [], "plugins": [], "options": {}}))
        ctx.compile_lean(
            stage_id, nm, sp, b_lib / f"{nm}.olean", b_log / f"{nm}.log", b_src, b_env,
            setup_path=setup, extra_flags=["-DmaxRecDepth=20000", "-DmaxHeartbeats=5000000"],
            skip_if_valid=(ctx.mode == "resume"),
        )

    outputs = {
        agg_name: [[str(b_lib / f"{agg_name}.olean")]],
        err_name: [[str(b_lib / f"{err_name}.olean")]],
    }
    (b_dir / "import-arts.json").write_text(json.dumps(import_arts | outputs, indent=2) + "\n")
    manifest = {
        "first": first,
        "count": count,
        "scale": adaptive.SCALE,
        "error_scale": adaptive.ERROR_SCALE,
        "phase_loss": sum(adaptive.phase_loss(a, b) for a, b in used_brackets),
        "centered_phase_loss": loss,
        "midpoint_error_checked": True,
        "lean_namespace": f"MertensZeroReplay.{agg_name}",
        "brackets": [[a, b] for a, b in used_brackets],
    }
    write_json_atomic(manifest_p, manifest)
    return {"tag": b_tag, "skipped": False, "shards": len(shard_out), "gen_bytes": gen_sum, "pub_bytes": pub_sum}


def stage_s05_middle_zeros(ctx: D2Context, jobs: int = 16) -> dict[str, Any]:
    sys.path.insert(0, str(IN_P / "zeros"))
    zstream = load_py_module("d2_zstream", IN_P / "zeros/stream.py")
    zstitch = load_py_module("d2_zstitch", IN_P / "zeros/stitch.py")
    adaptive = zstream.adaptive

    plan_dir = ctx.build_root / "midpoints"
    zeros_out = ctx.build_root / "zeros"
    zeta_out = ctx.build_root / "zeta-replay-436"
    # Read the 69 static Range-2 batch definitions directly from DATA_DIR/zeros/*/manifest.json
    data_manifests = sorted((DATA_DIR / "zeros").glob("[0-9]*/manifest.json"))
    assert len(data_manifests) == 69, f"Expected 69 Range-2 manifests in {DATA_DIR / 'zeros'}, got {len(data_manifests)}"
    batches = []
    for mp in data_manifests:
        m = json.loads(mp.read_text())
        first, count = int(m["first"]), int(m["count"])
        shard_sz = 16 if first < 4096 else (2 if count == 2 else (32 if first == 65025 else 64))
        batches.append((first, count, shard_sz))

    total_shards = 0
    total_gen = 0
    total_pub = 0

    for idx, (first, count, shard_sz) in enumerate(batches, 1):
        p_args = argparse.Namespace(plan_dir=plan_dir, first=first, count=count)
        rows = zstream.plan_rows(p_args)
        st = run_zero_batch(ctx, "S05_middle_zeros", zeros_out / f"{first:06d}", first, count, shard_sz, rows, jobs, adaptive, zstream)
        total_shards += st["shards"]
        total_gen += st["gen_bytes"]
        total_pub += st["pub_bytes"]
        ctx.update_progress("S05_middle_zeros", "batches", f"{first:06d}", idx, len(batches) + 1)

    # Stitch MertensFullAdaptiveZeros
    data, all_imports = zstitch.batches(zeros_out, 1, 65536)
    jdir = zeros_out / "joined"
    jdir.mkdir(parents=True, exist_ok=True)
    jname = "MertensFullAdaptiveZeros"
    jsrc = jdir / f"{jname}.lean"
    jtext, jloss = zstitch.render(jname, data)
    jsrc.write_text(jtext)
    jsetup = jdir / f"{jname}.setup.json"
    jsetup.write_text(json.dumps({"name": jname, "isModule": True, "importArts": all_imports, "dynlibs": [], "plugins": [], "options": {}}))
    (jdir / "import-arts.json").write_text(json.dumps(all_imports, indent=2) + "\n")
    batch_lib_dirs = [str(zeros_out / f"{first:06d}/lib") for first, _, _ in batches]
    jenv = ctx.make_clean_env([str(jdir), *batch_lib_dirs, str(zeta_out)])
    ctx.compile_lean(
        "S05_middle_zeros", jname, jsrc, jdir / f"{jname}.olean", jdir / f"{jname}.log", jdir, jenv,
        setup_path=jsetup, extra_flags=["-DmaxRecDepth=20000", "-DmaxHeartbeats=5000000"],
        skip_if_valid=(ctx.mode == "resume"),
    )
    write_json_atomic(jdir / "certificate.json", {"module": jname, "count": 65536, "centered_phase_loss": jloss})
    ctx.update_progress("S05_middle_zeros", "done", jname, len(batches) + 1, len(batches) + 1)
    return {"batches": len(batches), "shards": total_shards, "zeros": 65536, "generated_bytes": total_gen, "public_olean_bytes": total_pub, "centered_phase_loss": jloss}


def stage_s06_middle_fft_cert(ctx: D2Context, jobs: int = 12) -> dict[str, Any]:
    midpoints = ctx.build_root / "midpoints"
    inputs = ctx.build_root / "inputs"
    packet = ctx.build_root / "horner.bin"
    lanes = ctx.build_root / "horner-lanes"
    fft = ctx.build_root / "fft"
    coeffs = ctx.build_root / "coefficients"
    clinks = ctx.build_root / "coefficient-links"
    budget = ctx.build_root / "budget"
    middle = ctx.build_root / "middle"
    zeros = ctx.build_root / "zeros"
    zeta = ctx.build_root / "zeta-replay-436"
    an_lib = ctx.build_root / "analytic/lib"
    for d in (fft, coeffs, clinks, budget, middle):
        d.mkdir(parents=True, exist_ok=True)

    batch_lib_dirs = [str(p / "lib") for p in sorted(zeros.glob("[0-9][0-9][0-9][0-9][0-9][0-9]")) if (p / "lib").is_dir()]
    base_env = ctx.make_clean_env([
        str(an_lib), str(zeta), str(zeros / "joined"), *batch_lib_dirs,
        str(lanes), str(fft), str(coeffs), str(clinks), str(budget),
    ])

    ctx.update_progress("S06_middle_fft_cert", "coeffs", "", 0, 6)
    ctx.compile_lean(
        "S06_middle_fft_cert", "CoeffBasics", IN_P / "fft/CoeffBasics.lean",
        coeffs / "CoeffBasics.olean", ctx.logs_dir / "S06_CoeffBasics.log",
        IN_P / "fft", base_env, skip_if_valid=(ctx.mode == "resume"),
    )
    run_subproc_retry(ctx, "S06_middle_fft_cert", "coeff_shards", [str(PY), "-uB", str(IN_P / "fft/replay_coeff.py"), str(midpoints), str(inputs), str(L), str(coeffs), "--out", str(coeffs), "--chunk", "128", "--jobs", str(jobs)], ctx.build_root, base_env, max_retries=4)

    ctx.update_progress("S06_middle_fft_cert", "fft_blocks", "coeff_shards", 1, 6)
    run_subproc_retry(ctx, "S06_middle_fft_cert", "fft_blocks", [str(PY), "-uB", str(IN_P / "fft/replay_fast.py"), str(inputs), str(packet), str(fft), "--lean", str(L), "--horner-build", str(lanes), "--batch", "8", "--jobs", str(jobs)], ctx.build_root, base_env, max_retries=8, clean_unreceipted_dir=fft)
    run_subproc_retry(ctx, "S06_middle_fft_cert", "fft_assemble", [str(PY), "-uB", str(IN_P / "fft/replay_fast.py"), str(inputs), str(packet), str(fft), "--lean", str(L), "--horner-build", str(lanes), "--batch", "8", "--jobs", "1", "--assemble-only"], ctx.build_root, base_env, max_retries=3)

    ctx.update_progress("S06_middle_fft_cert", "coeff_links", "fft_assemble", 2, 6)
    run_subproc_retry(ctx, "S06_middle_fft_cert", "coeff_links", [str(PY), "-uB", str(IN_P / "fft/replay_coeff_link.py"), str(L), str(fft), str(coeffs), str(clinks), "--batch", "8", "--jobs", str(jobs)], ctx.build_root, base_env, max_retries=5, clean_unreceipted_dir=clinks)

    ctx.update_progress("S06_middle_fft_cert", "midpoint_link", "coeff_links", 3, 6)
    run_subproc_retry(ctx, "S06_middle_fft_cert", "midpoint_link", [str(PY), "-uB", str(IN_P / "fft/replay_midpoint_link.py"), str(L), str(zeros), str(zeta), str(fft), str(coeffs), str(clinks)], ctx.build_root, base_env, max_retries=3)

    ctx.update_progress("S06_middle_fft_cert", "budget", "midpoint_link", 4, 6)
    run_subproc_retry(ctx, "S06_middle_fft_cert", "budget", [str(PY), "-uB", str(IN_P / "zeros/link_budget.py"), "--zero-run", str(zeros), "--plan-dir", str(midpoints), "--out", str(budget), "--lean", str(L)], ctx.build_root, base_env, max_retries=3)

    ctx.update_progress("S06_middle_fft_cert", "MiddleCertified", "budget", 5, 6)
    run_subproc_retry(
        ctx, "S06_middle_fft_cert", "middle_certified",
        [
            str(PY), "-uB", str(IN_P / "remote/replay-analytic.py"), str(L), str(IN_UPSTREAM), str(middle),
            "--dependency", str(an_lib), "--dependency", str(zeta),
            "--dependency", str(zeros / "000001/lib"), "--dependency", str(zeros / "joined"),
            "--dependency", str(lanes), "--dependency", str(fft), "--dependency", str(coeffs),
            "--dependency", str(clinks), "--dependency", str(budget),
            "--import-map", str(budget / "import-arts.json"),
            "MiddleCertified",
        ],
        ctx.build_root, base_env, max_retries=3,
    )
    ctx.update_progress("S06_middle_fft_cert", "done", "MiddleCertified", 6, 6)
    return {
        "middle_certified_olean": str(middle / "lib/MiddleCertified.olean"),
        "middle_certified_sha256": sha256_file(middle / "lib/MiddleCertified.olean"),
    }


def stage_s07_left_narrow_zeros(ctx: D2Context, jobs: int = 16) -> dict[str, Any]:
    sys.path.insert(0, str(IN_P / "zeros"))
    zstream = load_py_module("d2_zstream", IN_P / "zeros/stream.py")
    adaptive = zstream.adaptive

    narrow_out = ctx.build_root / "left/narrow"
    narrow_out.mkdir(parents=True, exist_ok=True)
    # 2049..24576 = 22,528 dual-precision EM pairs in 176 uniform batches of 128 (shard=4 -> 5,632 shards)
    starts = list(range(2049, 24577, 128))
    assert len(starts) == 176 and starts[-1] == 24449

    total_shards = 0
    total_gen = 0
    total_pub = 0
    for idx, start in enumerate(starts, 1):
        b_dir = narrow_out / f"{start:06d}"
        if (
            ctx.mode == "resume"
            and (b_dir / "manifest.json").is_file()
            and (b_dir / f"lib/AdaptiveZeros{start:06d}.olean").is_file()
            and (b_dir / f"lib/AdaptiveError{start:06d}.olean").is_file()
        ):
            ctx.update_progress("S07_left_narrow_zeros", "batches", f"{start:06d}(cached)", idx, len(starts))
            continue
        m_src = json.loads((DATA_DIR / f"left/narrow/{start:06d}/manifest.json").read_text())
        rows = [(int(lo), int(hi), "em") for lo, hi in m_src["brackets"]]
        st = run_zero_batch(ctx, "S07_left_narrow_zeros", b_dir, start, len(rows), 4, rows, jobs, adaptive, zstream)
        total_shards += st["shards"]
        total_gen += st["gen_bytes"]
        total_pub += st["pub_bytes"]
        ctx.update_progress("S07_left_narrow_zeros", "batches", f"{start:06d}", idx, len(starts))

    return {"batches": len(starts), "zeros": 22528, "shards": total_shards, "generated_bytes": total_gen, "public_olean_bytes": total_pub}


def stage_s08_left_coverage_zeros(ctx: D2Context, jobs: int = 16) -> dict[str, Any]:
    sys.path.insert(0, str(IN_P / "zeros"))
    zstream = load_py_module("d2_zstream", IN_P / "zeros/stream.py")
    adaptive = zstream.adaptive

    cov_out = ctx.build_root / "left/coverage"
    cov_out.mkdir(parents=True, exist_ok=True)
    # 65537..2001052 = 1,935,516 pairs in 237 uniform batches (236 x 8192 + 1 x 2204, shard=64 -> 30,243 shards)
    schedule = []
    cur = 65537
    while cur <= 2_001_052:
        cnt = min(8192, 2_001_052 - cur + 1)
        schedule.append((cur, cnt))
        cur += cnt
    assert len(schedule) == 237 and sum(c for _, c in schedule) == 1_935_516

    total_shards = 0
    total_gen = 0
    total_pub = 0

    # Read static Range-1 coverage brackets directly from DATA_DIR/left/coverage/*/manifest.json
    for idx, (start, cnt) in enumerate(schedule, 1):
        b_dir = cov_out / f"{start:06d}"
        if (
            ctx.mode == "resume"
            and (b_dir / "manifest.json").is_file()
            and (b_dir / f"lib/AdaptiveZeros{start:06d}.olean").is_file()
            and (b_dir / f"lib/AdaptiveError{start:06d}.olean").is_file()
        ):
            ctx.update_progress("S08_left_coverage_zeros", "batches", f"{start:06d}(cached)", idx, len(schedule))
            continue
        m_src = json.loads((DATA_DIR / f"left/coverage/{start:06d}/manifest.json").read_text())
        rows = [(int(lo), int(hi), "rs") for lo, hi in m_src["brackets"]]
        assert len(rows) == cnt, f"Unexpected bracket count in {start:06d}: {len(rows)} != {cnt}"
        st = run_zero_batch(ctx, "S08_left_coverage_zeros", b_dir, start, cnt, 64, rows, jobs, adaptive, zstream)
        total_shards += st["shards"]
        total_gen += st["gen_bytes"]
        total_pub += st["pub_bytes"]
        ctx.update_progress("S08_left_coverage_zeros", "batches", f"{start:06d}", idx, len(schedule))

    return {"batches": len(schedule), "zeros": 1_935_516, "shards": total_shards, "generated_bytes": total_gen, "public_olean_bytes": total_pub}


def collect_d2_left_batches(build_root: pathlib.Path, adaptive) -> list[tuple[str, str, list[list[int]], int, dict[str, Any]]]:
    dirs = [build_root / "zeros" / t for t in ("000001", "000129", "001025")]
    dirs += [
        p.parent for p in sorted((build_root / "left/narrow").glob("[0-9]*/manifest.json"))
        if int(p.parent.name) <= 24449
    ]
    dirs += [
        p.parent for p in sorted((build_root / "zeros").glob("[0-9]*/manifest.json"))
        if int(p.parent.name) >= 24577
    ]
    dirs += [
        p.parent for p in sorted((build_root / "left/coverage").glob("[0-9]*/manifest.json"))
    ]
    dirs.sort(key=lambda b: int(b.name))
    entries = []
    expect = 1
    for b in dirs:
        tag = b.name
        m = json.loads((b / "manifest.json").read_text())
        rows = m["brackets"]
        mod = f"AdaptiveZeros{tag}"
        assert m["first"] == expect and rows, f"Nonconsecutive left batch {b}: first={m['first']} expect={expect}"
        assert (m["scale"], m["error_scale"], m["midpoint_error_checked"]) == (adaptive.SCALE, adaptive.ERROR_SCALE, True)
        loss = sum(adaptive.phase_loss(a, b_, centered=True) for a, b_ in rows)
        assert loss == m["centered_phase_loss"] and m["lean_namespace"] == f"MertensZeroReplay.{mod}"
        arts = json.loads((b / "import-arts.json").read_text())
        arts[f"AdaptiveZeros{tag}"] = [[str(b / f"lib/AdaptiveZeros{tag}.olean")]]
        arts[f"AdaptiveError{tag}"] = [[str(b / f"lib/AdaptiveError{tag}.olean")]]
        entries.append((tag, mod, rows, loss, arts))
        expect += len(rows)
    assert expect == 2_001_053, f"Expected 2,001,052 left zeros, got {expect - 1}"
    return entries


def stage_s09_left_prep_and_right(ctx: D2Context, jobs: int = 16) -> dict[str, Any]:
    sys.path.insert(0, str(IN_P / "zeros"))
    sys.path.insert(0, str(IN_P / "remote"))
    sys.path.insert(0, str(IN_P / "left-cert"))
    sys.path.insert(0, str(IN_P / "fft"))
    sys.path.insert(0, str(IN_RUNS / "mertens-kernel-20261130/integration"))

    zstream = load_py_module("d2_zstream", IN_P / "zeros/stream.py")
    adaptive = zstream.adaptive
    lstitch = load_py_module("d2_lstitch", IN_P / "remote/left_stitch.py")
    blp = load_py_module("d2_blp", IN_P / "left-cert/build_left_poisson.py")
    rlb = load_py_module("d2_rlb", IN_P / "left-cert/replay_left_band.py")
    rband = load_py_module("d2_rband", IN_RUNS / "mertens-kernel-20261130/integration/render_band.py")

    entries = collect_d2_left_batches(ctx.build_root, adaptive)
    chunks = [entries[i : i + 15] for i in range(0, len(entries), 15)]
    assert len(chunks) == 31, f"Expected 31 chunks, got {len(chunks)} from {len(entries)} batches"

    an_lib = ctx.build_root / "analytic/lib"
    common_lib = ctx.build_root / "zeros/000001/lib"
    zeta_out = ctx.build_root / "zeta-replay-436"
    lc_lib = ctx.build_root / "left-cert/lib"
    lc_src = ctx.build_root / "left-cert/src"
    lc_log = ctx.build_root / "left-cert/logs"
    for d in (lc_lib, lc_src, lc_log):
        d.mkdir(parents=True, exist_ok=True)

    # ---- S09a: Left Stitch (31 LeftZeroChunk00..30 + MertensLeftZeros2001052) ----
    ctx.update_progress("S09_left_prep_and_right", "left_stitch", "", 0, 8)
    joined_dir = ctx.build_root / "left/joined"
    joined_dir.mkdir(parents=True, exist_ok=True)
    batch_lib_dirs = []
    all_zero_arts: dict[str, Any] = {}
    for tag, _, _, _, arts in entries:
        all_zero_arts.update(arts)
        for p_list in arts.values():
            batch_lib_dirs.append(str(pathlib.Path(p_list[0][0]).parent))
    batch_lib_dirs = sorted(set(batch_lib_dirs))
    stitch_env = ctx.make_clean_env([str(joined_dir), *batch_lib_dirs, str(common_lib), str(zeta_out)])

    chunk_meta: list[tuple[str, int, int, tuple[int, int], tuple[int, int]]] = []
    chunk_tasks = []
    for idx, ch in enumerate(chunks):
        cname = f"LeftZeroChunk{idx:02d}"
        text, closs = lstitch.render_super(cname, ch)
        clen = sum(len(x[2]) for x in ch)
        cfirst = tuple(ch[0][2][0])
        clast = tuple(ch[-1][2][-1])
        chunk_meta.append((cname, cfirst, clast, clen, closs))
        ch_arts = {"BracketError": [[str(common_lib / "BracketError.olean")]]}
        for _, _, _, _, a in ch:
            ch_arts.update(a)
        chunk_tasks.append((cname, text, ch_arts))

    def build_zchunk(t):
        cname, text, ch_arts = t
        sp = joined_dir / f"{cname}.lean"
        sp.write_text(text)
        setup = joined_dir / f"{cname}.setup.json"
        setup.write_text(json.dumps({"name": cname, "isModule": True, "importArts": ch_arts, "dynlibs": [], "plugins": [], "options": {}}))
        ctx.compile_lean("S09_left_prep_and_right", cname, sp, joined_dir / f"{cname}.olean", joined_dir / f"{cname}.log", joined_dir, stitch_env, setup_path=setup, extra_flags=["-DmaxRecDepth=200000", "-DmaxHeartbeats=4000000"], skip_if_valid=(ctx.mode == "resume"))
        return cname

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(build_zchunk, chunk_tasks))

    # Root MertensLeftZeros2001052
    root_name = "MertensLeftZeros2001052"
    root_text, total_loss = lstitch.render_top(root_name, chunk_meta)
    root_sp = joined_dir / f"{root_name}.lean"
    root_sp.write_text(root_text)
    root_arts = dict(all_zero_arts)
    root_arts["BracketError"] = [[str(common_lib / "BracketError.olean")]]
    root_arts["MertensZeroReplay"] = [[str(common_lib / "MertensZeroReplay.olean")]]
    for cname, _, _, _, _ in chunk_meta:
        root_arts[cname] = [[str(joined_dir / f"{cname}.olean")]]
    root_setup = joined_dir / f"{root_name}.setup.json"
    root_setup.write_text(json.dumps({"name": root_name, "isModule": True, "importArts": root_arts, "dynlibs": [], "plugins": [], "options": {}}))
    ctx.compile_lean("S09_left_prep_and_right", root_name, root_sp, joined_dir / f"{root_name}.olean", joined_dir / f"{root_name}.log", joined_dir, stitch_env, setup_path=root_setup, extra_flags=["-DmaxRecDepth=200000", "-DmaxHeartbeats=4000000"], skip_if_valid=(ctx.mode == "resume"))
    top_arts = dict(root_arts)
    top_arts[root_name] = [[str(joined_dir / f"{root_name}.olean")]]
    (joined_dir / "import-arts.json").write_text(json.dumps(top_arts, indent=2) + "\n")

    # ---- S09b: Right Band (Band256 regenerated fresh from D2's 000001 + 000129 brackets!) ----
    ctx.update_progress("S09_left_prep_and_right", "right_band256", "MertensLeftZeros2001052", 1, 8)
    rdir = ctx.build_root / "left-cert/right"
    rsrc, rlib, rlog = rdir / "src", rdir / "lib", rdir / "logs"
    for d in (rsrc, rlib, rlog):
        d.mkdir(parents=True, exist_ok=True)
    for fn in ("Zero256.lean", "FourRoots.lean", "CertificateBudget.lean", "MertensPhaseZeros.lean", "PhaseBand.lean"):
        shutil.copy2(IN_RIGHT / fn, rsrc / fn)

    # Render Band256.lean strictly from static Release cells (data/right/cells.json) + verified 256 brackets!
    b256_cells = rband.load_and_verify_cells(DATA_DIR)
    b256_src = rband.render_band256_module(b256_cells)
    (rsrc / "Band256.lean").write_text(b256_src)

    right_arts = dict(all_zero_arts)
    for d_scan in (common_lib, zeta_out):
        for ol in d_scan.rglob("*.olean"):
            if not ol.with_suffix(".olean.private").exists():
                m = ".".join(ol.relative_to(d_scan).with_suffix("").parts)
                right_arts.setdefault(m, [[str(ol)]])
    right_env = ctx.make_clean_env([str(rlib), str(joined_dir), *batch_lib_dirs, str(an_lib), str(common_lib), str(zeta_out)])
    for mod in ("Zero256", "FourRoots", "CertificateBudget", "MertensPhaseZeros", "PhaseBand", "Band256"):
        setup = rsrc / f"{mod}.setup.json"
        setup.write_text(json.dumps({"name": mod, "isModule": True, "importArts": right_arts, "plugins": [], "dynlibs": [], "options": {}}))
        ctx.compile_lean("S09_left_prep_and_right", mod, rsrc / f"{mod}.lean", rlib / f"{mod}.olean", rlog / f"{mod}.log", rsrc, right_env, setup_path=setup, skip_if_valid=(ctx.mode == "resume"))

    # ---- S09c: Left Poisson (31 LeftPoissonChunk00..30 + LeftPoissonTotal) ----
    ctx.update_progress("S09_left_prep_and_right", "left_poisson", "Band256", 2, 8)
    pdir = ctx.build_root / "left-cert/poisson"
    psrc, plib, plog = pdir / "src", pdir / "lib", pdir / "logs"
    for d in (psrc, plib, plog):
        d.mkdir(parents=True, exist_ok=True)
    p_env = ctx.make_clean_env([str(plib), str(joined_dir), str(an_lib), str(common_lib), str(zeta_out)])
    p_tasks = []
    chunk_totals = []
    for idx, ch in enumerate(chunks):
        text, tot = blp.render_chunk_poisson(idx, ch)
        chunk_totals.append(tot)
        p_tasks.append((f"LeftPoissonChunk{idx:02d}", text, {f"MertensFullGrid.LeftCert.LeftPoissonChunk{idx:02d}.chunk_poisson_units"}))

    def build_pchunk(t):
        nm, text, exp = t
        sp = psrc / f"{nm}.lean"
        sp.write_text(text)
        ctx.compile_lean("S09_left_prep_and_right", nm, sp, plib / f"{nm}.olean", plog / f"{nm}.log", psrc, p_env, expected_thms=exp, skip_if_valid=(ctx.mode == "resume"))

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(build_pchunk, p_tasks))

    ptot_text, ptot_units = blp.render_total_poisson(chunk_totals)
    ptot_sp = psrc / "LeftPoissonTotal.lean"
    ptot_sp.write_text(ptot_text)
    ctx.compile_lean("S09_left_prep_and_right", "LeftPoissonTotal", ptot_sp, plib / "LeftPoissonTotal.olean", plog / "LeftPoissonTotal.log", psrc, p_env, skip_if_valid=(ctx.mode == "resume"))

    # ---- S09d: Load static Release amps.bin + build LeftAmp/LeftMC/LeftMCTotal ----
    ctx.update_progress("S09_left_prep_and_right", "left_amps", "LeftPoissonTotal", 3, 8)
    brackets = [tuple(b) for _, _, rows, _, _ in entries for b in rows]
    assert len(brackets) == 2_001_052
    amps_dst = ctx.build_root / "left-cert/amps.bin"
    if not amps_dst.is_file() and (DATA_DIR / "left-cert/amps.bin").is_file():
        amps_dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(DATA_DIR / "left-cert/amps.bin", amps_dst)
    amps = rlb.get_amps(ctx.build_root, brackets)
    assert len(amps) == 2_001_052

    amp_dir = ctx.build_root / "left-cert/amps"
    asrc, alib, alog = amp_dir / "src", amp_dir / "lib", amp_dir / "logs"
    for d in (asrc, alib, alog):
        d.mkdir(parents=True, exist_ok=True)
    amp_env = ctx.make_clean_env([str(alib), str(an_lib), str(common_lib), str(zeta_out)])

    cs = 4096
    amp_tasks = []
    for idx, start in enumerate(range(0, len(brackets), cs)):
        end = min(start + cs, len(brackets))
        mname = f"LeftAmp{idx:04d}"
        entry_strs = [f"({brackets[i][0] + brackets[i][1]}, ({amps[i][0]}, {amps[i][1]}))" for i in range(start, end)]
        lines = [
            "module", "public import LeftCoeffFast", "@[expose] public section",
            f"namespace MertensFullGrid.LeftCoeff.{mname}", "open MertensFullGrid.LeftCoeff",
            "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        ]
        gnames, gchks = [], []
        for g_idx, g_start in enumerate(range(0, len(entry_strs), 256)):
            gn, cn = f"g{g_idx}", f"c{g_idx}"
            gnames.append(gn)
            gchks.append(cn)
            lines.append(f"def {gn} : List (Nat × Pair) := [{', '.join(entry_strs[g_start : g_start + 256])}]")
            lines.append(f"private theorem {cn} : {gn}.all (fun (g, amp) => ampPolyFast g == amp) = true := by decide +kernel")
        lines.extend([
            f"def entries : List (Nat × Pair) := [{', '.join(gnames)}].flatten",
            f"theorem entries_length : entries.length = {len(entry_strs)} := by decide +kernel",
            "theorem checked : entries.all (fun (g, amp) => ampPolyFast g == amp) = true := by",
            f"  simp only [entries, List.all_flatten, List.all_cons, List.all_nil, {', '.join(gchks)}, Bool.and_self]",
            "#print axioms entries_length", "#print axioms checked",
            f"end MertensFullGrid.LeftCoeff.{mname}", "",
        ])
        amp_tasks.append((mname, "\n".join(lines), {f"MertensFullGrid.LeftCoeff.{mname}.entries_length", f"MertensFullGrid.LeftCoeff.{mname}.checked"}))

    def build_amp(t):
        nm, text, exp = t
        sp = asrc / f"{nm}.lean"
        sp.write_text(text)
        ctx.compile_lean("S09_left_prep_and_right", nm, sp, alib / f"{nm}.olean", alog / f"{nm}.log", asrc, amp_env, expected_thms=exp, skip_if_valid=(ctx.mode == "resume"))

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(build_amp, amp_tasks))

    # LeftMC0000..0488
    ctx.update_progress("S09_left_prep_and_right", "left_mc", f"LeftAmp({len(amp_tasks)})", 4, 8)
    mc_dir = ctx.build_root / "left-cert/mc"
    msrc, mlib, mlog = mc_dir / "src", mc_dir / "lib", mc_dir / "logs"
    for d in (msrc, mlib, mlog):
        d.mkdir(parents=True, exist_ok=True)
    mc_env = ctx.make_clean_env([str(mlib), str(alib), str(an_lib), str(common_lib), str(zeta_out)])

    from math import isqrt
    denom2 = rlb.DENOM * rlb.DENOM
    mc_tasks = []
    mc_chunk_stats = []
    for idx, start in enumerate(range(0, len(brackets), cs)):
        end = min(start + cs, len(brackets))
        amp_mod = f"LeftAmp{idx:04d}"
        mname = f"LeftMC{idx:04d}"
        rs = [isqrt(re_i * re_i + im_i * im_i) + 1 for re_i, im_i in amps[start:end]]
        gcodes = [brackets[i][0] + brackets[i][1] for i in range(start, end)]
        cmass = sum(rs)
        ccurv = sum((g * g * r) // denom2 + 1 for g, r in _zip_strict(gcodes, rs))
        mc_chunk_stats.append((idx, end - start, cmass, ccurv))
        lines = [
            "module", "public import LeftMassCurv", f"public import {amp_mod}", "@[expose] public section",
            f"namespace MertensFullGrid.LeftCoeff.{mname}", "open MertensFullGrid.LeftCoeff",
            "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
            f"def rs : List Nat := [{', '.join(str(r) for r in rs)}]",
            f"theorem len_eq : rs.length = {amp_mod}.entries.length := by decide +kernel",
            f"theorem guard_ok : (List.zip {amp_mod}.entries rs).all (fun ((g, amp), r) => normUpperGuard g amp r) = true := by decide +kernel",
            f"theorem mass_eq : rs.sum = {cmass} := by decide +kernel",
            f"theorem curv_eq : ((List.zip {amp_mod}.entries rs).map (fun ((g, _), r) => curvTerm g r)).sum = {ccurv} := by decide +kernel",
            "#print axioms len_eq", "#print axioms guard_ok", "#print axioms mass_eq", "#print axioms curv_eq",
            f"end MertensFullGrid.LeftCoeff.{mname}", "",
        ]
        exp = {f"MertensFullGrid.LeftCoeff.{mname}.{x}" for x in ("len_eq", "guard_ok", "mass_eq", "curv_eq")}
        mc_tasks.append((mname, "\n".join(lines), exp))

    def build_mc(t):
        nm, text, exp = t
        sp = msrc / f"{nm}.lean"
        sp.write_text(text)
        ctx.compile_lean("S09_left_prep_and_right", nm, sp, mlib / f"{nm}.olean", mlog / f"{nm}.log", msrc, mc_env, expected_thms=exp, skip_if_valid=(ctx.mode == "resume"))

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(build_mc, mc_tasks))

    # LeftMCGroup00..15 + LeftMCTotal
    ctx.update_progress("S09_left_prep_and_right", "left_mc_totals", f"LeftMC({len(mc_tasks)})", 5, 8)
    tdir = ctx.build_root / "left-cert/totals"
    tsrc, tlib, tlog = tdir / "src", tdir / "lib", tdir / "logs"
    for d in (tsrc, tlib, tlog):
        d.mkdir(parents=True, exist_ok=True)
    tot_env = ctx.make_clean_env([str(tlib), str(mlib), str(alib), str(an_lib), str(common_lib), str(zeta_out)])

    group_size = 31
    group_tasks = []
    group_stats = []
    for g_idx, g_start in enumerate(range(0, len(mc_chunk_stats), group_size)):
        sub = mc_chunk_stats[g_start : g_start + group_size]
        gname = f"LeftMCGroup{g_idx:02d}"
        gn = sum(x[1] for x in sub)
        gmass = sum(x[2] for x in sub)
        gcurv = sum(x[3] for x in sub)
        group_stats.append((gname, gn, gmass, gcurv))
        amp_mods = [f"LeftAmp{x[0]:04d}" for x in sub]
        mc_mods = [f"LeftMC{x[0]:04d}" for x in sub]
        lines = [
            "module", "public import LeftMassCurv",
            *(f"public import {m}" for m in amp_mods), *(f"public import {m}" for m in mc_mods),
            "@[expose] public section", f"namespace MertensFullGrid.LeftCoeff.{gname}",
            "open MertensFullGrid.LeftCoeff", "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
            f"def entries : List (Nat × Pair) := {' ++ '.join(f'{m}.entries' for m in amp_mods)}",
            f"def rs : List Nat := {' ++ '.join(f'{m}.rs' for m in mc_mods)}",
            f"theorem entries_length : entries.length = {gn} := by",
            f"  simp only [entries, List.length_append, {', '.join(f'{m}.entries_length' for m in amp_mods)}]",
            "theorem len_eq : rs.length = entries.length := by",
            f"  simp only [rs, entries, List.length_append, {', '.join(f'{m}.len_eq' for m in mc_mods)}]",
            "theorem amp_checked : entries.all (fun (g, amp) => ampPolyFast g == amp) = true := by",
            f"  simp only [entries, List.all_append, {', '.join(f'{m}.checked' for m in amp_mods)}, Bool.and_self]",
            "private theorem zip_eq : List.zip entries rs = " + " ++ ".join(f"List.zip {a}.entries {m}.rs" for a, m in _zip_strict(amp_mods, mc_mods)) + " := by",
            "  simp only [entries, rs]",
            "  repeat (rw [List.zip_append]; swap; · simp only [List.length_append, " + ", ".join(f"{m}.len_eq" for m in mc_mods) + "])",
            "  rfl",
            "theorem guard_ok : (List.zip entries rs).all (fun ((g, amp), r) => normUpperGuard g amp r) = true := by",
            "  rw [zip_eq]",
            f"  simp only [List.all_append, {', '.join(f'{m}.guard_ok' for m in mc_mods)}, Bool.and_self]",
            f"theorem mass_eq : rs.sum = {gmass} := by",
            f"  simp only [rs, List.sum_append, {', '.join(f'{m}.mass_eq' for m in mc_mods)}]",
            f"theorem curv_eq : ((List.zip entries rs).map (fun ((g, _), r) => curvTerm g r)).sum = {gcurv} := by",
            "  rw [zip_eq]",
            f"  simp only [List.map_append, List.sum_append, {', '.join(f'{m}.curv_eq' for m in mc_mods)}]",
            "#print axioms entries_length", "#print axioms len_eq", "#print axioms amp_checked",
            "#print axioms guard_ok", "#print axioms mass_eq", "#print axioms curv_eq",
            f"end MertensFullGrid.LeftCoeff.{gname}", "",
        ]
        exp = {f"MertensFullGrid.LeftCoeff.{gname}.{x}" for x in ("entries_length", "len_eq", "amp_checked", "guard_ok", "mass_eq", "curv_eq")}
        group_tasks.append((gname, "\n".join(lines), exp))

    def build_grp(t):
        nm, text, exp = t
        sp = tsrc / f"{nm}.lean"
        sp.write_text(text)
        ctx.compile_lean("S09_left_prep_and_right", nm, sp, tlib / f"{nm}.olean", tlog / f"{nm}.log", tsrc, tot_env, expected_thms=exp, skip_if_valid=(ctx.mode == "resume"))

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(build_grp, group_tasks))

    # Root LeftMCTotal
    t_n = sum(x[1] for x in group_stats)
    t_mass = sum(x[2] for x in group_stats)
    t_curv = sum(x[3] for x in group_stats)
    gnames = [x[0] for x in group_stats]
    len_symms = ", ".join(f"{g}.len_eq.symm" for g in gnames)
    tot_lines = [
        "module", "public import LeftMassCurv", *(f"public import {g}" for g in gnames),
        "@[expose] public section", "namespace MertensFullGrid.LeftCoeff.LeftMCTotal",
        "open MertensFullGrid.LeftCoeff", "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        f"def entries : List (Nat × Pair) := {' ++ '.join(f'{g}.entries' for g in gnames)}",
        f"def rs : List Nat := {' ++ '.join(f'{g}.rs' for g in gnames)}",
        f"theorem entries_length : entries.length = {t_n} := by",
        f"  simp only [entries, List.length_append, {', '.join(f'{g}.entries_length' for g in gnames)}]",
        "theorem amp_checked : entries.all (fun (g, amp) => ampPolyFast g == amp) = true := by",
        f"  simp only [entries, List.all_append, {', '.join(f'{g}.amp_checked' for g in gnames)}, Bool.and_self]",
        "theorem len_eq : rs.length = entries.length := by",
        f"  simp only [rs, entries, List.length_append, {', '.join(f'{g}.len_eq' for g in gnames)}]",
        f"theorem mass_eq : rs.sum = {t_mass} := by",
        f"  simp only [rs, List.sum_append, {', '.join(f'{g}.mass_eq' for g in gnames)}]",
        "theorem guard_ok : (List.zip entries rs).all (fun ((g, amp), r) => normUpperGuard g amp r) = true := by",
        f"  simp only [entries, rs, List.zip_append, List.length_append, {len_symms}, List.all_append, {', '.join(f'{g}.guard_ok' for g in gnames)}, Bool.and_self]",
        f"theorem curv_eq : ((List.zip entries rs).map (fun ((g, _), r) => curvTerm g r)).sum = {t_curv} := by",
        f"  simp only [entries, rs, List.zip_append, List.length_append, {len_symms}, List.map_append, List.sum_append, {', '.join(f'{g}.curv_eq' for g in gnames)}]",
        "#print axioms entries_length", "#print axioms amp_checked", "#print axioms len_eq",
        "#print axioms mass_eq", "#print axioms guard_ok", "#print axioms curv_eq",
        "end MertensFullGrid.LeftCoeff.LeftMCTotal", "",
    ]
    tot_sp = tsrc / "LeftMCTotal.lean"
    tot_sp.write_text("\n".join(tot_lines))
    tot_exp = {
        f"MertensFullGrid.LeftCoeff.LeftMCTotal.{x}"
        for x in ("entries_length", "amp_checked", "len_eq", "mass_eq", "guard_ok", "curv_eq")
    }
    ctx.compile_lean(
        "S09_left_prep_and_right", "LeftMCTotal", tot_sp, tlib / "LeftMCTotal.olean",
        tlog / "LeftMCTotal.log", tsrc, tot_env, expected_thms=tot_exp,
        skip_if_valid=(ctx.mode == "resume"),
    )

    # ---- S09e: Data-dependent LeftMCBounds -> LeftBandGlue -> LeftCertHelpers ----
    ctx.update_progress("S09_left_prep_and_right", "left_bounds_glue_helpers", "LeftMCTotal", 6, 8)
    lcb_env = ctx.make_clean_env([str(lc_lib), str(tlib), str(mlib), str(alib), str(an_lib), str(common_lib), str(zeta_out)])
    for mod in ("LeftMCBounds", "LeftBandGlue", "LeftCertHelpers"):
        shutil.copy2(IN_P / f"left-cert/{mod}.lean", lc_src / f"{mod}.lean")
        ctx.compile_lean("S09_left_prep_and_right", mod, lc_src / f"{mod}.lean", lc_lib / f"{mod}.olean", lc_log / f"{mod}.log", lc_src, lcb_env, skip_if_valid=(ctx.mode == "resume"))

    # ---- S09f: LeftZeroIngress (31 LeftDriftChunk + 31 LeftMidChunk + LeftZeroIngress) ----
    ctx.update_progress("S09_left_prep_and_right", "left_zero_ingress", "LeftCertHelpers", 7, 8)
    ing_dir = ctx.build_root / "left-cert/ingress"
    isrc, ilib, ilog = ing_dir / "src", ing_dir / "lib", ing_dir / "logs"
    for d in (isrc, ilib, ilog):
        d.mkdir(parents=True, exist_ok=True)
    ing_env = ctx.make_clean_env([
        str(ilib), str(lc_lib), str(tlib), str(mlib), str(alib),
        str(plib), str(joined_dir), str(an_lib), str(common_lib), str(zeta_out),
    ])

    def _bracket_drift_units(lo: int, hi: int) -> int:
        return ((hi - lo) * 65 * 10**12) // (2 * lo) + 1

    drift_tasks = []
    for idx, ch in enumerate(chunks):
        cname = f"LeftZeroChunk{idx:02d}"
        dname = f"LeftDriftChunk{idx:02d}"
        dlines = [
            "module",
            "public import LeftZeroDrift",
            f"public import {cname}",
            "@[expose] public section",
            f"namespace MertensFullGrid.LeftCert.{dname}",
            "open MertensZeroReplay MertensFullGrid.LeftCert",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 4000000",
            "",
        ]
        leaf_drifts = []
        for tag, _, rows, _, _ in ch:
            d_sum = sum(_bracket_drift_units(a, b) for a, b in rows)
            leaf_drifts.append((tag, d_sum))
            dlines.append(f"private theorem leaf_{tag}_range : {cname}.leaf_{tag}_rows.all bracketInRange = true := by decide +kernel")
            dlines.append(f"private theorem leaf_{tag}_drift : ({cname}.leaf_{tag}_rows.map bracketDriftUnits).sum = {d_sum} := by decide +kernel")

        def join_drift(lo: int, hi: int) -> tuple[str, str, int]:
            if lo + 1 == hi:
                tag, d_sum = leaf_drifts[lo]
                return f"leaf_{tag}_range", f"leaf_{tag}_drift", d_sum
            mid = (lo + hi) // 2
            lr, ld, lsum = join_drift(lo, mid)
            rr, rd, rsum = join_drift(mid, hi)
            tot_d = lsum + rsum
            btag = f"b{lo}_{hi}"
            dlines.append(
                f"private theorem {btag}_range : {cname}.{btag}_rows.all bracketInRange = true := by\n"
                f"  simp only [{cname}.{btag}_rows, List.all_append, {lr}, {rr}, Bool.and_self]"
            )
            dlines.append(
                f"private theorem {btag}_drift : ({cname}.{btag}_rows.map bracketDriftUnits).sum = {tot_d} := by\n"
                f"  simp only [{cname}.{btag}_rows, List.map_append, List.sum_append, {ld}, {rd}]"
            )
            return f"{btag}_range", f"{btag}_drift", tot_d

        top_r, top_d, _ = join_drift(0, len(leaf_drifts))
        dlines.extend([
            f"theorem chunk_in_range : {cname}.rows.all bracketInRange = true := {top_r}",
            f"theorem chunk_drift_units : ({cname}.rows.map bracketDriftUnits).sum = {sum(x[1] for x in leaf_drifts)} := {top_d}",
            "#print axioms chunk_in_range",
            "#print axioms chunk_drift_units",
            f"end MertensFullGrid.LeftCert.{dname}",
            "",
        ])
        drift_tasks.append((dname, "\n".join(dlines), {
            f"MertensFullGrid.LeftCert.{dname}.chunk_in_range",
            f"MertensFullGrid.LeftCert.{dname}.chunk_drift_units",
        }))

    def build_dchunk(t):
        nm, text, exp = t
        sp = isrc / f"{nm}.lean"
        sp.write_text(text)
        ctx.compile_lean(
            "S09_left_prep_and_right", nm, sp, ilib / f"{nm}.olean", ilog / f"{nm}.log",
            isrc, ing_env, expected_thms=exp, skip_if_valid=(ctx.mode == "resume"),
        )

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(build_dchunk, drift_tasks))

    ing_script_env = dict(ing_env)
    ing_script_env["PYTHONPATH"] = f"{IN_P / 'zeros'}:{IN_P / 'remote'}:{IN_P / 'left-cert'}:{IN_P / 'fft'}"
    run_subproc_retry(
        ctx, "S09_left_prep_and_right", "left_zero_ingress",
        [str(PY), "-uB", str(IN_P / "left-cert/build_left_zero_ingress.py"), "--root", str(ctx.build_root), "--jobs", str(jobs)],
        ctx.build_root, ing_script_env, max_retries=3,
    )
    ctx.update_progress("S09_left_prep_and_right", "done", "LeftZeroIngress", 8, 8)
    return {
        "left_batches": len(entries),
        "left_chunks": len(chunks),
        "reused_shared_pairs": 43008,
        "dual_precision_narrow_pairs": 22528,
        "band256_cells": len(b256_cells),
        "poisson_units": ptot_units,
        "left_mc_mass": t_mass,
        "left_mc_curv": t_curv,
    }


def stage_left_band(ctx: D2Context, band_id: int, fft_jobs: int, light_jobs: int = 16, build_bridge: bool = False) -> dict[str, Any]:
    stage_id = {
        0: "S10_left_band0",
        1: "S11_left_band1_and_bridge",
        2: "S12_left_band2",
        3: "S13_left_band3",
        4: "S14_left_band4",
    }[band_id]

    sys.path.insert(0, str(IN_P / "left-cert"))
    sys.path.insert(0, str(IN_P / "fft"))
    rlb = load_py_module("d2_rlb", IN_P / "left-cert/replay_left_band.py")
    blbc = load_py_module("d2_blbc", IN_P / "left-cert/build_left_band_certs.py")
    from replay_fast import list_expr, powers, product, transform, twiddle_seeds, word

    _, _, lv, origin_num, center_int, cells = rlb.BANDS[band_id]
    width = 1 << lv
    n_fft = width * width
    center_num = center_int * (rlb.SCALE >> (2 * lv))
    geom_name = f"leftGeom{lv}"

    band_out = ctx.build_root / f"left-cert/band{band_id}"
    for sub in ("src", "lib", "logs", "buckets/src", "buckets/lib", "buckets/logs",
                "links/src", "links/lib", "links/logs", "fft-links/src", "fft-links/lib",
                "fft-links/logs", "cert/src", "cert/lib", "cert/logs"):
        (band_out / sub).mkdir(parents=True, exist_ok=True)

    # Clean LEAN_PATH strictly inside ctx.build_root + 8 Mathlib packages!
    b_env = ctx.make_clean_env([
        str(band_out / "cert/lib"), str(band_out / "lib"),
        str(band_out / "buckets/lib"), str(band_out / "links/lib"), str(band_out / "fft-links/lib"),
        str(ctx.build_root / "left-cert/totals/lib"),
        str(ctx.build_root / "left-cert/amps/lib"),
        str(ctx.build_root / "left-cert/mc/lib"),
        str(ctx.build_root / "left-cert/lib"),
        str(ctx.build_root / "analytic/lib"),
        str(ctx.build_root / "zeros/000001/lib"),
        str(ctx.build_root / "zeta-replay-436"),
    ])

    def comp_mod(src_dir: pathlib.Path, lib_dir: pathlib.Path, log_dir: pathlib.Path, name: str, text: str, expected: set[str]):
        sp = src_dir / f"{name}.lean"
        sp.write_text(text)
        ctx.compile_lean(
            stage_id, name, sp, lib_dir / f"{name}.olean", log_dir / f"{name}.log",
            src_dir, b_env, expected_thms=expected, skip_if_valid=(ctx.mode == "resume"),
        )

    # 0. Load D2's own brackets & amps and compute buckets
    ctx.update_progress(stage_id, "compute_buckets", "", 0, 6)
    brackets = rlb.load_brackets(ctx.build_root)
    amps = rlb.get_amps(ctx.build_root, brackets)
    bins_items, sums, origin_num_c, center_num_c = rlb.compute_buckets(band_id, brackets, amps)
    assert origin_num_c == origin_num and center_num_c == center_num

    # 1. Buckets (353 modules)
    PAIR_BIAS = 1 << 70
    PAIR_SHIFT = 1 << 71
    def pack_pair(re_i: int, im_i: int) -> int:
        return (re_i + PAIR_BIAS) + (im_i + PAIR_BIAS) * PAIR_SHIFT

    bpm = 512
    bucket_tasks = []
    for idx, b_start in enumerate(range(0, rlb.NUM_BINS, bpm)):
        b_end = min(b_start + bpm, rlb.NUM_BINS)
        mname = f"B{band_id}Bucket{idx:04d}"
        lines = [
            "module", "public import LeftBucketFast", "@[expose] public section",
            f"namespace MertensFullGrid.LeftCoeff.{mname}", "open MertensFullGrid.LeftCoeff",
            "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
            f"def originNum : Int := {origin_num}", f"def centerNum : Int := {center_num}",
        ]
        gnames, gchecks = [], []
        for g_idx, g_start in enumerate(range(b_start, b_end, 64)):
            g_end = min(g_start + 64, b_end)
            nums = []
            for m in range(g_start, g_end):
                items_m = bins_items[m]
                nums.append(str(m))
                nums.append(str(len(items_m)))
                for w_p, (re_i, im_i) in items_m:
                    nums.append(str(w_p))
                    nums.append(str(pack_pair(re_i, im_i)))
                for p in range(rlb.TERMS):
                    nums.append(str(pack_pair(sums[p][m][0], sums[p][m][1])))
            gn, cn = f"g{g_idx}", f"c{g_idx}"
            gnames.append(gn)
            gchecks.append(cn)
            lines.append(f"def {gn} : List Nat := [{', '.join(nums)}]")
            lines.append(f"private theorem {cn} : checkPackedBins originNum centerNum {gn} = true := by decide +kernel")
        lines.extend([
            f"def bins : List (Nat × List (Nat × Pair) × List Pair) := [{', '.join(f'unpackBins {g}' for g in gnames)}].flatten",
            "theorem checked : bins.all (fun (m, items, ws) => checkBinFast originNum centerNum m items ws) = true := by",
            f"  simp only [bins, List.all_flatten, List.all_cons, List.all_nil, {', '.join(f'checkPackedBins_sound {c}' for c in gchecks)}, Bool.and_self]",
            "#print axioms checked", f"end MertensFullGrid.LeftCoeff.{mname}", "",
        ])
        bucket_tasks.append((mname, "\n".join(lines), {f"MertensFullGrid.LeftCoeff.{mname}.checked"}))

    ctx.update_progress(stage_id, "buckets", "", 0, len(bucket_tasks))
    with ThreadPoolExecutor(max_workers=light_jobs) as pool:
        list(pool.map(lambda t: comp_mod(band_out / "buckets/src", band_out / "buckets/lib", band_out / "buckets/logs", *t), bucket_tasks))

    # 2. AmpLinks (353 modules)
    amplink_tasks = []
    acs = 4096
    z_cursor = 0
    for idx, b_start in enumerate(range(0, rlb.NUM_BINS, bpm)):
        b_end = min(b_start + bpm, rlb.NUM_BINS)
        cnt = sum(len(bins_items[m]) for m in range(b_start, b_end))
        z_start, z_end = z_cursor, z_cursor + cnt
        z_cursor = z_end
        b_mod = f"B{band_id}Bucket{idx:04d}"
        mname = f"B{band_id}AmpLink{idx:04d}"
        if cnt == 0:
            amp_mods, rhs = [], "[]"
        else:
            k0, k1 = z_start // acs, (z_end - 1) // acs
            amp_mods = [f"LeftAmp{k:04d}" for k in range(k0, k1 + 1)]
            off = z_start - k0 * acs
            joined = " ++ ".join(f"{am}.entries" for am in amp_mods)
            rhs = f"(({joined}).drop {off}).take {cnt}"
        lines = [
            "module", "public import LeftLinkBasics", f"public import {b_mod}",
            *(f"public import {am}" for am in amp_mods),
            "@[expose] public section", f"namespace MertensFullGrid.LeftCoeff.{mname}",
            "open MertensFullGrid.LeftCoeff", "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
            f"theorem amp_eq : bucketAmpPairs {b_mod}.bins = {rhs} := by decide +kernel",
            "#print axioms amp_eq", f"end MertensFullGrid.LeftCoeff.{mname}", "",
        ]
        amplink_tasks.append((mname, "\n".join(lines), {f"MertensFullGrid.LeftCoeff.{mname}.amp_eq"}))
    assert z_cursor == len(brackets)
    ctx.update_progress(stage_id, "amp_links", "buckets", 0, len(amplink_tasks))
    with ThreadPoolExecutor(max_workers=light_jobs) as pool:
        list(pool.map(lambda t: comp_mod(band_out / "links/src", band_out / "links/lib", band_out / "links/logs", *t), amplink_tasks))

    # 3. 2-pass integer FFT (7 moments) + horner_refs.bin
    seeds = list(twiddle_seeds(2 * lv))
    twiddles = [powers(seeds[l], 1 << l) for l in range(lv)]
    col_stride = 16
    row_stride = 8
    num_rows_needed = min(width, cells)
    horner_refs = [[0] * cells for _ in range(rlb.TERMS)]

    for p in range(rlb.TERMS):
        vec = sums[p]
        first_pass = [[(0, 0)] * width for _ in range(width)]
        col_tasks = []
        for c_start in range(0, width, col_stride):
            inputs_c, outputs_c = [], []
            for x in range(c_start, min(c_start + col_stride, width)):
                max_y = (rlb.NUM_BINS - 1 - x) // width + 1 if x < rlb.NUM_BINS else 0
                raw = [vec[x + width * y] for y in range(max_y)] + [(0, 0)] * (width - max_y)
                out = transform(raw, twiddles)
                for y, val in enumerate(out):
                    first_pass[y][x] = val
                inputs_c.append(raw)
                outputs_c.append(out)
            cname = f"B{band_id}M{p}Col{c_start:04d}"
            records_c = ["⟨" + list_expr(map(word, r)) + ",\n" + list_expr(map(word, o), array=True) + "⟩" for r, o in _zip_strict(inputs_c, outputs_c)]
            lines = [
                "module", "public import LeftGeometry", "public import LeftRowCheck",
                "@[expose] public section", f"namespace MertensFullGrid.LeftCert.{cname}",
                "open MertensFullGrid.Fast MertensFullGrid.LeftCert",
                "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
            ]
            for i, rec in enumerate(records_c):
                lines.append(f"def record{i} : ColumnData := {rec}")
                lines.append(f"theorem check{i} : ColumnData.check {geom_name} record{i} = true := by decide +kernel")
            all_recs = list_expr(f"record{i}" for i in range(len(records_c)))
            chk_proofs = ", ".join(f"check{i}" for i in range(len(records_c)))
            col_slices = [[word(outputs_c[i][j]) for i in range(len(outputs_c))] for j in range(width)]
            sub_n = width // 16
            for b in range(16):
                lines.append(f"def rt{b} : RowTree := {rlb.row_tree_expr(col_slices[b * sub_n : (b + 1) * sub_n])}")
            def merge_rt(lo_b: int, hi_b: int) -> str:
                if hi_b - lo_b == 1:
                    return f"rt{lo_b}"
                mid_b = (lo_b + hi_b) // 2
                return f"RowTree.node ({merge_rt(lo_b, mid_b)}) ({merge_rt(mid_b, hi_b)})"
            lines.extend([
                f"def rowTree : RowTree := {merge_rt(0, 16)}",
                f"def records : List ColumnData := {all_recs}",
                f"theorem records_size : records.length = {len(records_c)} := by decide +kernel",
                f"theorem checked : records.all (ColumnData.check {geom_name}) = true := by",
                f"  simp only [records, List.all_cons, {chk_proofs}, List.all_nil, Bool.and_self]",
                f"theorem transpose_ok : (rowTree.isPerfect {lv} && (rowTree.toList == transposeCols {width} (records.map (fun c => c.output.toList)))) = true := by decide +kernel",
                f"theorem slice_eq (j : Nat) (hj : j < {width}) : records.map (fun c => c.output.getD j 0) = rowTree.get {lv} j :=",
                f"  rowTree_slice_eq (d := {lv}) transpose_ok hj",
                "#print axioms records_size", "#print axioms checked", "#print axioms slice_eq",
                f"end MertensFullGrid.LeftCert.{cname}", "",
            ])
            col_tasks.append((cname, "\n".join(lines), {f"MertensFullGrid.LeftCert.{cname}.{x}" for x in ("records_size", "checked", "slice_eq")}))

        ctx.update_progress(stage_id, f"fft_col_m{p}", f"moment_{p}", p * 2, rlb.TERMS * 2)
        with ThreadPoolExecutor(max_workers=fft_jobs) as pool:
            list(pool.map(lambda t: comp_mod(band_out / "src", band_out / "lib", band_out / "logs", *t), col_tasks))

        col_imports = [t[0] for t in col_tasks]
        cols_mod = f"B{band_id}M{p}Columns"
        cols_text = "\n".join([
            "module", *(f"public import {c}" for c in col_imports),
            "@[expose] public section", f"namespace MertensFullGrid.LeftCert.{cols_mod}",
            "open MertensFullGrid.Fast MertensFullGrid.LeftCert", "set_option maxHeartbeats 0",
            f"def columns : List ColumnData := {' ++ '.join(f'{c}.records' for c in col_imports)}",
            f"theorem columns_length : columns.length = {width} := by",
            f"  simp only [columns, List.length_append, {', '.join(f'{c}.records_size' for c in col_imports)}]",
            f"theorem columns_checked : columns.all (ColumnData.check {geom_name}) = true := by",
            f"  simp only [columns, List.all_append, {', '.join(f'{c}.checked' for c in col_imports)}, Bool.and_self]",
            f"def rowRawFast (j : Nat) : List Nat := {' ++ '.join(f'{c}.rowTree.get {lv} j' for c in col_imports)}",
            f"theorem rowRawFast_eq (j : Nat) (hj : j < {width}) : columns.map (fun c => c.output.getD j 0) = rowRawFast j := by",
            "  unfold columns rowRawFast",
            f"  simp only [List.map_append, {', '.join(f'{c}.slice_eq j hj' for c in col_imports)}]",
            "#print axioms columns_length", "#print axioms columns_checked", "#print axioms rowRawFast_eq",
            f"end MertensFullGrid.LeftCert.{cols_mod}", "",
        ])
        comp_mod(band_out / "src", band_out / "lib", band_out / "logs", cols_mod, cols_text, {f"MertensFullGrid.LeftCert.{cols_mod}.{x}" for x in ("columns_length", "columns_checked", "rowRawFast_eq")})

        row_tasks = []
        for r_start in range(0, num_rows_needed, row_stride):
            r_end = min(r_start + row_stride, num_rows_needed)
            recs_r = []
            for j in range(r_start, r_end):
                step_seed = powers(seeds[-1], j + 1)[-1]
                factors = powers(step_seed, width)
                row_in = [product(w, z) for w, z in _zip_strict(factors, first_pass[j])]
                out = transform(row_in, twiddles)
                max_i = (cells - 1 - j) // width + 1
                refs = [out[i][0] for i in range(max_i)]
                for i in range(max_i):
                    horner_refs[p][j + width * i] = refs[i]
                recs_r.append((j, f"⟨{j},\n" + list_expr(map(word, out)) + ",\n" + list_expr(f"({r})" for r in refs) + "⟩"))
            rname = f"B{band_id}M{p}Row{r_start:04d}"
            lines = [
                "module", "public import LeftRowCheck", f"public import {cols_mod}",
                "@[expose] public section", f"namespace MertensFullGrid.LeftCert.{rname}",
                "open MertensFullGrid.Fast MertensFullGrid.LeftCert",
                "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
            ]
            for i, (j, rec) in enumerate(recs_r):
                lines.append(f"def record{i} : RowData := {rec}")
                lines.append(f"theorem check{i} : leftRowCheck {geom_name} {cols_mod}.columns (2^24) record{i} = true :=")
                lines.append(f"  leftRowCheck_of_fast ({cols_mod}.rowRawFast_eq {j} (by decide)) (by decide +kernel)")
            all_recs = list_expr(f"record{i}" for i in range(len(recs_r)))
            chk_proofs = ", ".join(f"check{i}" for i in range(len(recs_r)))
            lines.extend([
                f"def records : List RowData := {all_recs}",
                f"theorem checked : records.all (leftRowCheck {geom_name} {cols_mod}.columns (2^24)) = true := by",
                f"  simp only [records, List.all_cons, {chk_proofs}, List.all_nil, Bool.and_self]",
                "#print axioms checked", f"end MertensFullGrid.LeftCert.{rname}", "",
            ])
            row_tasks.append((rname, "\n".join(lines), {f"MertensFullGrid.LeftCert.{rname}.checked"}))

        ctx.update_progress(stage_id, f"fft_row_m{p}", cols_mod, p * 2 + 1, rlb.TERMS * 2)
        with ThreadPoolExecutor(max_workers=fft_jobs) as pool:
            list(pool.map(lambda t: comp_mod(band_out / "src", band_out / "lib", band_out / "logs", *t), row_tasks))

    # Write horner_refs.bin
    h_buf = bytearray(rlb.TERMS * cells * 8)
    S64 = Struct("<q")
    idx_h = 0
    for p in range(rlb.TERMS):
        for j in range(cells):
            S64.pack_into(h_buf, idx_h * 8, horner_refs[p][j])
            idx_h += 1
    refs_bin = band_out / "horner_refs.bin"
    refs_bin.write_bytes(h_buf)

    # 4. FFT Links
    per_row = width // bpm
    num_bucket_mods = (rlb.NUM_BINS + bpm - 1) // bpm
    num_nonzero_rows = (rlb.NUM_BINS + width - 1) // width
    fftlink_tasks = []
    for p in range(rlb.TERMS):
        cols_mod = f"B{band_id}M{p}Columns"
        zname = f"B{band_id}M{p}InZero"
        zlines = [
            "module", "public import LeftLinkBasics", f"public import {cols_mod}",
            "@[expose] public section", f"namespace MertensFullGrid.LeftCoeff.{zname}",
            "open MertensFullGrid.LeftCoeff MertensFullGrid.LeftCert MertensFullGrid.Fast",
            "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
            f"theorem tail_zero : {cols_mod}.columns.all (fun c => (c.input.drop {num_nonzero_rows}).all (fun w => Fast.unpack w == (0, 0))) = true := by decide +kernel",
            "#print axioms tail_zero", f"end MertensFullGrid.LeftCoeff.{zname}", "",
        ]
        fftlink_tasks.append((zname, "\n".join(zlines), {f"MertensFullGrid.LeftCoeff.{zname}.tail_zero"}))
        for y_start in range(0, num_nonzero_rows, 8):
            y_end = min(y_start + 8, num_nonzero_rows)
            mname = f"B{band_id}M{p}InLink{y_start:03d}"
            bmods = set()
            row_exprs = []
            for y in range(y_start, y_end):
                parts, row_len = [], 0
                for s in range(per_row):
                    b_idx = y * per_row + s
                    if b_idx < num_bucket_mods:
                        bm = f"B{band_id}Bucket{b_idx:04d}"
                        bmods.add(bm)
                        parts.append(f"bucketWitnesses {p} {bm}.bins")
                        row_len += min(bpm, rlb.NUM_BINS - b_idx * bpm)
                if row_len < width:
                    parts.append(f"List.replicate {width - row_len} ((0, 0) : Pair)")
                row_exprs.append((y, " ++ ".join(parts)))
            lines = [
                "module", "public import LeftLinkBasics", f"public import {cols_mod}",
                *(f"public import {bm}" for bm in sorted(bmods)),
                "@[expose] public section", f"namespace MertensFullGrid.LeftCoeff.{mname}",
                "open MertensFullGrid.LeftCoeff MertensFullGrid.LeftCert MertensFullGrid.Fast",
                "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
            ]
            exp = set()
            for k, (y, rhs) in enumerate(row_exprs):
                lines.append(f"theorem row{k}_eq : ({cols_mod}.columns.map (fun c => Fast.unpack (c.input.getD {y} 0))) = {rhs} := by decide +kernel")
                lines.append(f"#print axioms row{k}_eq")
                exp.add(f"MertensFullGrid.LeftCoeff.{mname}.row{k}_eq")
            lines.extend([f"end MertensFullGrid.LeftCoeff.{mname}", ""])
            fftlink_tasks.append((mname, "\n".join(lines), exp))
    ctx.update_progress(stage_id, "fft_links", "horner_refs.bin", 0, len(fftlink_tasks))
    with ThreadPoolExecutor(max_workers=fft_jobs) as pool:
        list(pool.map(lambda t: comp_mod(band_out / "fft-links/src", band_out / "fft-links/lib", band_out / "fft-links/logs", *t), fftlink_tasks))

    # 5. Horner checks
    max_horner = -10**30
    for j in range(cells):
        v = j - center_int
        acc = 0
        for p in reversed(range(rlb.TERMS)):
            acc = rlb.tdiv(acc * v, n_fft) + horner_refs[p][j]
        if acc > max_horner:
            max_horner = acc
    cap = max_horner
    horner_tasks = []
    for r_start in range(0, num_rows_needed, row_stride):
        r_end = min(r_start + row_stride, num_rows_needed)
        hname = f"B{band_id}Horner{r_start:04d}"
        row_mods = [f"B{band_id}M{p}Row{r_start:04d}" for p in range(rlb.TERMS)]
        lines = [
            "module", "public import LeftHornerCheck", *(f"public import {m}" for m in row_mods),
            "@[expose] public section", f"namespace MertensFullGrid.LeftCert.{hname}",
            "open MertensFullGrid.LeftCert", "set_option maxRecDepth 200000", "set_option maxHeartbeats 0",
        ]
        exp = set()
        for k in range(r_end - r_start):
            j = r_start + k
            refs_args = " ".join(f"{m}.record{k}.reference" for m in row_mods)
            lines.append(f"theorem check{k} : checkRowHorner {width} {n_fft} {center_int} 0 {cells} ({cap}) {j} {refs_args} = true := by decide +kernel")
            lines.append(f"#print axioms check{k}")
            exp.add(f"MertensFullGrid.LeftCert.{hname}.check{k}")
        lines.extend([f"end MertensFullGrid.LeftCert.{hname}", ""])
        horner_tasks.append((hname, "\n".join(lines), exp))
    ctx.update_progress(stage_id, "horner", "fft_links", 0, len(horner_tasks))
    with ThreadPoolExecutor(max_workers=light_jobs) as pool:
        list(pool.map(lambda t: comp_mod(band_out / "src", band_out / "lib", band_out / "logs", *t), horner_tasks))

    # 6. Cert Assembly via build_left_band_certs.build_band (strictly on ctx.build_root, zero R!)
    ctx.update_progress(stage_id, "cert_assembly", "horner", 0, 177)
    def patched_make_compiler(_root, _bid, src_dir, lib_dir, log_dir):
        assert str(src_dir).startswith(str(band_out))
        return lambda name, text, expected: comp_mod(src_dir, lib_dir, log_dir, name, text, expected)
    blbc.make_compiler = patched_make_compiler
    blbc.build_band(ctx.build_root, band_id, fft_jobs)

    # 7. Band1Bridge if band_id == 1
    bridge_sha = None
    if build_bridge:
        ctx.update_progress(stage_id, "Band1Bridge", "Band1Certified", 0, 1)
        b_src = band_out / "cert/src/Band1Bridge.lean"
        shutil.copy2(IN_P / "left-cert/Band1Bridge.lean", b_src)
        ctx.compile_lean(
            stage_id, "Band1Bridge", b_src, band_out / "cert/lib/Band1Bridge.olean",
            band_out / "cert/logs/Band1Bridge.log", band_out / "cert/src", b_env,
            skip_if_valid=(ctx.mode == "resume"),
        )
        bridge_sha = sha256_file(band_out / "cert/lib/Band1Bridge.olean")

    ctx.update_progress(stage_id, "done", f"Band{band_id}Certified", 1, 1)
    return {
        "band_id": band_id,
        "horner_cap": cap,
        "horner_refs_sha256": sha256_file(refs_bin),
        "band_cert_sha256": sha256_file(band_out / f"cert/lib/Band{band_id}Certified.olean"),
        "band1_bridge_sha256": bridge_sha,
    }


def build_d2_full_lean_path(build_root: pathlib.Path, stripped_lake_lp: str) -> str:
    left_cert_libs = sorted(
        str(p) for p in (build_root / "left-cert").rglob("lib")
        if p.is_dir() and len(p.relative_to(build_root / "left-cert").parts) <= 4
    )
    extra = [
        *left_cert_libs,
        str(build_root / "analytic/lib"),
        str(build_root / "middle/lib"),
        str(build_root / "fft"),
        str(build_root / "horner-lanes"),
        str(build_root / "coefficients"),
        str(build_root / "coefficient-links"),
        str(build_root / "budget"),
        str(build_root / "left/joined"),
        str(build_root / "zeros/joined"),
        str(build_root / "zeros/000001/lib"),
        str(build_root / "zeta-replay-436"),
    ]
    return ":".join([*extra, stripped_lake_lp])


def collect_d2_single_olean_arts(build_root: pathlib.Path) -> dict[str, list[list[str]]]:
    arts: dict[str, list[list[str]]] = {}
    for jpath in (
        build_root / "budget/import-arts.json",
        build_root / "zeros/joined/import-arts.json",
        build_root / "left/joined/import-arts.json",
    ):
        if jpath.is_file():
            arts.update(json.loads(jpath.read_text()))
    for ol in sorted(build_root.rglob("*.olean")):
        if ol.with_suffix(".olean.server").exists():
            continue
        parts = ol.relative_to(build_root).parts
        if "lib" in parts:
            idx = len(parts) - 1 - parts[::-1].index("lib")
            mod = ".".join(pathlib.Path(*parts[idx + 1 :]).with_suffix("").parts)
        elif parts[0] in ("zeta-replay-436", "horner-lanes", "fft", "coefficients", "coefficient-links", "budget", "zeros"):
            mod = ".".join(pathlib.Path(*parts[1:]).with_suffix("").parts)
        elif parts[0] == "left" and len(parts) >= 2 and parts[1] == "joined":
            mod = ".".join(pathlib.Path(*parts[2:]).with_suffix("").parts)
        else:
            mod = ol.stem
        if mod in ("LeftCertified", "GlobalMertensLower", "PureMathlibMertensLower"):
            continue
        arts.setdefault(mod, [[str(ol)]])
    # Verify ZERO paths outside build_root!
    for mod, plist in arts.items():
        for entry in plist:
            for fp in entry:
                assert str(fp).startswith(str(build_root)), f"Contaminated importArt {mod}: {fp}"
    return arts


def stage_s15_global_assembly(ctx: D2Context) -> dict[str, Any]:
    lc_dir = ctx.build_root / "left-cert"
    lc_src = lc_dir / "src"
    lc_lib = lc_dir / "lib"
    lc_log = lc_dir / "logs"
    for d in (lc_src, lc_lib, lc_log):
        d.mkdir(parents=True, exist_ok=True)

    full_lp = build_d2_full_lean_path(ctx.build_root, ctx.stripped_lake_lp)
    env = ctx.make_clean_env(full_lp.split(":")[:-len(ctx.kept_mathlib)])

    arts = collect_d2_single_olean_arts(ctx.build_root)
    gm_setup = lc_dir / "GlobalMertensLower.setup.json"
    gm_setup.write_text(json.dumps({
        "name": "GlobalMertensLower", "isModule": True, "importArts": arts,
        "plugins": [], "dynlibs": [], "options": {},
    }))

    # 1. LeftCertified.lean
    ctx.update_progress("S15_global_assembly", "LeftCertified", "", 0, 3)
    shutil.copy2(IN_P / "left-cert/LeftCertified.lean", lc_src / "LeftCertified.lean")
    lc_setup = lc_dir / "LeftCertified.setup.json"
    lc_setup.write_text(json.dumps({
        "name": "LeftCertified", "isModule": True, "importArts": arts,
        "plugins": [], "dynlibs": [], "options": {},
    }))
    ctx.compile_lean(
        "S15_global_assembly", "LeftCertified", lc_src / "LeftCertified.lean",
        lc_lib / "LeftCertified.olean", lc_log / "LeftCertified.log", lc_src, env,
        setup_path=lc_setup, extra_flags=["-M", "28672"],
        expected_thms={"MertensFullGrid.LeftCert.leftCertified"},
        skip_if_valid=(ctx.mode == "resume"),
    )

    # 2. GlobalMertensLower.lean
    ctx.update_progress("S15_global_assembly", "GlobalMertensLower", "LeftCertified", 1, 3)
    shutil.copy2(IN_P / "left-cert/GlobalMertensLower.lean", lc_src / "GlobalMertensLower.lean")
    ctx.compile_lean(
        "S15_global_assembly", "GlobalMertensLower", lc_src / "GlobalMertensLower.lean",
        lc_lib / "GlobalMertensLower.olean", lc_log / "GlobalMertensLower.log", lc_src, env,
        setup_path=gm_setup, extra_flags=["-M", "28672"],
        expected_thms={
            "MertensFullGrid.Global.globalChebyshevGap",
            "MertensFullGrid.Global.globalMertensStrictLower",
            "MertensFullGrid.Global.frozenWindowMertensLower",
        },
        skip_if_valid=(ctx.mode == "resume"),
    )

    # 3. PureMathlibMertensLower.lean (with optional strace on Linux verifying isolated import)
    ctx.update_progress("S15_global_assembly", "PureMathlibMertensLower", "GlobalMertensLower", 2, 3)
    shutil.copy2(IN_P / "left-cert/PureMathlibMertensLower.lean", lc_src / "PureMathlibMertensLower.lean")
    has_strace = shutil.which("strace") is not None
    pure_strace = (lc_log / "PureMathlibMertensLower.compile.strace") if has_strace else None
    ctx.compile_lean(
        "S15_global_assembly", "PureMathlibMertensLower", lc_src / "PureMathlibMertensLower.lean",
        lc_lib / "PureMathlibMertensLower.olean", lc_log / "PureMathlibMertensLower.log", lc_src, env,
        extra_flags=["-M", "28672"],
        expected_thms={
            "MertensFullGrid.PureMathlib.globalMertensStrictLower",
            "MertensFullGrid.PureMathlib.frozenWindowMertensLower",
            "MertensFullGrid.PureMathlib.globalChebyshevGap",
        },
        strace_path=pure_strace,
        skip_if_valid=False,
    )

    expected_gm_real = os.path.realpath(str(lc_lib / "GlobalMertensLower.olean"))
    if pure_strace is not None and pure_strace.is_file():
        opened_gm = []
        pat = re.compile(r'openat\([^,]+,\s*"([^"]+)",\s*([^)]+)\)\s*=\s*(\d+)')
        for line in pure_strace.read_text(errors="replace").splitlines():
            m = pat.search(line)
            if m and "GlobalMertensLower.olean" in m.group(1) and not m.group(1).endswith((".private", ".server")):
                opened_gm.append(os.path.realpath(m.group(1)))
        assert expected_gm_real in opened_gm, f"PureMathlibMertensLower did NOT import local GlobalMertensLower! opened={opened_gm}"

    ctx.update_progress("S15_global_assembly", "done", "PureMathlibMertensLower", 3, 3)
    return {
        "left_certified_sha256": sha256_file(lc_lib / "LeftCertified.olean"),
        "global_mertens_lower_sha256": sha256_file(lc_lib / "GlobalMertensLower.olean"),
        "pure_mathlib_mertens_lower_sha256": sha256_file(lc_lib / "PureMathlibMertensLower.olean"),
        "pure_opened_global_realpath": expected_gm_real,
        "strace_checked": bool(pure_strace and pure_strace.is_file()),
    }


# ---------------------------------------------------------------------------
# Small End-to-End Dry-Run Harness Validation (strictly in WORK_DIR/dryrun/)
# ---------------------------------------------------------------------------
def run_dryrun_harness() -> int:
    dr_root = WORK_DIR / "dryrun"
    if dr_root.exists():
        shutil.rmtree(dr_root)
    dr_build = dr_root / "build"
    dr_meta = dr_root / "meta"
    dr_build.mkdir(parents=True)
    dr_meta.mkdir(parents=True)

    ctx = D2Context(dr_build, dr_meta, mode="fresh", dry_run=True)
    checks = {}

    r1 = ctx.run_stage("DR_S01_preflight", 1, lambda: stage_s01_preflight(ctx), [dr_build / "left-cert/lake_lean_path.txt"])
    checks["preflight_ok"] = (r1["status"] == "ok")

    t_src = dr_build / "test_fail"
    t_lib = dr_build / "test_lib"
    t_src.mkdir(parents=True)
    t_lib.mkdir(parents=True)
    env = ctx.make_clean_env([str(t_lib)])
    good_mod = t_src / "GoodMini.lean"
    good_mod.write_text("module\npublic theorem ok_thm : 2 + 2 = 4 := rfl\n#print axioms ok_thm\n")
    r_ok = ctx.run_stage(
        "DR_S02_mini_compile", 1,
        lambda: ctx.compile_lean("DR_S02_mini_compile", "GoodMini", good_mod, t_lib / "GoodMini.olean", t_src / "GoodMini.log", t_src, env, expected_thms={"ok_thm"}),
        [t_lib / "GoodMini.olean"],
    )
    checks["mini_compile_ok"] = (r_ok["status"] == "ok")

    all_ok = all(checks.values())
    receipt = {
        "run_id": RUN_ID,
        "generated_utc": utc_now(),
        "checks": checks,
        "all_passed": all_ok,
    }
    write_json_atomic(WORK_DIR / "dryrun_receipt.json", receipt)
    print(f"[DRYRUN] all_passed={all_ok} checks={json.dumps(checks)}", flush=True)
    return 0 if all_ok else 1


def write_stages_csv(meta_dir: pathlib.Path) -> None:
    rcp_dir = meta_dir / "receipts"
    rows = []
    for p in sorted(rcp_dir.glob("S*.json")):
        d = json.loads(p.read_text())
        rows.append({
            "run_id": d.get("run_id"),
            "stage_id": d.get("stage_id"),
            "status": d.get("status"),
            "workers": d.get("workers"),
            "lean_threads": d.get("lean_threads"),
            "started_utc": d.get("started_utc"),
            "finished_utc": d.get("finished_utc"),
            "wall_s": d.get("wall_s"),
            "cg_cpu_usage_s": d.get("cg_cpu_usage_s"),
            "retries": d.get("retries"),
        })
    if rows:
        with (meta_dir / "stages.csv").open("w", newline="") as f:
            w = csv.DictWriter(f, fieldnames=list(rows[0].keys()))
            w.writeheader()
            w.writerows(rows)


def main() -> int:
    ensure_nofile()
    cpu_cnt = os.cpu_count() or 4
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("fresh", "resume"), default="fresh")
    parser.add_argument("--jobs", type=int, default=min(12, cpu_cnt), help="Worker threads for general stages")
    parser.add_argument("--fft-jobs", type=int, default=min(8, max(1, cpu_cnt // 2)), help="Worker threads for memory-intensive Band 0 FFT")
    parser.add_argument("--dry-run", action="store_true", help="Run minimal Lean preflight & compile smoke test")
    parser.add_argument("--no-verify", action="store_true", help="Skip automatic post-build verify_proof.py gate")
    args = parser.parse_args()

    if args.dry_run:
        return run_dryrun_harness()

    lock_path = WORK_DIR / "state/build.lock"
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    lock_f = lock_path.open("w")
    try:
        fcntl.flock(lock_f, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        print(f"ERROR: Another build instance holds lock {lock_path}; refusing duplicate start.", file=sys.stderr)
        return 2
    lock_f.write(f"pid={os.getpid()} utc={utc_now()}\n")
    lock_f.flush()

    meta_dir = WORK_DIR
    build_root = BUILD_DIR_DEFAULT
    ledger_path = meta_dir / "run_ledger.json"
    if ledger_path.is_file() and args.mode == "resume":
        ledger = json.loads(ledger_path.read_text())
    else:
        ledger = {
            "run_id": RUN_ID,
            "start_level": "P",
            "created_utc": utc_now(),
            "status": "RUNNING",
            "stages_completed": [],
            "sessions": [],
        }

    cg_dir = read_cgroup_dir()
    cpu0 = read_kv(cg_dir / "cpu.stat") if cg_dir else {}
    sess_m0 = time.monotonic()
    session_entry: dict[str, Any] = {
        "session_index": len(ledger["sessions"]) + 1,
        "mode": args.mode,
        "pid": os.getpid(),
        "started_utc": utc_now(),
        "status": "RUNNING",
    }
    ledger["sessions"].append(session_entry)
    ledger["status"] = "RUNNING"
    write_json_atomic(ledger_path, ledger)

    ctx = D2Context(build_root, meta_dir, mode=args.mode, dry_run=False)
    j = max(1, args.jobs)
    fj = max(1, args.fft_jobs)

    stage_specs = [
        ("S01_preflight", 1, lambda: stage_s01_preflight(ctx), [build_root / "left-cert/lake_lean_path.txt"]),
        ("S02_zeta", j, lambda: stage_s02_zeta(ctx, j), [build_root / "zeta-replay-436/Zeta/Zeros/BuildCerts.olean", build_root / "zeta-replay-436/Zeta/Zeros/BuildCertsRS.olean"]),
        ("S03_analytic_core", j, lambda: stage_s03_analytic_core(ctx, j), [build_root / "zeros/000001/lib/BracketError.olean", build_root / "analytic/lib/LeftGeometry.olean", build_root / "analytic/lib/LeftGeometryProof.olean", build_root / "analytic/lib/Conjectures/Goldbach/RHFourWheelMertensLower.olean"]),
        ("S04_middle_plan_lanes", j, lambda: stage_s04_middle_plan_lanes(ctx, j), [build_root / "horner.bin", build_root / "horner-lanes"]),
        ("S05_middle_zeros", j, lambda: stage_s05_middle_zeros(ctx, j), [build_root / "zeros/joined/MertensFullAdaptiveZeros.olean"]),
        ("S06_middle_fft_cert", j, lambda: stage_s06_middle_fft_cert(ctx, j), [build_root / "middle/lib/MiddleCertified.olean"]),
        ("S07_left_narrow_zeros", j, lambda: stage_s07_left_narrow_zeros(ctx, j), [build_root / "left/narrow/024449/manifest.json"]),
        ("S08_left_coverage_zeros", j, lambda: stage_s08_left_coverage_zeros(ctx, j), [build_root / "left/coverage/1998849/manifest.json"]),
        ("S09_left_prep_and_right", j, lambda: stage_s09_left_prep_and_right(ctx, j), [
            build_root / "left/joined/MertensLeftZeros2001052.olean",
            build_root / "left-cert/right/lib/Band256.olean",
            build_root / "left-cert/poisson/lib/LeftPoissonTotal.olean",
            build_root / "left-cert/totals/lib/LeftMCTotal.olean",
            build_root / "left-cert/lib/LeftMCBounds.olean",
            build_root / "left-cert/lib/LeftCertHelpers.olean",
            build_root / "left-cert/ingress/lib/LeftZeroIngress.olean",
        ]),
        ("S10_left_band0", fj, lambda: stage_left_band(ctx, 0, fft_jobs=fj, light_jobs=j, build_bridge=False), [build_root / "left-cert/band0/cert/lib/Band0Certified.olean", build_root / "left-cert/band0/horner_refs.bin"]),
        ("S11_left_band1_and_bridge", j, lambda: stage_left_band(ctx, 1, fft_jobs=j, light_jobs=j, build_bridge=True), [build_root / "left-cert/band1/cert/lib/Band1Certified.olean", build_root / "left-cert/band1/cert/lib/Band1Bridge.olean"]),
        ("S12_left_band2", j, lambda: stage_left_band(ctx, 2, fft_jobs=j, light_jobs=j, build_bridge=False), [build_root / "left-cert/band2/cert/lib/Band2Certified.olean"]),
        ("S13_left_band3", j, lambda: stage_left_band(ctx, 3, fft_jobs=j, light_jobs=j, build_bridge=False), [build_root / "left-cert/band3/cert/lib/Band3Certified.olean"]),
        ("S14_left_band4", j, lambda: stage_left_band(ctx, 4, fft_jobs=j, light_jobs=j, build_bridge=False), [build_root / "left-cert/band4/cert/lib/Band4Certified.olean"]),
        ("S15_global_assembly", 1, lambda: stage_s15_global_assembly(ctx), [
            build_root / "left-cert/lib/LeftCertified.olean",
            build_root / "left-cert/lib/GlobalMertensLower.olean",
            build_root / "left-cert/lib/PureMathlibMertensLower.olean",
        ]),
    ]

    final_rc = 0
    err_msg = ""
    try:
        for sid, workers, fn, outs in stage_specs:
            ctx.run_stage(sid, workers, fn, outs)
            if sid not in ledger["stages_completed"]:
                ledger["stages_completed"].append(sid)
            write_stages_csv(meta_dir)
            write_json_atomic(ledger_path, ledger)
    except Exception as exc:
        final_rc = 1
        err_msg = f"{type(exc).__name__}: {exc}"
        print(f"[BUILD FATAL] {err_msg}", file=sys.stderr, flush=True)

    wall_s = time.monotonic() - sess_m0
    cpu1 = read_kv(cg_dir / "cpu.stat") if cg_dir else {}
    session_entry.update({
        "finished_utc": utc_now(),
        "wall_s": round(wall_s, 3),
        "cg_cpu_usage_s": round((cpu1.get("usage_usec", 0) - cpu0.get("usage_usec", 0)) / 1e6, 6) if (cpu0 and cpu1) else None,
        "exit_code": final_rc,
        "status": "COMPLETED" if final_rc == 0 else "FAILED",
        "error": err_msg,
    })
    ledger["status"] = "BUILT_AWAITING_VERIFY" if final_rc == 0 else "FAILED"
    ledger["finished_utc"] = utc_now()
    write_stages_csv(meta_dir)
    write_json_atomic(ledger_path, ledger)

    if final_rc == 0 and not args.no_verify:
        v_res = subprocess.run([str(PY), "-uB", str(REPO_ROOT / "scripts/verify_proof.py")], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        (meta_dir / "verify.log").write_text(v_res.stdout)
        if v_res.returncode == 0:
            ledger["status"] = "COMPLETED"
        else:
            ledger["status"] = "VERIFY_FAILED"
            final_rc = 1
        write_json_atomic(ledger_path, ledger)

    lock_f.close()
    return final_rc


if __name__ == "__main__":
    raise SystemExit(main())
