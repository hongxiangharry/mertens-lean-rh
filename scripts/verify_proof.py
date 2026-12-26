#!/usr/bin/env python3
"""Hard-gated Lean 4 verification script (relative-path, portable).

Checks:
  1. All 15 build stage receipts (unless `--skip-receipts`) and all 23 key
     compiled `.olean` artifacts exist in BUILD_DIR.
  2. Builds a strictly BUILD_DIR-contained `AuditRemoteGlobal.setup.json`,
     automatically relocating any external `importArts` paths from
     `left-cert/GlobalMertensLower.setup.json` into BUILD_DIR and asserting
     zero path leaks outside BUILD_DIR.
  3. `CheckFixedTypes.lean` verifies exact Mathlib-only signatures, explicit
     `RiemannHypothesis` premise, zero non-Mathlib public imports, and axioms
     strictly `[Classical.choice, Quot.sound, propext]`.
  4. `KernelReplayModule.lean` replays `PureMathlibMertensLower` plus all 13
     top-level certificate modules at `trustLevel = 0` by default (or only
     `PureMathlibMertensLower` and `GlobalMertensLower` with `--quick`).
  5. `AuditRemoteGlobal.lean` confirms 9/9 `AUDIT_OK` across the full import
     closure with zero `sorryAx` or custom axioms.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import pathlib
import re
import resource
import shutil
import subprocess
import time
from typing import Any

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
INPUTS = REPO_ROOT / "inputs"

REQUIRED_STAGES = [
    "S01_preflight", "S02_zeta", "S03_analytic_core", "S04_middle_plan_lanes",
    "S05_middle_zeros", "S06_middle_fft_cert", "S07_left_narrow_zeros",
    "S08_left_coverage_zeros", "S09_left_prep_and_right", "S10_left_band0",
    "S11_left_band1_and_bridge", "S12_left_band2", "S13_left_band3",
    "S14_left_band4", "S15_global_assembly",
]

CHECK_MODS = [
    "GlobalMertensLower",
    "LeftCertified",
    "MiddleCertified",
    "Band256",
    "Band1Bridge",
    "Band0Certified",
    "Band1Certified",
    "Band2Certified",
    "Band3Certified",
    "Band4Certified",
    "LeftMCBounds",
    "LeftZeroIngress",
    "LeftPoissonTotal",
]

REQUIRED_OLEANS = [
    "zeta-replay-436/Zeta/Zeros/BuildCerts.olean",
    "zeta-replay-436/Zeta/Zeros/BuildCertsRS.olean",
    "zeros/000001/lib/BracketError.olean",
    "analytic/lib/LeftGeometry.olean",
    "analytic/lib/Conjectures/Goldbach/RHFourWheelMertensLower.olean",
    "zeros/joined/MertensFullAdaptiveZeros.olean",
    "middle/lib/MiddleCertified.olean",
    "left/joined/MertensLeftZeros2001052.olean",
    "left-cert/right/lib/Band256.olean",
    "left-cert/right/lib/FourRoots.olean",
    "left-cert/poisson/lib/LeftPoissonTotal.olean",
    "left-cert/totals/lib/LeftMCTotal.olean",
    "left-cert/lib/LeftMCBounds.olean",
    "left-cert/ingress/lib/LeftZeroIngress.olean",
    "left-cert/band0/cert/lib/Band0Certified.olean",
    "left-cert/band1/cert/lib/Band1Certified.olean",
    "left-cert/band1/cert/lib/Band1Bridge.olean",
    "left-cert/band2/cert/lib/Band2Certified.olean",
    "left-cert/band3/cert/lib/Band3Certified.olean",
    "left-cert/band4/cert/lib/Band4Certified.olean",
    "left-cert/lib/LeftCertified.olean",
    "left-cert/lib/GlobalMertensLower.olean",
    "left-cert/lib/PureMathlibMertensLower.olean",
]

KNOWN_BUILD_SUBDIRS = (
    "left-cert/",
    "analytic/",
    "middle/",
    "fft/",
    "horner-lanes/",
    "coefficients/",
    "coefficient-links/",
    "budget/",
    "left/",
    "zeros/",
    "zeta-replay-436/",
)

TOP_MODULE_EXCLUDE_SINGLE = (
    "MiddleCertified",
    "GlobalMertensLower",
    "LeftCertified",
    "Band256",
    "PureMathlibMertensLower",
)


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def resolve_lean_bin() -> pathlib.Path:
    return pathlib.Path(os.environ.get("MERTENS_LEAN_BIN") or shutil.which("lean") or "lean")


def resolve_mathlib_lp(build_dir: pathlib.Path) -> str:
    lp_file = build_dir / "left-cert/lake_lean_path.txt"
    if lp_file.is_file():
        raw = lp_file.read_text().strip()
        parts = [d for d in raw.split(":") if d]
        if parts and all(pathlib.Path(d).is_dir() for d in parts):
            return ":".join(parts)
    raw = os.environ.get("MERTENS_MATHLIB_LEAN_PATH", "").strip()
    if raw:
        return raw
    mdir = os.environ.get("MERTENS_MATHLIB_DIR", "").strip()
    if mdir:
        lean_bin = resolve_lean_bin()
        lake_cand = lean_bin.parent / "lake"
        lake_cmd = str(lake_cand) if lake_cand.is_file() else "lake"
        res = subprocess.run(
            [lake_cmd, "env", "printenv", "LEAN_PATH"],
            cwd=mdir, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
        )
        if res.returncode == 0 and res.stdout.strip():
            dirs = [
                d for d in res.stdout.strip().split(":")
                if d and pathlib.Path(d).is_dir() and "/packages/Cli/" not in d
            ]
            if dirs:
                return ":".join(dirs)
            return res.stdout.strip()
    raise RuntimeError(
        "Could not determine Mathlib LEAN_PATH (set MERTENS_MATHLIB_LEAN_PATH or MERTENS_MATHLIB_DIR)."
    )


def build_extra_dirs(build_dir: pathlib.Path) -> list[pathlib.Path]:
    lc_root = build_dir / "left-cert"
    left_cert_libs = (
        sorted(
            p for p in lc_root.rglob("lib")
            if p.is_dir() and len(p.relative_to(lc_root).parts) <= 4
        )
        if lc_root.is_dir()
        else []
    )
    return [
        *left_cert_libs,
        build_dir / "analytic/lib",
        build_dir / "middle/lib",
        build_dir / "fft",
        build_dir / "horner-lanes",
        build_dir / "coefficients",
        build_dir / "coefficient-links",
        build_dir / "budget",
        build_dir / "left/joined",
        build_dir / "zeros/joined",
        build_dir / "zeros/000001/lib",
        build_dir / "zeta-replay-436",
    ]


def relocate_art_path(
    fp: str,
    build_dir: pathlib.Path,
    learned_prefixes: list[str],
) -> tuple[str | None, bool]:
    """Ensure `fp` resolves to an existing file strictly inside `build_dir`.

    Returns `(resolved_path, was_relocated)`. Returns `(None, False)` if the
    path cannot be located under `build_dir`.
    """
    build_root_str = str(build_dir)
    build_prefix = build_root_str.rstrip(os.sep) + os.sep

    norm_fp = os.path.normpath(fp)
    if (norm_fp == build_root_str or norm_fp.startswith(build_prefix)) and os.path.isfile(norm_fp):
        return norm_fp, False

    if os.path.isfile(norm_fp):
        real_fp = os.path.realpath(norm_fp)
        if real_fp == build_root_str or real_fp.startswith(build_prefix):
            return real_fp, False

    def try_rel(rel: str) -> str | None:
        rel_clean = rel.lstrip("/")
        if not rel_clean:
            return None
        cand = os.path.normpath(os.path.join(build_root_str, rel_clean))
        if not cand.startswith(build_prefix):
            return None
        if os.path.isfile(cand):
            return cand
        return None

    fp_posix = fp.replace("\\", "/")

    # 1) Fast path: try previously learned old root prefixes.
    for pfx in learned_prefixes:
        if fp_posix.startswith(pfx):
            hit = try_rel(fp_posix[len(pfx):])
            if hit is not None:
                return hit, True

    # 2) Match suffix after `/build/` (rightmost first).
    search_end = len(fp_posix)
    while True:
        idx = fp_posix.rfind("/build/", 0, search_end)
        if idx < 0:
            break
        rel_start = idx + len("/build/")
        hit = try_rel(fp_posix[rel_start:])
        if hit is not None:
            pfx = fp_posix[:rel_start]
            if pfx not in learned_prefixes:
                learned_prefixes.append(pfx)
            return hit, True
        search_end = idx

    # 3) Match known top-level build subdirectories (rightmost first).
    for sub in KNOWN_BUILD_SUBDIRS:
        marker = "/" + sub
        search_end = len(fp_posix)
        while True:
            idx = fp_posix.rfind(marker, 0, search_end)
            if idx < 0:
                break
            rel_start = idx + 1
            hit = try_rel(fp_posix[rel_start:])
            if hit is not None:
                pfx = fp_posix[:rel_start]
                if pfx not in learned_prefixes:
                    learned_prefixes.append(pfx)
                return hit, True
            search_end = idx
        if fp_posix.startswith(sub):
            hit = try_rel(fp_posix)
            if hit is not None:
                return hit, True

    return None, False


def audit_setup_leaks(setup_obj: dict[str, Any], build_dir: pathlib.Path) -> list[str]:
    """Verify every `importArts` path exists and resolves strictly inside `build_dir`."""
    build_root_str = os.path.realpath(str(build_dir.resolve()))
    build_prefix = build_root_str.rstrip(os.sep) + os.sep
    leaks: list[str] = []
    for mod, plist in setup_obj.get("importArts", {}).items():
        for entry in plist:
            for fp in entry:
                norm = os.path.normpath(fp)
                real = os.path.realpath(norm)
                if not (
                    (norm == build_root_str or norm.startswith(build_prefix))
                    and (real == build_root_str or real.startswith(build_prefix))
                ):
                    leaks.append(f"{mod}: outside BUILD -> {fp}")
                elif not os.path.isfile(real):
                    leaks.append(f"{mod}: missing file -> {fp}")
    return leaks


def build_audit_setup(
    build_dir: pathlib.Path,
    gm_setup_path: pathlib.Path,
    extra_dirs: list[pathlib.Path],
    out_path: pathlib.Path | None = None,
) -> tuple[dict[str, Any], int, list[str]]:
    """Build `AuditRemoteGlobal.setup.json` strictly rooted in `build_dir`.

    Relocates external `importArts` paths from `gm_setup_path`, scans
    `extra_dirs` for single-`.olean` modules (those lacking `.olean.server`,
    including `Conjectures.Goldbach.RHFourWheelMertensLower` on public-only
    relocated trees), and asserts zero path leaks outside `build_dir`.
    """
    build_resolved = build_dir.resolve()
    s_gm = json.loads(gm_setup_path.read_text())
    raw_arts = dict(s_gm.get("importArts", {}))
    for mod_full in TOP_MODULE_EXCLUDE_SINGLE:
        raw_arts.pop(mod_full, None)

    arts: dict[str, list[list[str]]] = {}
    relocated_count = 0
    unrelocated: list[str] = []
    learned_prefixes: list[str] = []

    for mod, plist in raw_arts.items():
        new_plist: list[list[str]] = []
        for entry in plist:
            new_entry: list[str] = []
            for fp in entry:
                new_fp, was_relocated = relocate_art_path(fp, build_resolved, learned_prefixes)
                if new_fp is None:
                    unrelocated.append(f"{mod}: unrelocatable path -> {fp}")
                else:
                    if was_relocated:
                        relocated_count += 1
                    new_entry.append(new_fp)
            if new_entry:
                new_plist.append(new_entry)
        if new_plist:
            arts[mod] = new_plist

    # Register every single-`.olean` module (without `.olean.server` sidecar)
    # under BUILD_DIR, including `Conjectures.Goldbach.RHFourWheelMertensLower`
    # when running against a public-only relocated artifact tree.
    build_prefix = str(build_resolved).rstrip(os.sep) + os.sep
    for p in extra_dirs:
        p_norm = p.resolve() if p.exists() else p
        if not str(p_norm).startswith(build_prefix) and str(p_norm) != str(build_resolved):
            continue
        if not p_norm.is_dir():
            continue
        for ol in sorted(p_norm.rglob("*.olean")):
            if not ol.with_suffix(".olean.server").exists():
                mod = ".".join(ol.relative_to(p_norm).with_suffix("").parts)
                if mod in TOP_MODULE_EXCLUDE_SINGLE:
                    continue
                arts.setdefault(mod, [[str(ol)]])

    setup_obj: dict[str, Any] = {
        "name": "AuditRemoteGlobal",
        "isModule": True,
        "importArts": arts,
        "plugins": [],
        "dynlibs": [],
        "options": {},
    }
    leaks = unrelocated + audit_setup_leaks(setup_obj, build_resolved)
    if leaks:
        return setup_obj, relocated_count, leaks

    assert len(audit_setup_leaks(setup_obj, build_resolved)) == 0
    if out_path is not None:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(setup_obj))
    return setup_obj, relocated_count, []


def prepare_audit_remote_global(
    build_dir: pathlib.Path,
    setup_obj: dict[str, Any],
    vtmp: pathlib.Path,
) -> tuple[pathlib.Path, pathlib.Path, str]:
    """Select verbatim or public-only staged `AuditRemoteGlobal.lean`.

    On a full build where `RHFourWheelMertensLower.olean.private` is present,
    runs `inputs/audit/AuditRemoteGlobal.lean` verbatim with `import all`.
    On a public-only relocated `.olean` tree lacking `.olean.private`, stages
    a copy in `vtmp` rewriting `import all Conjectures.Goldbach.RHFourWheelMertensLower`
    to `import Conjectures.Goldbach.RHFourWheelMertensLower`.
    """
    rh_mod = "Conjectures.Goldbach.RHFourWheelMertensLower"
    rh_priv = build_dir / "analytic/lib/Conjectures/Goldbach/RHFourWheelMertensLower.olean.private"
    rh_public_only = (rh_mod in setup_obj.get("importArts", {})) or (not rh_priv.is_file())
    orig_root = INPUTS / "audit"
    orig_lean = orig_root / "AuditRemoteGlobal.lean"
    if not rh_public_only:
        return orig_root, orig_lean, "import_all"

    old_import = "import all Conjectures.Goldbach.RHFourWheelMertensLower"
    new_import = "import Conjectures.Goldbach.RHFourWheelMertensLower"
    src = orig_lean.read_text()
    assert old_import in src, f"Expected `{old_import}` in {orig_lean}"
    staged_src = src.replace(old_import, new_import, 1)
    assert staged_src != src and old_import not in staged_src
    vtmp.mkdir(parents=True, exist_ok=True)
    staged_lean = vtmp / "AuditRemoteGlobal.lean"
    staged_lean.write_text(staged_src)
    return vtmp, staged_lean, "public_only"


def parse_args(argv: list[str] | None = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description=(
            "Hard-gated Lean 4 verification audit: CheckFixedTypes, 13+1 "
            "trustLevel=0 KernelReplayModule replay, and AuditRemoteGlobal (9/9)."
        ),
    )
    parser.add_argument(
        "--build-dir",
        type=pathlib.Path,
        default=None,
        help="Path to compiled .olean build directory (overrides MERTENS_BUILD_DIR; default: <work-dir>/build).",
    )
    parser.add_argument(
        "--work-dir",
        type=pathlib.Path,
        default=None,
        help="Path to work/output directory for logs and verify_receipt.json (overrides MERTENS_WORK_DIR; default: ./work).",
    )
    parser.add_argument(
        "--skip-receipts",
        action="store_true",
        help="Skip requiring <work-dir>/receipts/S01..S15.json (for standalone verification on a prebuilt/relocated .olean tree).",
    )
    parser.add_argument(
        "--quick",
        action="store_true",
        help="Fast mode: replay only PureMathlibMertensLower and GlobalMertensLower (default replays all 13+1 modules).",
    )
    parser.add_argument(
        "--lean-mem-mb",
        type=int,
        default=0,
        help="Optional memory limit passed as Lean `-M <MB>` (default: 0 = unset).",
    )
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    t_total_0 = time.monotonic()

    try:
        soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
        if soft < 65536:
            resource.setrlimit(resource.RLIMIT_NOFILE, (min(65536, hard), hard))
    except (ValueError, OSError):
        pass

    work_dir = (
        args.work_dir
        if args.work_dir is not None
        else pathlib.Path(os.environ.get("MERTENS_WORK_DIR") or str(REPO_ROOT / "work"))
    ).resolve()
    build_dir = (
        args.build_dir
        if args.build_dir is not None
        else pathlib.Path(os.environ.get("MERTENS_BUILD_DIR") or str(work_dir / "build"))
    ).resolve()
    lean_bin = resolve_lean_bin()
    m_flags = ["-M", str(args.lean_mem_mb)] if args.lean_mem_mb and args.lean_mem_mb > 0 else []

    errors: list[str] = []
    stage_status: dict[str, str] = {}
    if args.skip_receipts:
        for sid in REQUIRED_STAGES:
            stage_status[sid] = "SKIPPED"
    else:
        for sid in REQUIRED_STAGES:
            rp = work_dir / "receipts" / f"{sid}.json"
            if not rp.is_file():
                stage_status[sid] = "MISSING"
                errors.append(f"Missing stage receipt: {rp}")
            else:
                d = json.loads(rp.read_text())
                st = d.get("status", "UNKNOWN")
                stage_status[sid] = st
                if st != "ok":
                    errors.append(f"Stage {sid} status={st}")

    artifact_hashes: dict[str, dict[str, object]] = {}
    for rel in REQUIRED_OLEANS:
        p = build_dir / rel
        if not p.is_file():
            errors.append(f"Missing compiled artifact: {p}")
        else:
            artifact_hashes[rel] = {"bytes": p.stat().st_size, "sha256": sha256_file(p)}

    gm_setup = build_dir / "left-cert/GlobalMertensLower.setup.json"
    if not gm_setup.is_file():
        errors.append(f"Missing setup JSON: {gm_setup}")

    relocated_import_arts_count = 0
    setup_leaks_count = 0
    fixed_type_ok = False
    fixed_type_wall_s: float | None = None
    axioms_ok = False
    kernel_pure_ok = False
    kernel_global_ok = False
    kernel_13_ok: bool | None = None if args.quick else False
    kernel_replay_results: dict[str, dict[str, Any]] = {}
    audit_global_ok = False
    audit_global_ok_count = 0
    audit_global_wall_s: float | None = None
    audit_rh_four_wheel_import_mode: str | None = None

    if not errors:
        mathlib_lp = resolve_mathlib_lp(build_dir)
        extra_dirs = build_extra_dirs(build_dir)
        full_lp = ":".join([*(str(p) for p in extra_dirs), mathlib_lp])
        lean_parent = str(lean_bin.parent)
        path_prefix = f"{lean_parent}:" if lean_parent not in ("", ".") else ""
        env = {"LEAN_PATH": full_lp, "PATH": f"{path_prefix}{os.environ.get('PATH', '/usr/bin:/bin')}"}

        vtmp = work_dir / "verify_work"
        vtmp.mkdir(parents=True, exist_ok=True)

        # 1) Build AuditRemoteGlobal.setup.json strictly inside build_dir
        audit_setup = vtmp / "AuditRemoteGlobal.setup.json"
        setup_obj, relocated_import_arts_count, setup_leaks = build_audit_setup(
            build_dir, gm_setup, extra_dirs, out_path=audit_setup
        )
        setup_leaks_count = len(setup_leaks)
        if setup_leaks_count > 0:
            errors.append(
                f"Setup JSON path leak/missing artifact check failed ({setup_leaks_count} issue(s)): "
                + "; ".join(setup_leaks[:5])
            )
        else:
            print(
                f"[verify] Setup ready: relocated_import_arts={relocated_import_arts_count}, setup_leaks=0",
                flush=True,
            )

            # 2) CheckFixedTypes.lean (Mathlib-only signature, explicit RH, axioms)
            print("[verify] Running CheckFixedTypes.lean ...", flush=True)
            t0 = time.monotonic()
            chk_lean = INPUTS / "audit/CheckFixedTypes.lean"
            r_fix = subprocess.run(
                [str(lean_bin), "-j1", *m_flags, f"--root={INPUTS / 'audit'}", str(chk_lean)],
                cwd=vtmp, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            fixed_type_wall_s = round(time.monotonic() - t0, 3)
            (vtmp / "fixed_types.log").write_text(r_fix.stdout)
            fixed_lines = re.findall(r"FIXED_TYPE_OK .*", r_fix.stdout)
            fixed_type_ok = (
                r_fix.returncode == 0
                and "PUBLIC_IMPORT_CLOSURE_OK" in r_fix.stdout
                and len(fixed_lines) == 3
                and all(
                    "isDefEq=true" in ln
                    and "rh_present=true" in ln
                    and "non_mathlib_in_type=0" in ln
                    for ln in fixed_lines
                )
            )
            axioms_ok = (
                len(fixed_lines) == 3
                and all("axioms=[Classical.choice, Quot.sound, propext]" in ln for ln in fixed_lines)
            )
            print(
                f"[verify]   CheckFixedTypes -> {'OK' if (fixed_type_ok and axioms_ok) else 'FAIL'} "
                f"({fixed_type_wall_s:.2f}s, rc={r_fix.returncode})",
                flush=True,
            )
            if not fixed_type_ok:
                errors.append(f"Fixed-type check failed (rc={r_fix.returncode})")
            if not axioms_ok:
                errors.append("Axioms check failed on PureMathlibMertensLower")

            # 3) KernelReplayModule at trustLevel = 0 (default: 13+1 modules; --quick: 2 modules)
            kr_lean = INPUTS / "audit/KernelReplayModule.lean"
            replay_mods = (
                ["PureMathlibMertensLower", "GlobalMertensLower"]
                if args.quick
                else ["PureMathlibMertensLower", *CHECK_MODS]
            )
            for idx, mod in enumerate(replay_mods, 1):
                print(
                    f"[verify] KernelReplayModule ({idx}/{len(replay_mods)}): {mod} ...",
                    flush=True,
                )
                t0 = time.monotonic()
                r_kr = subprocess.run(
                    [str(lean_bin), "-j1", *m_flags, "--run", str(kr_lean), str(audit_setup), mod],
                    cwd=vtmp, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                )
                wall_s = round(time.monotonic() - t0, 3)
                log_path = vtmp / f"kr_{mod}.log"
                log_path.write_text(r_kr.stdout)
                ok = (r_kr.returncode == 0 and f"KERNEL_REPLAY_OK {mod}" in r_kr.stdout)
                m_sum = re.search(rf"KERNEL_REPLAY_OK {re.escape(mod)}[^\n]*", r_kr.stdout)
                kernel_replay_results[mod] = {
                    "ok": ok,
                    "returncode": r_kr.returncode,
                    "wall_s": wall_s,
                    "log_path": str(log_path),
                    "summary": m_sum.group(0) if m_sum else "",
                }
                print(
                    f"[verify]   {mod} -> {'OK' if ok else 'FAIL'} ({wall_s:.2f}s, rc={r_kr.returncode})",
                    flush=True,
                )
                if not ok:
                    errors.append(f"KernelReplayModule failed on {mod} (rc={r_kr.returncode})")

            kernel_pure_ok = bool(kernel_replay_results.get("PureMathlibMertensLower", {}).get("ok", False))
            kernel_global_ok = bool(kernel_replay_results.get("GlobalMertensLower", {}).get("ok", False))
            if not args.quick:
                kernel_13_ok = all(
                    bool(kernel_replay_results.get(m, {}).get("ok", False)) for m in CHECK_MODS
                )

            # 4) Full AuditRemoteGlobal.lean (9/9 AUDIT_OK, zero forbidden constants)
            audit_root, audit_lean, audit_rh_four_wheel_import_mode = prepare_audit_remote_global(
                build_dir, setup_obj, vtmp
            )
            print(
                f"[verify] Running AuditRemoteGlobal.lean (mode={audit_rh_four_wheel_import_mode}) ...",
                flush=True,
            )
            t0 = time.monotonic()
            r_au = subprocess.run(
                [
                    str(lean_bin), "-j1", *m_flags,
                    f"--setup={audit_setup}",
                    f"--root={audit_root}",
                    str(audit_lean),
                ],
                cwd=vtmp, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            audit_global_wall_s = round(time.monotonic() - t0, 3)
            (vtmp / "audit_remote_global.log").write_text(r_au.stdout)
            audit_global_ok_count = len(re.findall(r"^AUDIT_OK ", r_au.stdout, re.M))
            audit_global_ok = (r_au.returncode == 0 and audit_global_ok_count == 9)
            print(
                f"[verify]   AuditRemoteGlobal -> {'OK' if audit_global_ok else 'FAIL'} "
                f"({audit_global_ok_count}/9, {audit_global_wall_s:.2f}s, rc={r_au.returncode})",
                flush=True,
            )
            if not audit_global_ok:
                errors.append(
                    f"AuditRemoteGlobal failed (rc={r_au.returncode}, AUDIT_OK={audit_global_ok_count}/9)"
                )

    kernel_replay_wall_sum_s = round(
        sum(float(r["wall_s"]) for r in kernel_replay_results.values()), 3
    )
    total_wall_s = round(time.monotonic() - t_total_0, 3)

    all_passed = (
        len(errors) == 0
        and setup_leaks_count == 0
        and fixed_type_ok
        and axioms_ok
        and kernel_pure_ok
        and kernel_global_ok
        and (True if args.quick else bool(kernel_13_ok))
        and audit_global_ok
    )
    receipt = {
        "verified_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "build_dir": str(build_dir),
        "work_dir": str(work_dir),
        "skip_receipts": bool(args.skip_receipts),
        "quick_mode": bool(args.quick),
        "lean_mem_mb": int(args.lean_mem_mb),
        "all_passed": all_passed,
        "stage_status": stage_status,
        "relocated_import_arts_count": relocated_import_arts_count,
        "setup_leaks_count": setup_leaks_count,
        "fixed_type_ok": fixed_type_ok,
        "fixed_type_wall_s": fixed_type_wall_s,
        "axioms_ok": axioms_ok,
        "kernel_pure_ok": kernel_pure_ok,
        "kernel_global_ok": kernel_global_ok,
        "kernel_13_ok": kernel_13_ok,
        "kernel_replay_wall_sum_s": kernel_replay_wall_sum_s,
        "kernel_replay_results": kernel_replay_results,
        "audit_global_ok": audit_global_ok,
        "audit_global_ok_count": audit_global_ok_count,
        "audit_global_wall_s": audit_global_wall_s,
        "audit_rh_four_wheel_import_mode": audit_rh_four_wheel_import_mode,
        "total_wall_s": total_wall_s,
        "errors": errors,
        "artifact_hashes": artifact_hashes,
    }
    work_dir.mkdir(parents=True, exist_ok=True)
    (work_dir / "verify_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(
        json.dumps(
            {
                "all_passed": all_passed,
                "quick_mode": bool(args.quick),
                "skip_receipts": bool(args.skip_receipts),
                "relocated_import_arts_count": relocated_import_arts_count,
                "setup_leaks_count": setup_leaks_count,
                "fixed_type_ok": fixed_type_ok,
                "axioms_ok": axioms_ok,
                "kernel_pure_ok": kernel_pure_ok,
                "kernel_global_ok": kernel_global_ok,
                "kernel_13_ok": kernel_13_ok,
                "audit_global_ok": audit_global_ok,
                "audit_rh_four_wheel_import_mode": audit_rh_four_wheel_import_mode,
                "kernel_replay_wall_sum_s": kernel_replay_wall_sum_s,
                "total_wall_s": total_wall_s,
                "errors": errors,
            },
            indent=2,
        )
    )
    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
