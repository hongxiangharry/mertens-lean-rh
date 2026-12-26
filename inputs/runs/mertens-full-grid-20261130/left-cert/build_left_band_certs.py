#!/usr/bin/env python3
"""Assemble per-band certified Lean modules (B{b}BucketTotal, B{b}M{p}InputTotal, B{b}M{p}Rows, B{b}HornerTotal, Band{b}Certified)."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from replay_left_band import BANDS, NUM_BINS, TERMS

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def parse_mc_groups(root: pathlib.Path) -> list[tuple[str, list[int], list[int]]]:
    """Return list of (group_name, [amp_indices], [amp_lengths]) for LeftMCGroup00..15."""
    tdir = root / "left-cert" / "totals" / "src"
    groups = []
    for g in range(16):
        gname = f"LeftMCGroup{g:02d}"
        txt = (tdir / f"{gname}.lean").read_text()
        amps = [int(m) for m in re.findall(r"public import LeftAmp(\d{4})", txt)]
        lens = [4096 if k < 488 else 2204 for k in amps]
        groups.append((gname, amps, lens))
    return groups


def parse_amp_links(root: pathlib.Path, band_id: int) -> list[tuple[list[int], int, int]]:
    """Return list of (amp_indices, off, cnt) for B{b}AmpLink0000..0352."""
    ldir = root / "left-cert" / f"band{band_id}" / "links" / "src"
    out = []
    for idx in range(353):
        txt = (ldir / f"B{band_id}AmpLink{idx:04d}.lean").read_text()
        if "= []" in txt:
            out.append(([], 0, 0))
            continue
        amps = [int(m) for m in re.findall(r"LeftAmp(\d{4})\.entries", txt)]
        m = re.search(r"\.drop (\d+)\)\.take (\d+)", txt)
        assert m, f"Could not parse drop/take in B{band_id}AmpLink{idx:04d}"
        out.append((amps, int(m.group(1)), int(m.group(2))))
    return out


def parse_horner_cap(root: pathlib.Path, band_id: int) -> int:
    txt = (root / "left-cert" / f"band{band_id}" / "src" / f"B{band_id}Horner0000.lean").read_text()
    m = re.search(r"checkRowHorner \d+ \d+ \d+ \d+ \d+ \((-?\d+)\)", txt)
    assert m, f"Could not parse Horner cap for band {band_id}"
    return int(m.group(1))


def make_compiler(root: pathlib.Path, band_id: int, src_dir: pathlib.Path, lib_dir: pathlib.Path, log_dir: pathlib.Path):
    lean_bin = os.environ.get("LEAN_BIN", "lean")
    lake_lp = (root / "left-cert" / "lake_lean_path.txt").read_text().strip()
    bdir = root / "left-cert" / f"band{band_id}"
    lean_path = ":".join([
        str(lib_dir),
        str(bdir / "lib"),
        str(bdir / "buckets" / "lib"),
        str(bdir / "links" / "lib"),
        str(bdir / "fft-links" / "lib"),
        str(root / "left-cert" / "totals" / "lib"),
        str(root / "left-cert" / "amps" / "lib"),
        str(root / "left-cert" / "mc" / "lib"),
        str(root / "left-cert" / "lib"),
        str(root / "left-amplitude-phase" / "lib"),
        str(root / "left-amplitudes" / "lib"),
        str(root / "left-phase-drift" / "lib"),
        str(root / "left-poisson" / "lib"),
        str(root / "left-analytic" / "lib"),
        str(root / "fft-analytic" / "lib"),
        str(root / "left-screen-horner" / "lib"),
        str(root / "left-dft" / "lib"),
        str(root / "left-linked" / "lib"),
        str(root / "left-screen-grid" / "lib"),
        str(root / "analytic" / "lib"),
        lake_lp,
    ])
    env = dict(os.environ, LEAN_PATH=lean_path)

    def compile_one(name: str, text: str, expected: set[str]):
        src = src_dir / f"{name}.lean"
        olean = lib_dir / f"{name}.olean"
        log = log_dir / f"{name}.log"
        if olean.is_file() and log.is_file():
            txt = log.read_text()
            audits = re.findall(
                r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
                txt,
            )
            if {t for t, _ in audits} == expected and not any(
                {a.strip() for a in ax.split(",")} - ALLOWED_AXIOMS for _, ax in audits if ax
            ):
                return
        src.write_text(text)
        res = None
        for attempt in range(3):
            res = subprocess.run(
                [lean_bin, "-j1", f"--root={src_dir}", "-o", str(olean), str(src)],
                env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            if res.returncode == 0:
                break
            if res.stdout.strip() or attempt == 2:
                break
        log.write_text(res.stdout)
        if res.returncode != 0:
            raise RuntimeError(f"{name} failed (rc={res.returncode}):\n{res.stdout}")
        audits = re.findall(
            r"'([^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
            res.stdout,
        )
        if {t for t, _ in audits} != expected or any(
            {a.strip() for a in ax.split(",")} - ALLOWED_AXIOMS for _, ax in audits if ax
        ):
            raise RuntimeError(f"{name} axiom audit failed:\n{res.stdout}")

    return compile_one


def build_band(root: pathlib.Path, band_id: int, jobs: int) -> None:
    _, _, lv, origin_num, center_int, cells = BANDS[band_id]
    width = 1 << lv
    d = 2 * lv
    n_fft = width * width
    center_num = center_int * (1 << (60 - d))
    geom_name = f"leftGeom{lv}"
    num_nonzero_rows = (NUM_BINS + width - 1) // width  # 89 for Band 0, 177 for Bands 1-4
    per_row = width // 512  # 4 for Band 0, 2 for Bands 1-4
    pad = num_nonzero_rows * width - NUM_BINS
    horner_cap = parse_horner_cap(root, band_id)

    cdir = root / "left-cert" / f"band{band_id}" / "cert"
    src_dir = cdir / "src"
    lib_dir = cdir / "lib"
    log_dir = cdir / "logs"
    for p in (src_dir, lib_dir, log_dir):
        p.mkdir(parents=True, exist_ok=True)

    compile_one = make_compiler(root, band_id, src_dir, lib_dir, log_dir)

    mc_groups = parse_mc_groups(root)
    # Build map amp_k -> (mc_group_idx, start_offset_in_total)
    mc_starts = []
    cur = 0
    amp_to_mc: dict[int, int] = {}
    amp_start: dict[int, int] = {}
    for gi, (gname, amps, lens) in enumerate(mc_groups):
        mc_starts.append(cur)
        for k, ln in zip(amps, lens):
            amp_to_mc[k] = gi
            amp_start[k] = cur
            cur += ln
    assert cur == 2001052

    amp_links = parse_amp_links(root, band_id)
    # Compute z_start, z_end for each of the 353 bucket modules
    b_zranges: list[tuple[int, int]] = []
    zcur = 0
    for idx, (amps, off, cnt) in enumerate(amp_links):
        if cnt > 0:
            assert zcur == amp_start[amps[0]] + off, f"mismatch at idx={idx}: {zcur} vs {amp_start[amps[0]] + off}"
        b_zranges.append((zcur, zcur + cnt))
        zcur += cnt
    assert zcur == 2001052

    # ------------------------------------------------------------------
    # Stage 1: B{b}BucketGroup00..11 (32 bucket mods each, last has 1) + B{b}BucketTotal
    # ------------------------------------------------------------------
    bgrp_specs = []
    for g in range(12):
        i0 = g * 32
        i1 = min(i0 + 32, 353)
        b_start = i0 * 512
        b_cnt = min(i1 * 512, NUM_BINS) - b_start
        z_lo = b_zranges[i0][0]
        z_hi = b_zranges[i1 - 1][1]
        # Find covering MC groups
        mc_lo = 0
        while mc_lo + 1 < 16 and mc_starts[mc_lo + 1] <= z_lo:
            mc_lo += 1
        mc_hi = mc_lo
        while mc_hi + 1 < 16 and mc_starts[mc_hi + 1] < z_hi:
            mc_hi += 1
        bgrp_specs.append((g, i0, i1, b_start, b_cnt, z_lo, z_hi, mc_lo, mc_hi))

    bgrp_tasks = []
    for g, i0, i1, b_start, b_cnt, z_lo, z_hi, mc_lo, mc_hi in bgrp_specs:
        mname = f"B{band_id}BucketGroup{g:02d}"
        mc_slice = list(range(mc_lo, mc_hi + 1))
        mc_amps = [k for gi in mc_slice for k in mc_groups[gi][1]]
        lines = [
            "module",
            "public import LeftCertHelpers",
        ]
        for idx in range(i0, i1):
            lines.append(f"public import B{band_id}Bucket{idx:04d}")
            lines.append(f"public import B{band_id}AmpLink{idx:04d}")
        for gi in mc_slice:
            lines.append(f"public import LeftMCGroup{gi:02d}")
        lines += [
            "@[expose] public section",
            f"namespace MertensFullGrid.LeftCert.{mname}",
            "open MertensFullGrid.LeftCoeff MertensFullGrid.LeftCert",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
        ]
        bins_expr = " ++ ".join(f"B{band_id}Bucket{idx:04d}.bins" for idx in range(i0, i1))
        lines.append(f"def bins : List (Nat × List (Nat × Pair) × List Pair) := {bins_expr}")

        # bins_idx
        lines.append(f"theorem bins_idx : bins.map Prod.fst = List.range' {b_start} {b_cnt} := by")
        for idx in range(i0, i1):
            bs = idx * 512
            bc = min((idx + 1) * 512, NUM_BINS) - bs
            lines.append(f"  have h{idx} : B{band_id}Bucket{idx:04d}.bins.map Prod.fst = List.range' {bs} {bc} := by decide +kernel")
        lines.append("  simp only [bins, List.map_append, " + ", ".join(f"h{idx}" for idx in range(i0, i1)) + "]")
        for _ in range(i1 - i0 - 1):
            lines.append("  rw [range'_concat (by decide)]")

        # bins_chk
        lines.append(
            f"theorem bins_chk : bins.all (fun (m, items, ws) => checkBinFast ({origin_num}) ({center_num}) m items ws) = true := by"
        )
        for idx in range(i0, i1):
            lines.append(
                f"  have hc{idx} : B{band_id}Bucket{idx:04d}.bins.all (fun (m, items, ws) => checkBinFast ({origin_num}) ({center_num}) m items ws) = true := B{band_id}Bucket{idx:04d}.checked"
            )
        chks = ", ".join(f"hc{idx}" for idx in range(i0, i1))
        lines.append(f"  simp only [bins, List.all_append, {chks}, Bool.and_self]")

        # amp_eq
        mc_expr = " ++ ".join(f"LeftMCGroup{gi:02d}.entries" for gi in mc_slice)
        off_g = z_lo - mc_starts[mc_lo]
        cnt_g = z_hi - z_lo
        lines.append(f"theorem amp_eq : bucketAmpPairs bins = (({mc_expr}).drop {off_g}).take {cnt_g} := by")
        for k in mc_amps:
            ln = 4096 if k < 488 else 2204
            lines.append(f"  have hlen_{k} : LeftAmp{k:04d}.entries.length = {ln} := by decide +kernel")
        flat_amps = " ++ ".join(f"LeftAmp{k:04d}.entries" for k in mc_amps)
        mc_unfolds = ", ".join(f"LeftMCGroup{gi:02d}.entries" for gi in mc_slice)
        lines.append(f"  let flat : List (Nat × Pair) := {flat_amps}")
        lines.append(f"  have hmc : ({mc_expr}) = flat := by simp only [flat, {mc_unfolds}, List.append_assoc]")
        lines.append("  rw [hmc]")
        for idx in range(i0, i1):
            amps_i, off_i, cnt_i = amp_links[idx]
            d_i = b_zranges[idx][0] - mc_starts[mc_lo]
            if cnt_i == 0:
                lines.append(
                    f"  have ha{idx} : bucketAmpPairs B{band_id}Bucket{idx:04d}.bins = (flat.drop {d_i}).take 0 := by"
                )
                lines.append(f"    rw [B{band_id}AmpLink{idx:04d}.amp_eq]; rfl")
                continue
            pos0 = mc_amps.index(amps_i[0])
            pos1 = mc_amps.index(amps_i[-1])
            left_amps = mc_amps[:pos0]
            mid_amps = mc_amps[pos0 : pos1 + 1]
            right_amps = mc_amps[pos1 + 1 :]
            mid_expr = " ++ ".join(f"LeftAmp{k:04d}.entries" for k in mid_amps)
            lines.append(
                f"  have ha{idx} : bucketAmpPairs B{band_id}Bucket{idx:04d}.bins = (flat.drop {d_i}).take {cnt_i} := by"
            )
            lines.append(f"    rw [B{band_id}AmpLink{idx:04d}.amp_eq]")
            if not left_amps and not right_amps:
                lines.append("    rfl")
            elif left_amps and right_amps:
                L_expr = " ++ ".join(f"LeftAmp{k:04d}.entries" for k in left_amps)
                R_expr = " ++ ".join(f"LeftAmp{k:04d}.entries" for k in right_amps)
                lines.append(f"    have hsplit : flat = ({L_expr}) ++ ({mid_expr}) ++ ({R_expr}) := by simp only [flat, List.append_assoc]")
                lines.append("    rw [hsplit]")
                lines.append(f"    exact (list_slice_eq_of_prefix_suffix ({L_expr}) ({mid_expr}) ({R_expr}) {d_i} {off_i} {cnt_i}")
                lines.append(f"      (by simp only [List.length_append, {', '.join(f'hlen_{k}' for k in left_amps)}])")
                lines.append(f"      (by simp only [List.length_append, {', '.join(f'hlen_{k}' for k in mid_amps)}]; decide)).symm")
            elif left_amps:
                L_expr = " ++ ".join(f"LeftAmp{k:04d}.entries" for k in left_amps)
                lines.append(f"    have hsplit : flat = ({L_expr}) ++ ({mid_expr}) := by simp only [flat, List.append_assoc]")
                lines.append("    rw [hsplit]")
                lines.append(f"    exact (list_slice_eq_of_prefix ({L_expr}) ({mid_expr}) {d_i} {off_i} {cnt_i}")
                lines.append(f"      (by simp only [List.length_append, {', '.join(f'hlen_{k}' for k in left_amps)}])).symm")
            else:
                R_expr = " ++ ".join(f"LeftAmp{k:04d}.entries" for k in right_amps)
                lines.append(f"    have hsplit : flat = ({mid_expr}) ++ ({R_expr}) := by simp only [flat, List.append_assoc]")
                lines.append("    rw [hsplit]")
                lines.append(f"    exact (list_slice_eq_of_suffix ({mid_expr}) ({R_expr}) {d_i} {cnt_i}")
                lines.append(f"      (by simp only [List.length_append, {', '.join(f'hlen_{k}' for k in mid_amps)}]; decide)).symm")

        lines.append("  simp only [bins, bucketAmpPairs_append, " + ", ".join(f"ha{idx}" for idx in range(i0, i1)) + "]")
        if i1 - i0 > 1:
            lines.append("  simp only [List.append_assoc]")
            for idx in range(i0 + 1, i1):
                if idx < i1 - 1:
                    lines.append("  rw [← List.append_assoc, list_take_drop_fuse]")
                else:
                    lines.append("  rw [list_take_drop_fuse]")

        lines += [
            "#print axioms bins_idx",
            "#print axioms bins_chk",
            "#print axioms amp_eq",
            f"end MertensFullGrid.LeftCert.{mname}",
            "",
        ]
        bgrp_tasks.append((
            mname,
            "\n".join(lines),
            {
                f"MertensFullGrid.LeftCert.{mname}.bins_idx",
                f"MertensFullGrid.LeftCert.{mname}.bins_chk",
                f"MertensFullGrid.LeftCert.{mname}.amp_eq",
            },
        ))

    print(f"[Band {band_id} Cert] Compiling 12 bucket groups ({jobs} workers)...", flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(lambda t: compile_one(*t), bgrp_tasks))

    # B{b}BucketTotal
    btot_name = f"B{band_id}BucketTotal"
    lines = [
        "module",
        "public import LeftCertHelpers",
        "public import LeftMCTotal",
    ]
    for g in range(12):
        lines.append(f"public import B{band_id}BucketGroup{g:02d}")
    lines += [
        "@[expose] public section",
        f"namespace MertensFullGrid.LeftCert.{btot_name}",
        "open MertensFullGrid.LeftCoeff MertensFullGrid.LeftCert",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        "def allBins : List (Nat × List (Nat × Pair) × List Pair) := "
        + " ++ ".join(f"B{band_id}BucketGroup{g:02d}.bins" for g in range(12)),
        "theorem bins_idx : allBins.map Prod.fst = List.range 180250 := by",
        "  simp only [allBins, List.map_append, "
        + ", ".join(f"B{band_id}BucketGroup{g:02d}.bins_idx" for g in range(12))
        + "]",
        *["  rw [range'_concat (by decide)]" for _ in range(11)],
        "  exact (List.range_eq_range' (n := 180250)).symm",
        f"theorem bins_chk : allBins.all (fun (m, items, ws) => checkBinFast ({origin_num}) ({center_num}) m items ws) = true := by",
        "  simp only [allBins, List.all_append, "
        + ", ".join(f"B{band_id}BucketGroup{g:02d}.bins_chk" for g in range(12))
        + ", Bool.and_self]",
        "theorem amp_eq : bucketAmpPairs allBins = LeftMCTotal.entries := by",
    ]
    for g, i0, i1, b_start, b_cnt, z_lo, z_hi, mc_lo, mc_hi in bgrp_specs:
        off_g = z_lo - mc_starts[mc_lo]
        cnt_g = z_hi - z_lo
        left_mc = list(range(0, mc_lo))
        mid_mc = list(range(mc_lo, mc_hi + 1))
        right_mc = list(range(mc_hi + 1, 16))
        mid_expr = " ++ ".join(f"LeftMCGroup{gi:02d}.entries" for gi in mid_mc)
        lines.append(
            f"  have hg{g} : bucketAmpPairs B{band_id}BucketGroup{g:02d}.bins = (LeftMCTotal.entries.drop {z_lo}).take {cnt_g} := by"
        )
        lines.append(f"    rw [B{band_id}BucketGroup{g:02d}.amp_eq]")
        if left_mc and right_mc:
            L_expr = " ++ ".join(f"LeftMCGroup{gi:02d}.entries" for gi in left_mc)
            R_expr = " ++ ".join(f"LeftMCGroup{gi:02d}.entries" for gi in right_mc)
            lines.append(f"    have hs : LeftMCTotal.entries = ({L_expr}) ++ ({mid_expr}) ++ ({R_expr}) := by simp only [LeftMCTotal.entries, List.append_assoc]")
            lines.append("    rw [hs]")
            lines.append(f"    exact (list_slice_eq_of_prefix_suffix ({L_expr}) ({mid_expr}) ({R_expr}) {z_lo} {off_g} {cnt_g}")
            lines.append(f"      (by simp only [List.length_append, {', '.join(f'LeftMCGroup{gi:02d}.entries_length' for gi in left_mc)}])")
            lines.append(f"      (by simp only [List.length_append, {', '.join(f'LeftMCGroup{gi:02d}.entries_length' for gi in mid_mc)}]; decide)).symm")
        elif left_mc:
            L_expr = " ++ ".join(f"LeftMCGroup{gi:02d}.entries" for gi in left_mc)
            lines.append(f"    have hs : LeftMCTotal.entries = ({L_expr}) ++ ({mid_expr}) := by simp only [LeftMCTotal.entries, List.append_assoc]")
            lines.append("    rw [hs]")
            lines.append(f"    exact (list_slice_eq_of_prefix ({L_expr}) ({mid_expr}) {z_lo} {off_g} {cnt_g}")
            lines.append(f"      (by simp only [List.length_append, {', '.join(f'LeftMCGroup{gi:02d}.entries_length' for gi in left_mc)}])).symm")
        elif right_mc:
            R_expr = " ++ ".join(f"LeftMCGroup{gi:02d}.entries" for gi in right_mc)
            lines.append(f"    have hs : LeftMCTotal.entries = ({mid_expr}) ++ ({R_expr}) := by simp only [LeftMCTotal.entries, List.append_assoc]")
            lines.append("    rw [hs]")
            lines.append(f"    exact (list_slice_eq_of_suffix ({mid_expr}) ({R_expr}) {z_lo} {cnt_g}")
            lines.append(f"      (by simp only [List.length_append, {', '.join(f'LeftMCGroup{gi:02d}.entries_length' for gi in mid_mc)}]; decide)).symm")
        else:
            lines.append("    simp only [LeftMCTotal.entries]")

    lines.append(
        "  simp only [allBins, bucketAmpPairs_append, "
        + ", ".join(f"hg{g}" for g in range(12))
        + ", List.append_assoc]"
    )
    for g in range(1, 12):
        if g < 11:
            lines.append("  rw [← List.append_assoc, list_take_drop_fuse]")
        else:
            lines.append("  rw [list_take_drop_fuse]")
    lines += [
        "  rw [List.drop_zero, List.take_of_length_le (by rw [LeftMCTotal.entries_length])]",
        "#print axioms bins_idx",
        "#print axioms bins_chk",
        "#print axioms amp_eq",
        f"end MertensFullGrid.LeftCert.{btot_name}",
        "",
    ]
    print(f"[Band {band_id} Cert] Compiling {btot_name}...", flush=True)
    compile_one(
        btot_name,
        "\n".join(lines),
        {
            f"MertensFullGrid.LeftCert.{btot_name}.bins_idx",
            f"MertensFullGrid.LeftCert.{btot_name}.bins_chk",
            f"MertensFullGrid.LeftCert.{btot_name}.amp_eq",
        },
    )

    # ------------------------------------------------------------------
    # Stage 2: B{b}M{p}InGrp00..11 + B{b}M{p}InputTotal for p = 0..6
    # ------------------------------------------------------------------
    rows_per_grp = 32 // per_row  # 8 for Band 0, 16 for Bands 1-4
    ingrp_tasks = []
    for p in range(TERMS):
        cols_mod = f"B{band_id}M{p}Columns"
        for g in range(12):
            y0 = g * rows_per_grp
            y_cnt = 1 if g == 11 else rows_per_grp
            mname = f"B{band_id}M{p}InGrp{g:02d}"
            # Which InLink modules cover [y0, y0 + y_cnt)? (Each InLink covers 8 rows!)
            link_starts = list(range(y0, y0 + y_cnt, 8))
            lines = [
                "module",
                "public import LeftCertHelpers",
                f"public import {cols_mod}",
                f"public import B{band_id}BucketGroup{g:02d}",
            ]
            for ls in link_starts:
                lines.append(f"public import B{band_id}M{p}InLink{ls:03d}")
            lines += [
                "@[expose] public section",
                f"namespace MertensFullGrid.LeftCert.{mname}",
                "open MertensFullGrid.LeftCoeff MertensFullGrid.LeftCert MertensFullGrid.Fast",
                "set_option maxRecDepth 200000",
                "set_option maxHeartbeats 0",
            ]
            rhs = f"bucketWitnesses {p} B{band_id}BucketGroup{g:02d}.bins"
            if g == 11:
                rhs += f" ++ List.replicate {pad} ((0, 0) : Pair)"
            lines.append(
                f"theorem flat_eq : ((List.range' {y0} {y_cnt}).map (fun y => {cols_mod}.columns.map (fun c => Fast.unpack (c.input.getD y 0)))).flatten = {rhs} := by"
            )
            rw_list = []
            for ls in link_starts:
                for off in range(min(8, y0 + y_cnt - ls)):
                    rw_list.append(f"B{band_id}M{p}InLink{ls:03d}.row{off}_eq")
            lines.append(
                f"  simp only [List.range'_succ, List.range'_zero, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, {', '.join(rw_list)}, B{band_id}BucketGroup{g:02d}.bins, bucketWitnesses_append, List.append_assoc]"
            )
            lines += [
                "#print axioms flat_eq",
                f"end MertensFullGrid.LeftCert.{mname}",
                "",
            ]
            ingrp_tasks.append((mname, "\n".join(lines), {f"MertensFullGrid.LeftCert.{mname}.flat_eq"}))

    print(f"[Band {band_id} Cert] Compiling {len(ingrp_tasks)} input-link groups ({jobs} workers)...", flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(lambda t: compile_one(*t), ingrp_tasks))

    intot_tasks = []
    for p in range(TERMS):
        cols_mod = f"B{band_id}M{p}Columns"
        mname = f"B{band_id}M{p}InputTotal"
        lines = [
            "module",
            "public import LeftCertHelpers",
            f"public import {cols_mod}",
            f"public import B{band_id}M{p}InZero",
            f"public import {btot_name}",
        ]
        for g in range(12):
            lines.append(f"public import B{band_id}M{p}InGrp{g:02d}")
        lines += [
            "@[expose] public section",
            f"namespace MertensFullGrid.LeftCert.{mname}",
            "open MertensFullGrid.LeftCoeff MertensFullGrid.LeftCert MertensFullGrid.Fast",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
            f"theorem input_eq : ∀ k < {n_fft}, (leftFixedInput {width} {cols_mod}.columns k).value (2 ^ 60) = if k < 180250 then LeftCoeff.value (({btot_name}.allBins.getD k (0, [], [])).2.2.getD {p} (0, 0)) else 0 := by",
            f"  have hbins_len : {btot_name}.allBins.length = 180250 := by",
            f"    have h := congrArg List.length {btot_name}.bins_idx; simpa using h",
            f"  have hflat : ((List.range {num_nonzero_rows}).map (fun y => {cols_mod}.columns.map (fun c => Fast.unpack (c.input.getD y 0)))).flatten = bucketWitnesses {p} {btot_name}.allBins ++ List.replicate {pad} (0, 0) := by",
            f"    have hr : List.range {num_nonzero_rows} = "
            + " ++ ".join(f"List.range' {g * rows_per_grp} {1 if g == 11 else rows_per_grp}" for g in range(12))
            + " := by rw [List.range_eq_range']; " + "; ".join(["rw [range'_concat (by decide)]"] * 11),
            "    rw [hr]",
            "    simp only [List.map_append, List.flatten_append, "
            + ", ".join(f"B{band_id}M{p}InGrp{g:02d}.flat_eq" for g in range(12))
            + f", {btot_name}.allBins, bucketWitnesses_append, List.append_assoc]",
            f"  exact fftInput_eq_of_flatten {geom_name} {width} {num_nonzero_rows} {p} {cols_mod}.columns {btot_name}.allBins (by decide) {cols_mod}.columns_length {cols_mod}.columns_checked hbins_len (by decide) (by decide) B{band_id}M{p}InZero.tail_zero hflat",
            "#print axioms input_eq",
            f"end MertensFullGrid.LeftCert.{mname}",
            "",
        ]
        intot_tasks.append((mname, "\n".join(lines), {f"MertensFullGrid.LeftCert.{mname}.input_eq"}))

    print(f"[Band {band_id} Cert] Compiling 7 input totals ({jobs} workers)...", flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(lambda t: compile_one(*t), intot_tasks))

    # ------------------------------------------------------------------
    # Stage 3: B{b}M{p}RowGrp0..7 + B{b}M{p}Rows (p = 0..6) & B{b}HornerGrp0..7 + B{b}HornerTotal
    # ------------------------------------------------------------------
    row_grp_size = width // 8  # 128 for Bands 1-4, 256 for Band 0
    row_grp_tasks = []
    for p in range(TERMS):
        cols_mod = f"B{band_id}M{p}Columns"
        for g in range(8):
            r0 = g * row_grp_size
            r1 = r0 + row_grp_size
            mname = f"B{band_id}M{p}RowGrp{g}"
            lines = [
                "module",
                "public import LeftRowCheck",
                f"public import {cols_mod}",
            ]
            for r in range(r0, r1, 8):
                lines.append(f"public import B{band_id}M{p}Row{r:04d}")
            lines += [
                "@[expose] public section",
                f"namespace MertensFullGrid.LeftCert.{mname}",
                "open MertensFullGrid.Fast MertensFullGrid.LeftCert",
                "set_option maxRecDepth 200000",
                "set_option maxHeartbeats 0",
                "def rows : List RowData := "
                + " ++ ".join(f"B{band_id}M{p}Row{r:04d}.records" for r in range(r0, r1, 8)),
                f"theorem rows_length : rows.length = {row_grp_size} := by decide +kernel",
                f"theorem rows_index : rows.map RowData.index = List.range' {r0} {row_grp_size} := by decide +kernel",
                f"theorem rows_checked : rows.all (leftRowCheck {geom_name} {cols_mod}.columns (2^24)) = true := by",
                "  simp only [rows, List.all_append, "
                + ", ".join(f"B{band_id}M{p}Row{r:04d}.checked" for r in range(r0, r1, 8))
                + ", Bool.and_self]",
                "#print axioms rows_length",
                "#print axioms rows_index",
                "#print axioms rows_checked",
                f"end MertensFullGrid.LeftCert.{mname}",
                "",
            ]
            row_grp_tasks.append((
                mname,
                "\n".join(lines),
                {
                    f"MertensFullGrid.LeftCert.{mname}.rows_length",
                    f"MertensFullGrid.LeftCert.{mname}.rows_index",
                    f"MertensFullGrid.LeftCert.{mname}.rows_checked",
                },
            ))

    print(f"[Band {band_id} Cert] Compiling {len(row_grp_tasks)} row groups ({jobs} workers)...", flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(lambda t: compile_one(*t), row_grp_tasks))

    rows_tot_tasks = []
    for p in range(TERMS):
        cols_mod = f"B{band_id}M{p}Columns"
        mname = f"B{band_id}M{p}Rows"
        lines = [
            "module",
            "public import LeftCertHelpers",
            f"public import {cols_mod}",
        ]
        for g in range(8):
            lines.append(f"public import B{band_id}M{p}RowGrp{g}")
        lines += [
            "@[expose] public section",
            f"namespace MertensFullGrid.LeftCert.{mname}",
            "open MertensFullGrid.Fast MertensFullGrid.LeftCert",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
            "def rows : List RowData := " + " ++ ".join(f"B{band_id}M{p}RowGrp{g}.rows" for g in range(8)),
            f"theorem rows_length : rows.length = {width} := by",
            "  simp only [rows, List.length_append, " + ", ".join(f"B{band_id}M{p}RowGrp{g}.rows_length" for g in range(8)) + "]",
            f"theorem rows_index : rows.map RowData.index = List.range {width} := by",
            "  simp only [rows, List.map_append, " + ", ".join(f"B{band_id}M{p}RowGrp{g}.rows_index" for g in range(8)) + "]",
            *["  rw [range'_concat (by decide)]" for _ in range(7)],
            f"  exact (List.range_eq_range' (n := {width})).symm",
            f"theorem rows_checked : rows.all (leftRowCheck {geom_name} {cols_mod}.columns (2^24)) = true := by",
            "  simp only [rows, List.all_append, " + ", ".join(f"B{band_id}M{p}RowGrp{g}.rows_checked" for g in range(8)) + ", Bool.and_self]",
            "#print axioms rows_length",
            "#print axioms rows_index",
            "#print axioms rows_checked",
            f"end MertensFullGrid.LeftCert.{mname}",
            "",
        ]
        rows_tot_tasks.append((
            mname,
            "\n".join(lines),
            {
                f"MertensFullGrid.LeftCert.{mname}.rows_length",
                f"MertensFullGrid.LeftCert.{mname}.rows_index",
                f"MertensFullGrid.LeftCert.{mname}.rows_checked",
            },
        ))

    print(f"[Band {band_id} Cert] Compiling 7 row totals ({jobs} workers)...", flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(lambda t: compile_one(*t), rows_tot_tasks))

    # Horner groups
    hgrp_tasks = []
    for g in range(8):
        r0 = g * row_grp_size
        r1 = r0 + row_grp_size
        mname = f"B{band_id}HornerGrp{g}"
        lines = [
            "module",
            "public import LeftHornerCheck",
        ]
        for p in range(TERMS):
            lines.append(f"public import B{band_id}M{p}RowGrp{g}")
        for r in range(r0, r1, 8):
            lines.append(f"public import B{band_id}Horner{r:04d}")
        lines += [
            "@[expose] public section",
            f"namespace MertensFullGrid.LeftCert.{mname}",
            "open MertensFullGrid.LeftCert",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
            f"theorem ref_len_ok : B{band_id}M0RowGrp{g}.rows.all (fun row => decide ({cells} ≤ row.index + {width} * row.reference.length)) = true := by decide +kernel",
            f"theorem horner_ok : ∀ r < {row_grp_size}, checkRowHorner {width} {n_fft} {center_int} 0 {cells} ({horner_cap}) ({r0} + r) "
            + " ".join(f"(B{band_id}M{p}RowGrp{g}.rows.getD r default).reference" for p in range(TERMS))
            + " = true",
        ]
        for off in range(row_grp_size):
            r_abs = r0 + off
            rmod = (r_abs // 8) * 8
            rsub = r_abs % 8
            lines.append(f"  | {off}, _ => B{band_id}Horner{rmod:04d}.check{rsub}")
        lines.append(f"  | r + {row_grp_size}, hr => by omega")
        lines += [
            "#print axioms ref_len_ok",
            "#print axioms horner_ok",
            f"end MertensFullGrid.LeftCert.{mname}",
            "",
        ]
        hgrp_tasks.append((
            mname,
            "\n".join(lines),
            {
                f"MertensFullGrid.LeftCert.{mname}.ref_len_ok",
                f"MertensFullGrid.LeftCert.{mname}.horner_ok",
            },
        ))

    print(f"[Band {band_id} Cert] Compiling 8 Horner groups ({jobs} workers)...", flush=True)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        list(pool.map(lambda t: compile_one(*t), hgrp_tasks))

    # B{b}HornerTotal
    htot_name = f"B{band_id}HornerTotal"
    lines = [
        "module",
        "public import LeftHornerCheck",
    ]
    for p in range(TERMS):
        lines.append(f"public import B{band_id}M{p}Rows")
    for g in range(8):
        lines.append(f"public import B{band_id}HornerGrp{g}")
    lines += [
        "@[expose] public section",
        f"namespace MertensFullGrid.LeftCert.{htot_name}",
        "open MertensFullGrid.LeftCert",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        f"theorem ref_len_ok : B{band_id}M0Rows.rows.all (fun row => decide ({cells} ≤ row.index + {width} * row.reference.length)) = true := by",
        f"  simp only [B{band_id}M0Rows.rows, List.all_append, "
        + ", ".join(f"B{band_id}HornerGrp{g}.ref_len_ok" for g in range(8))
        + ", Bool.and_self]",
        f"theorem horner_ok (r : Nat) (hr : r < {width}) : checkRowHorner {width} {n_fft} {center_int} 0 {cells} ({horner_cap}) r "
        + " ".join(f"(B{band_id}M{p}Rows.rows.getD r default).reference" for p in range(TERMS))
        + " = true := by",
        "  have hgetD : ∀ (l1 l2 : List MertensFullGrid.Fast.RowData) (d : MertensFullGrid.Fast.RowData) (n : Nat), (l1 ++ l2).getD n d = if n < l1.length then l1.getD n d else l2.getD (n - l1.length) d := by",
        "    intro l1 l2 d n; by_cases h : n < l1.length",
        "    · rw [if_pos h, List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left h, List.getD_eq_getElem _ _ h]",
        "    · rw [if_neg h, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), List.getD_eq_getElem?_getD]",
    ]
    for g in range(8):
        r0 = g * row_grp_size
        r1 = r0 + row_grp_size
        if g < 7:
            lines.append(f"  by_cases h{g} : r < {r1}")
            lines.append("  · have hsub : " + f"{r0} + (r - {r0}) = r := by omega")
        else:
            lines.append(f"  have hsub : {r0} + (r - {r0}) = r := by omega")
        indent = "    " if g < 7 else "  "
        lines.append(f"{indent}have hres := B{band_id}HornerGrp{g}.horner_ok (r - {r0}) (by omega)")
        lines.append(f"{indent}rw [hsub] at hres")
        for p in range(TERMS):
            lines.append(f"{indent}have hp{p} : B{band_id}M{p}Rows.rows.getD r default = B{band_id}M{p}RowGrp{g}.rows.getD (r - {r0}) default := by")
            lines.append(f"{indent}  rw [B{band_id}M{p}Rows.rows]")
            lines.append(f"{indent}  repeat rw [hgetD]")
            lines.append(
                f"{indent}  simp only [List.length_append, "
                + ", ".join(f"B{band_id}M{p}RowGrp{k}.rows_length" for k in range(8))
                + "]"
            )
            lines.append(f"{indent}  split_ifs <;> first | rfl | omega | (congr 1; omega)")
        lines.append(f"{indent}rw [" + ", ".join(f"hp{p}" for p in range(TERMS)) + "]; exact hres")

    lines += [
        "#print axioms ref_len_ok",
        "#print axioms horner_ok",
        f"end MertensFullGrid.LeftCert.{htot_name}",
        "",
    ]
    print(f"[Band {band_id} Cert] Compiling {htot_name}...", flush=True)
    compile_one(
        htot_name,
        "\n".join(lines),
        {
            f"MertensFullGrid.LeftCert.{htot_name}.ref_len_ok",
            f"MertensFullGrid.LeftCert.{htot_name}.horner_ok",
        },
    )

    # ------------------------------------------------------------------
    # Stage 4: Band{b}Certified
    # ------------------------------------------------------------------
    bcert_name = f"Band{band_id}Certified"
    ferr_name = "transformError11" if lv == 11 else "transformError10"
    ferr_small = "transformError11_small" if lv == 11 else "transformError10_small"
    ferr_val = "1 / 100" if lv == 11 else "1 / 1000"
    enclosed_thm = "enclosedLeftDFT11" if lv == 11 else "enclosedLeftDFT10"
    geom_tw = f"leftGeom{lv}_twiddle"
    geom_cs = f"leftGeom{lv}_crossSeed"

    lines = [
        "module",
        "public import LeftMCBounds",
        "public import TiltedInterpolation",
        "import LeftCertHelpers",
        f"import {btot_name}",
        f"import {htot_name}",
    ]
    for p in range(TERMS):
        lines.append(f"import B{band_id}M{p}InputTotal")
    lines += [
        f"namespace MertensFullGrid.LeftCert.{bcert_name}",
        "open Complex MertensAdaptive MertensKernel.Phase MertensFullGrid.TiltedKernel MertensFullGrid.Fast",
        "open MertensFullGrid.LeftCoeff MertensFullGrid.LeftCert",
        "open scoped BigOperators",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 8000000",
        f"private noncomputable def fftInput (p k : ℕ) : ℂ :=",
        "  match p with",
    ]
    for p in range(TERMS):
        lines.append(f"  | {p} => (leftFixedInput {width} B{band_id}M{p}Columns.columns k).value (2 ^ 60)")
    lines += [
        "  | _ => 0",
        "private def rowAt (p r : ℕ) : RowData :=",
        "  match p with",
    ]
    for p in range(TERMS):
        lines.append(f"  | {p} => B{band_id}M{p}Rows.rows.getD r default")
    lines += [
        "  | _ => default",
        f"private noncomputable def center (j p : ℕ) : ℂ :=",
        f"  (adjustedRealOutput (rowAt p (j % {width})) (j / {width})).value (2 ^ 60)",
        f"private def ref (j p : ℕ) : ℤ :=",
        f"  (rowAt p (j % {width})).reference.getD (j / {width}) 0",
        "private theorem center_re (p : ℕ) (j : ℕ) : (center j p).re = (ref j p : ℝ) / (2 ^ 60 : ℕ) := by",
        "  simp [center, ref, adjustedRealOutput, Fixed.value]",
        f"private theorem rowAt_index (p : ℕ) (hp : p < 7) (r : ℕ) (hr : r < {width}) : (rowAt p r).index = r := by",
        f"  have hidx : ∀ (rs : List RowData), rs.map RowData.index = List.range {width} → (rs.getD r default).index = r := by",
        "    intro rs h",
        f"    have hlen : rs.length = {width} := by have := congrArg List.length h; simpa using this",
        "    rw [List.getD_eq_getElem _ _ (by omega)]",
        "    have h1 := congrArg (fun xs : List ℕ => xs[r]?) h",
        "    simp [List.getElem?_map, List.getElem?_eq_getElem (by omega : r < rs.length), List.getElem?_range hr] at h1",
        "    exact h1",
        "  match p, hp with",
    ]
    for p in range(TERMS):
        lines.append(f"  | {p}, _ => exact hidx B{band_id}M{p}Rows.rows B{band_id}M{p}Rows.rows_index")
    lines += [
        f"private theorem ref_len_gt (p : ℕ) (hp : p < 7) (j : ℕ) (hj : j < {cells}) : j / {width} < (rowAt p (j % {width})).reference.length := by",
        f"  have hr : j % {width} < {width} := Nat.mod_lt j (by decide)",
        f"  have h0len : {cells} ≤ (rowAt 0 (j % {width})).index + {width} * (rowAt 0 (j % {width})).reference.length := by",
        f"    have hlen : B{band_id}M0Rows.rows.length = {width} := B{band_id}M0Rows.rows_length",
        f"    have hall := List.all_eq_true.mp {htot_name}.ref_len_ok _ (List.getElem_mem (by omega : j % {width} < B{band_id}M0Rows.rows.length))",
        "    simp only [decide_eq_true_eq] at hall",
        f"    simpa only [rowAt, List.getD_eq_getElem _ _ (by omega : j % {width} < B{band_id}M0Rows.rows.length)] using hall",
        f"  rw [rowAt_index 0 (by decide) (j % {width}) hr] at h0len",
        f"  have hlt0 : j / {width} < (rowAt 0 (j % {width})).reference.length := by",
        f"    have hdm := Nat.div_add_mod j {width}",
        "    by_contra hge; push_neg at hge",
        f"    have hmul : {width} * (rowAt 0 (j % {width})).reference.length ≤ {width} * (j / {width}) := Nat.mul_le_mul_left {width} hge",
        "    omega",
        f"  have hcs := (checkRowHorner_sound ({htot_name}.horner_ok (j % {width}) hr)).1",
        "  match p, hp with",
        "  | 0, _ => exact hlt0",
        f"  | 1, _ => change j / {width} < (B{band_id}M1Rows.rows.getD (j % {width}) default).reference.length; rw [hcs.1]; exact hlt0",
        f"  | 2, _ => change j / {width} < (B{band_id}M2Rows.rows.getD (j % {width}) default).reference.length; rw [hcs.2.1]; exact hlt0",
        f"  | 3, _ => change j / {width} < (B{band_id}M3Rows.rows.getD (j % {width}) default).reference.length; rw [hcs.2.2.1]; exact hlt0",
        f"  | 4, _ => change j / {width} < (B{band_id}M4Rows.rows.getD (j % {width}) default).reference.length; rw [hcs.2.2.2.1]; exact hlt0",
        f"  | 5, _ => change j / {width} < (B{band_id}M5Rows.rows.getD (j % {width}) default).reference.length; rw [hcs.2.2.2.2.1]; exact hlt0",
        f"  | 6, _ => change j / {width} < (B{band_id}M6Rows.rows.getD (j % {width}) default).reference.length; rw [hcs.2.2.2.2.2]; exact hlt0",
        f"private theorem fft_err (p : ℕ) (hp : p < 7) (j : ℕ) (hj : j < {cells}) :",
        f"    ‖radixDFT (2 ^ {d}) (root {d}) (fftInput p) j - center j p‖ ≤ {ferr_val} := by",
        f"  have hr : j % {width} < {width} := Nat.mod_lt j (by decide)",
        f"  have hi : j / {width} < {width} := by",
        f"    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < {width})]; omega",
        f"  have hidx := rowAt_index p hp (j % {width}) hr",
        f"  have hre := ref_len_gt p hp j hj",
        f"  have hj_eq : (rowAt p (j % {width})).index + {width} * (j / {width}) = j := by",
        f"    rw [hidx]; have := Nat.div_add_mod j {width}; omega",
        "  match p, hp with",
    ]
    for p in range(TERMS):
        lines += [
            f"  | {p}, _ =>",
            f"    have hrc : leftRowCheck {geom_name} B{band_id}M{p}Columns.columns (2 ^ 24) (rowAt {p} (j % {width})) = true := by",
            f"      have hlen : B{band_id}M{p}Rows.rows.length = {width} := B{band_id}M{p}Rows.rows_length",
            f"      simpa only [rowAt, List.getD_eq_getElem _ _ (by omega : j % {width} < B{band_id}M{p}Rows.rows.length)] using",
            f"        List.all_eq_true.mp B{band_id}M{p}Rows.rows_checked _ (List.getElem_mem (by omega : j % {width} < B{band_id}M{p}Rows.rows.length))",
            f"    have henc := {enclosed_thm} {geom_name} B{band_id}M{p}Columns.columns (rowAt {p} (j % {width}))",
            f"      rfl rfl {geom_tw} {geom_cs} B{band_id}M{p}Columns.columns_length B{band_id}M{p}Columns.columns_checked hrc (by omega) hi hre",
            "    rw [hj_eq] at henc",
            f"    refine le_trans ?_ {ferr_small}",
            f"    have hfn : fftInput {p} = fun k => (leftFixedInput {width} B{band_id}M{p}Columns.columns k).value (2 ^ 60) := rfl",
            f"    rw [hfn, show (2 ^ {d} : ℕ) = {n_fft} by decide]",
            "    exact henc",
        ]
    lines += [
        f"private theorem horner_le (j : ℕ) (hj : j < {cells}) :",
        f"    hornerInt (2 ^ {d}) ((j : ℤ) - ({center_int} : ℤ)) 7 (ref j) ≤ {horner_cap} := by",
        f"  have hr : j % {width} < {width} := Nat.mod_lt j (by decide)",
        f"  have hcs := (checkRowHorner_sound ({htot_name}.horner_ok (j % {width}) hr)).2",
        f"  have hlt0 := ref_len_gt 0 (by decide) j hj",
        f"  have hj_eq : j % {width} + {width} * (j / {width}) = j := by have := Nat.div_add_mod j {width}; omega",
        f"  have h := hcs (j / {width}) hlt0 (by omega) (by omega)",
        "  rw [hj_eq] at h",
        "  have href_eq : refAt (B{band_id}M0Rows.rows.getD (j % {width}) default).reference (B{band_id}M1Rows.rows.getD (j % {width}) default).reference (B{band_id}M2Rows.rows.getD (j % {width}) default).reference (B{band_id}M3Rows.rows.getD (j % {width}) default).reference (B{band_id}M4Rows.rows.getD (j % {width}) default).reference (B{band_id}M5Rows.rows.getD (j % {width}) default).reference (B{band_id}M6Rows.rows.getD (j % {width}) default).reference (j / {width}) = ref j := by",
        "    funext p; match p with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl",
        f"  simpa only [href_eq, show ({n_fft} : ℕ) = 2 ^ {d} by decide, Nat.cast_ofNat] using h",
    ]
    # Replace literal {band_id} and {width} in that last line
    lines[-3] = (
        f"  have href_eq : refAt "
        + " ".join(f"(B{band_id}M{p}Rows.rows.getD (j % {width}) default).reference" for p in range(TERMS))
        + f" (j / {width}) = ref j := by"
    )

    # Now define the band-specific exported theorems!
    def emit_subband_thm(thm_name: str, lo_c: int, hi_c: int, v_max: str, r_val: str, u_lo: str, u_hi: str, out_cap: str):
        return [
            f"public theorem {thm_name} {{u : ℝ}} (hlo : {u_lo} ≤ u) (hhi : u ≤ {u_hi}) :",
            f"    signedWave leftAmp leftGamma u ≤ {out_cap} := by",
            f"  have hcert := bucket_dft_error_of_certs ({origin_num}) ({center_num}) {d} {center_int}",
            f"    (by norm_num [scale]) (by norm_num [scale]) (by decide)",
            f"    {btot_name}.allBins {btot_name}.bins_idx {btot_name}.bins_chk {btot_name}.amp_eq fftInput",
            "    (fun p hp k hk => by match p, hp with",
            *[f"      | {p}, _ => exact B{band_id}M{p}InputTotal.input_eq k hk" for p in range(TERMS)],
            "    )",
            "  dsimp only at hcert",
            "  obtain ⟨hres0, hbucket0⟩ := hcert",
            f"  have hmain := band_signedWave_upper leftAmp leftGamma _ {d} {center_int} {lo_c} {hi_c} (by omega)",
            f"    (({origin_num} : ℝ) / (scale : ℝ)) ({horner_cap}) fftInput center ref",
            f"    (vMax := {v_max}) (R := {r_val}) (massCap := 22.3) (curvCap := 1.75e12) (bucketErr := 25 / 10000) (fftErr := {ferr_val}) (u := u)",
            "    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
            f"    (fun j hjlo hjhi => by",
            "      have h1 : (j : ℝ) ≥ (" + str(lo_c) + " : ℝ) := by exact_mod_cast hjlo",
            "      have h2 : (j : ℝ) ≤ (" + str(hi_c - 1) + " : ℝ) := by exact_mod_cast (show j ≤ " + str(hi_c - 1) + " by omega)",
            "      rw [abs_le]; constructor <;> norm_num <;> linarith)",
            f"    (fun i => (mul_le_mul_of_nonneg_right (hres0 i) (by norm_num : (0 : ℝ) ≤ {v_max})).trans (by norm_num))",
            "    total_leftAmp_mass_le total_leftAmp_curv_le",
            "    (fun p hp j _ _ => hbucket0 p hp j)",
            f"    (fun p hp j _ hjhi => fft_err p hp j (by omega))",
            "    (fun p _ j _ _ => center_re p j)",
            f"    (fun j _ hjhi => horner_le j (by omega))",
            "    (by norm_num [scale]; linarith only [hlo])",
            "    (by norm_num [scale]; linarith only [hhi])",
            "  refine hmain.trans ?_",
            "  norm_num [Finset.sum_range_succ, Nat.factorial]",
            f"#print axioms {thm_name}",
        ]

    def emit_point_thm(thm_name: str, j_pt: int, v_max: str, r_val: str, out_cap: str):
        return [
            f"public theorem {thm_name} :",
            f"    signedWave leftAmp leftGamma (({origin_num} : ℝ) / (scale : ℝ) + (({j_pt} : ℝ) - ({center_int} : ℝ)) / (2 ^ {d} : ℕ)) ≤ {out_cap} := by",
            f"  have hcert := bucket_dft_error_of_certs ({origin_num}) ({center_num}) {d} {center_int}",
            f"    (by norm_num [scale]) (by norm_num [scale]) (by decide)",
            f"    {btot_name}.allBins {btot_name}.bins_idx {btot_name}.bins_chk {btot_name}.amp_eq fftInput",
            "    (fun p hp k hk => by match p, hp with",
            *[f"      | {p}, _ => exact B{band_id}M{p}InputTotal.input_eq k hk" for p in range(TERMS)],
            "    )",
            "  dsimp only at hcert",
            "  obtain ⟨hres0, hbucket0⟩ := hcert",
            f"  have hpt_horner : hornerInt (2 ^ {d}) (({j_pt} : ℤ) - ({center_int} : ℤ)) 7 (ref {j_pt}) ≤ 0 := by decide +kernel",
            f"  have hmain := point_signedWave_upper leftAmp leftGamma _ {d} {center_int} {j_pt}",
            f"    (({origin_num} : ℝ) / (scale : ℝ)) 0 fftInput (center {j_pt}) (ref {j_pt})",
            f"    (vMax := {v_max}) (R := {r_val}) (massCap := 22.3) (bucketErr := 25 / 10000) (fftErr := {ferr_val})",
            "    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)",
            "    (by norm_num)",
            f"    (fun i => (mul_le_mul_of_nonneg_right (hres0 i) (by norm_num : (0 : ℝ) ≤ {v_max})).trans (by norm_num))",
            "    total_leftAmp_mass_le",
            f"    (fun p hp => hbucket0 p hp {j_pt})",
            f"    (fun p hp => fft_err p hp {j_pt} (by decide))",
            f"    (fun p _ => center_re p {j_pt})",
            "    hpt_horner",
            "  have hnum : ((0 : ℤ) : ℝ) / (2 ^ 60 : ℕ) + (7 : ℝ) / (2 ^ 60 : ℕ) +",
            f"      (∑ p ∈ Finset.range 7, ({v_max} : ℝ) ^ p * (25 / 10000 + {ferr_val})) +",
            f"      (22.3 : ℝ) * ((({r_val} : ℝ) ^ 7 / (Nat.factorial 7 : ℝ)) / (1 - ({r_val} : ℝ) / 8)) ≤ {out_cap} := by",
            "    norm_num [Finset.sum_range_succ, Nat.factorial]",
            "  simpa only [Nat.cast_ofNat, Nat.cast_zero] using hmain.trans hnum",
            f"#print axioms {thm_name}",
        ]

    expected_bcert = set()
    if band_id == 0:
        lines += emit_subband_thm("band0_signedWave_upper", 0, 2907270, "0.347", "1.091", "27.284448", "27.977594", "0.675")
        expected_bcert.add(f"MertensFullGrid.LeftCert.{bcert_name}.band0_signedWave_upper")
    elif band_id == 1:
        u1_exact = "((32655542729125067743 : ℝ) / (scale : ℝ) + ((1046922 : ℝ) - (523461 : ℝ)) / (2 ^ 20 : ℕ))"
        lines += emit_subband_thm("band1_sub1_signedWave_upper", 159948, 523462, "0.347", "1.091", "27.977496", "28.324168", "0.900")
        lines += emit_subband_thm("band1_sub2_signedWave_upper", 523460, 1046923, "0.500", "1.572", "28.324168", u1_exact, "1.025")
        lines += emit_point_thm("band1_right_point", 1046922, "0.500", "1.572", "0.14")
        expected_bcert |= {
            f"MertensFullGrid.LeftCert.{bcert_name}.band1_sub1_signedWave_upper",
            f"MertensFullGrid.LeftCert.{bcert_name}.band1_sub2_signedWave_upper",
            f"MertensFullGrid.LeftCert.{bcert_name}.band1_right_point",
        }
    elif band_id == 2:
        u2_exact = "((33806646723783898454 : ℝ) / (scale : ℝ) + ((0 : ℝ) - (523405 : ℝ)) / (2 ^ 20 : ℕ))"
        lines += emit_subband_thm("band2_signedWave_upper", 0, 1046810, "0.500", "1.572", u2_exact, "29.821748", "0.985")
        lines += emit_point_thm("band2_left_point", 0, "0.500", "1.572", "0.14")
        expected_bcert |= {
            f"MertensFullGrid.LeftCert.{bcert_name}.band2_signedWave_upper",
            f"MertensFullGrid.LeftCert.{bcert_name}.band2_left_point",
        }
    elif band_id == 3:
        lines += emit_subband_thm("band3_signedWave_upper", 0, 1047521, "0.500", "1.572", "29.821411", "30.820403", "0.990")
        expected_bcert.add(f"MertensFullGrid.LeftCert.{bcert_name}.band3_signedWave_upper")
    elif band_id == 4:
        lines += emit_subband_thm("band4_signedWave_upper", 0, 528000, "0.252", "0.792", "30.818230", "31.321769", "1.20")
        expected_bcert.add(f"MertensFullGrid.LeftCert.{bcert_name}.band4_signedWave_upper")

    lines += [f"end MertensFullGrid.LeftCert.{bcert_name}", ""]
    print(f"[Band {band_id} Cert] Compiling {bcert_name}...", flush=True)
    compile_one(bcert_name, "\n".join(lines), expected_bcert)
    print(f"[Band {band_id} Cert] DONE! {bcert_name}.olean verified cleanly.", flush=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, required=True)
    parser.add_argument("--band", type=int, choices=(0, 1, 2, 3, 4), required=True)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    build_band(args.root.resolve(), args.band, args.jobs)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
