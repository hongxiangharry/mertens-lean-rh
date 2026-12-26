"""Pure-Python Lean 4 source renderers for pre-supplied Hardy-Z zero brackets.

Contains NO zero-search, FLINT/Arb proposer, or adaptive width-planning logic.
Consumes static ordered bracket pairs `(lo, hi)` from the Release data archive
and emits Lean 4 modules checked by the Lean kernel via `MertensZeroRS` and
`BracketError`.
"""
from __future__ import annotations

SCALE = 10**8
ERROR_SCALE = 10**15
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def ceil_div(a: int, b: int) -> int:
    return (a + b - 1) // b


def phase_loss(lo: int, hi: int, *, centered: bool = False) -> int:
    """Upward-rounded paired sine score loss, for |log y| <= 33."""
    width = hi - lo
    if centered:
        width = ceil_div(width, 2)
    return ceil_div(ERROR_SCALE * (66 * lo + 4 * SCALE) * width, lo * lo)


def em_parameters(upper: int) -> tuple[int, int]:
    g = ceil_div(upper, SCALE)
    if g <= 200:
        return 26 + ceil_div(g, 4), 16
    if g <= 400:
        return 28 + ceil_div(g, 3), 16
    return 60 + ceil_div(2 * g, 5), 20


def em_candidates(lo: int, hi: int) -> list[str]:
    g = ceil_div(hi, SCALE)
    conservative = em_parameters(hi)
    if g <= 400:
        choices = [conservative]
    else:
        choices = [(30 + ceil_div(235 * g, 1000), 32), conservative]
    return [f"certify_em {lo} {hi} {cutoff} {order}" for cutoff, order in choices]


def render_batch(name: str, rows: list[tuple[int, int, str]]) -> str:
    out = [
        "module", "public import MertensZeroRS", "", "@[expose] public section", "",
        "set_option linter.unusedTactic false", "set_option linter.unreachableTactic false", "",
        f"namespace MertensZeroReplay.{name}", "", "def rows : List Bracket := [",
        ",\n".join(f"  ⟨{lo}, {hi}⟩" for lo, hi, _ in rows), "]", "",
    ]
    for i, (lo, hi, method) in enumerate(rows):
        candidates = em_candidates(lo, hi)
        if method == "rs":
            candidates.insert(0, f"certify_rs {lo} {hi}")
        proof = "first | " + " | ".join(candidates) if len(candidates) > 1 else candidates[0]
        out.extend((
            "set_option maxHeartbeats 10000000 in",
            f"private theorem root_{i} : (Bracket.mk {lo} {hi}).HasZero := by",
            f"  {proof}",
            "",
        ))
    out.extend(("theorem certified : Certificate rows := by", "  refine ⟨?_, by decide +kernel⟩", "  unfold rows"))
    out.extend(f"  refine List.forall_mem_cons.mpr ⟨root_{i}, ?_⟩" for i in range(len(rows)))
    out.extend(("  simp", "", "#print axioms certified", f"end MertensZeroReplay.{name}", ""))
    return "\n".join(out)


def render_join(shards: list[tuple[str, list[tuple[int, int]]]]) -> str:
    lines = [
        "module",
        *(f"public import {name}" for name, _ in shards),
        "",
        "@[expose] public section",
        "",
        "namespace MertensZeroReplay.MertensCertifiedZeros",
        "",
    ]

    def join(left: int, right: int):
        if right == left + 1:
            name, group = shards[left]
            return f"{name}.rows", f"{name}.certified", group[0], group[-1]
        mid = (left + right) // 2
        ls, lc, start, last = join(left, mid)
        rs, rc, head, end = join(mid, right)
        name = f"join_{left}_{right}"
        lines.extend([
            f"def {name}_rows : List Bracket := {ls} ++ {rs}",
            f"private theorem {name}_proof : Certificate {name}_rows :=",
            f"  Certificate.append_of_endpoints {lc} {rc}",
            f"    (a := ⟨{last[0]}, {last[1]}⟩) (b := ⟨{head[0]}, {head[1]}⟩)",
            "    rfl rfl (by decide)",
            "",
        ])
        return f"{name}_rows", f"{name}_proof", start, end

    row_name, proof_name, _, _ = join(0, len(shards))
    lines.extend([
        f"def rows : List Bracket := {row_name}",
        f"theorem certified : Certificate rows := {proof_name}",
        "",
        "#print axioms certified",
        "end MertensZeroReplay.MertensCertifiedZeros",
        "",
    ])
    return "\n".join(lines)


def render_error(name: str, pieces: list[tuple[str, int]]) -> str:
    """Emit Lean proofs checking fixed-point midpoint variation shard by shard."""
    head = f"""import {name}
import BracketError

namespace MertensZeroReplay.{name}

open BracketError
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
"""
    lines = [head]

    def join(left: int, right: int):
        if right == left + 1:
            shard, loss = pieces[left]
            rows = shard + ".rows"
            tag = f"p{left}"
            lines.append(f"""
private theorem {tag}_positive : ∀ r ∈ {rows}, 0 < r.lo := by
  have h : {rows}.all (fun r => decide (0 < r.lo)) = true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp h r hr)

private theorem {tag}_loss : ({rows}.map (units · true)).sum = {loss} := by
  decide +kernel
""")
            return rows, tag, loss
        mid = (left + right) // 2
        lrows, lp, ls = join(left, mid)
        rrows, rp, rs = join(mid, right)
        tag = f"join_{left}_{right}"
        rows = tag + "_rows"
        lines.append(f"""
private theorem {tag}_positive : ∀ r ∈ {rows}, 0 < r.lo := by
  intro r h
  change r ∈ {lrows} ++ {rrows} at h
  exact (List.mem_append.mp h).elim ({lp}_positive r) ({rp}_positive r)

private theorem {tag}_loss : ({rows}.map (units · true)).sum = {ls + rs} := by
  simp only [{rows}, List.map_append, List.sum_append, {lp}_loss, {rp}_loss]
""")
        return rows, tag, ls + rs

    _, tag, loss = join(0, len(pieces))
    lines.append(f"""
theorem midpoint_error_units : (rows.map (units · true)).sum = {loss} :=
  {tag}_loss

theorem midpoint_error (u : ℝ) (hu : |u| ≤ 33) :
    |(∑ i : Fin rows.length, 2 * proxy u (certified.ordinate i)) -
      ∑ i : Fin rows.length, 2 * proxy u (midpoint rows[i])| ≤ ({loss} : ℝ) / 10^15 := by
  have h := certificate_midpoint_variation certified {tag}_positive hu
  rw [midpoint_error_units] at h
  norm_num [errorScale] at h ⊢
  exact h

#print axioms midpoint_error

end MertensZeroReplay.{name}
""")
    return "\n".join(lines)
