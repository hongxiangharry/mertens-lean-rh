module
public import MertensPhase
public import MertensZeroReplay
@[expose] public section

namespace MertensKernel.Phase

open MertensFiniteZeroScore MertensZeroReplay

/-- Read the rational endpoints from the same brackets used to certify the zeros. -/
def lowerEndpoint (b : Bracket) : ℚ := (b.lo : ℚ) / 100000000

def upperEndpoint (b : Bracket) : ℚ := (b.hi : ℚ) / 100000000

theorem bracketScore_lower {brackets : List Bracket} (certificate : Certificate brackets)
    {u k : ℚ} (rows : Fin brackets.length → Row)
    (hcheck : ∀ i, (rows i).Check (lowerEndpoint brackets[i]) (upperEndpoint brackets[i]) u k)
    {y radius : ℝ} (hradius : |Real.log y - (u : ℝ)| ≤ radius) :
    ∃ F : Finset Zero,
      2 * ((∑ i, ((rows i).lower : ℝ)) - (brackets.length : ℝ) * radius) ≤
        ∑ ρ ∈ F, normalizedScore y (k : ℝ) ρ := by
  refine pairScore_lower rows hcheck ?_ certificate.strictMono.injective certificate.zeta_zero hradius
  intro i
  have h := certificate.ordinate_mem i
  simp only [Set.mem_Ioo, Bracket.lower, Bracket.upper, Enclosure.sfrac_false_div] at h
  constructor
  · simpa [lowerEndpoint] using h.1.le
  · simpa [upperEndpoint] using h.2.le

#print axioms bracketScore_lower

end MertensKernel.Phase
