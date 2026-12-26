import MertensInputPilot

/-! Sparse literal replay for the seven live length-128 moment columns. -/

namespace MertensAdaptive.Input.Pilot

structure LiteralColumn where
  at94 : Fixed
  at95 : Fixed
  radius94 : ℕ
  radius95 : ℕ

def literalColumn : Fin 7 → LiteralColumn :=
  ![⟨⟨-2741774826918, -20396122381384⟩, ⟨25152386097237, -20522071849162⟩, 204159, 382783⟩,
    ⟨⟨13744962295389, -14912745106152⟩, ⟨59797916428368, -12637035244463⟩, 160824, 471770⟩,
    ⟨⟨10764555918021, 15763506722396⟩, ⟨-16901786483235, 3950710104873⟩, 92431, 319597⟩,
    ⟨⟨-6713228194328, 4789475122258⟩, ⟨-18352430415922, 5183393604021⟩, 39546, 151919⟩,
    ⟨⟨-1568466896691, -2224638072407⟩, ⟨2669645181328, 1052125226122⟩, 12989, 55745⟩,
    ⟨⟨580636943196, -410010866636⟩, ⟨2066349865275, -557977432208⟩, 3429, 16652⟩,
    ⟨⟨89263989878, 126462402196⟩, ⟨-184856900947, -175165190358⟩, 755, 4192⟩]

def literalCenter (j : Fin 7) (q : ℕ) : Fixed :=
  if q = 94 then (literalColumn j).at94 else
  if q = 95 then (literalColumn j).at95 else ⟨0, 0⟩

def literalError (j : Fin 7) (q : ℕ) : ℚ :=
  if q = 94 then ((literalColumn j).radius94 : ℚ)/10^12 else
  if q = 95 then ((literalColumn j).radius95 : ℚ)/10^12 else 0

def literalInput (j : Fin 7) : Array Fixed :=
  Array.ofFn (n := length) (fun q => literalCenter j q)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem literal_checks : ∀ j : Fin 7,
    center j 94 = (literalColumn j).at94 ∧
    center j 95 = (literalColumn j).at95 ∧
    error j 94 ≤ ((literalColumn j).radius94 : ℚ)/10^12 ∧
    error j 95 ≤ ((literalColumn j).radius95 : ℚ)/10^12 := by decide +kernel

theorem literalCenter_eq (j : Fin 7) (q : ℕ) : center j q = literalCenter j q := by
  by_cases h₁ : q = 94
  · subst q
    exact (literal_checks j).1
  by_cases h₂ : q = 95
  · subst q
    exact (literal_checks j).2.1
  simp [center, literalCenter, h₁, h₂]

theorem literalError_le (j : Fin 7) (q : ℕ) : error j q ≤ literalError j q := by
  by_cases h₁ : q = 94
  · subst q
    exact (literal_checks j).2.2.1
  by_cases h₂ : q = 95
  · subst q
    exact (literal_checks j).2.2.2
  simp [error, literalError, h₁, h₂]

#print axioms literalCenter_eq
#print axioms literalError_le

end MertensAdaptive.Input.Pilot
