module

import MatrixChaos.Provider.exists_integral_frobNorm_rpow_leftBrownian_le
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.leftBrownian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `exists_integral_frobNorm_rpow_leftBrownian_le`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:95`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

variable {σS2 σΩ2 : ℝ}

/-- Proposition 2.5(iii): `sup_{t ≤ T} E[|𝐇_t|_F^q] < ∞` for all real `q` and `T < ∞`. -/
theorem exists_integral_frobNorm_rpow_leftBrownian_le (hd : 2 ≤ d) (hS : 0 ≤ σS2)
    (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β q : ℝ)
    (T : ℝ≥0) :
    ∃ C : ℝ, ∀ t ≤ T, Integrable (fun ω => frobNorm (leftBrownian hG β t ω) ^ q) P ∧
      ∫ ω, frobNorm (leftBrownian hG β t ω) ^ q ∂P ≤ C :=
  by exact MatrixChaos.Provider.exists_integral_frobNorm_rpow_leftBrownian_le hd hS hΩ hne hG β q T

end MatrixChaos
