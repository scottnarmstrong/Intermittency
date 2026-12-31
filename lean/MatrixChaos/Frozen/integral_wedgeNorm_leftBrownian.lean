module

import MatrixChaos.Provider.integral_wedgeNorm_leftBrownian
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.lambdaS
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorC
public import MatrixChaos.Frozen.Defs.wedgeNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `integral_wedgeNorm_leftBrownian`

Source: *Matrix multiplicative chaos*, `sections/09-pf-energy.tex:60-63`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Lemma 9.2 (09:60–63), in the standing assumptions of Section 9 (`σ_S² > 0`, `β ≠ 0`): for
orthonormal `e_1, e_2`, `E[|𝐇_t e_1 ∧ 𝐇_t e_2|] = exp((c(𝖢) - 2 λ_S) β² t)` for `t ≥ 0`. -/
theorem integral_wedgeNorm_leftBrownian (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    (hG : IsSlBrownian P G σS2 σΩ2) {β : ℝ} (hβ : β ≠ 0) {e : Fin 2 → Fin d → ℝ}
    (he : ∀ a b, e a ⬝ᵥ e b = if a = b then 1 else 0) (t : ℝ≥0) :
    Integrable (fun ω => wedgeNorm fun a => leftBrownian hG β t ω *ᵥ e a) P ∧
      ∫ ω, wedgeNorm (fun a => leftBrownian hG β t ω *ᵥ e a) ∂P =
        Real.exp ((tensorC σS2 σΩ2 - 2 * lambdaS d σS2) * β ^ 2 * t) :=
  by exact MatrixChaos.Provider.integral_wedgeNorm_leftBrownian hd hS hΩ hG hβ he t

end MatrixChaos
