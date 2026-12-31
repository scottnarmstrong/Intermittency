module

import MatrixChaos.Provider.hasLaw_log_norm_leftBrownian
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorA
public import MatrixChaos.Frozen.Defs.tensorAExp
public import MatrixChaos.Frozen.Defs.tensorB
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # `hasLaw_log_norm_leftBrownian`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:111`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Proposition 2.6(i) at a fixed time (`01-statements.tex:111`): for `e ∈ S^{d-1}` and `t ≥ 0`,
`log |𝐇_t e|` has the law `𝒩(β² a(𝖢) t, β² b(𝖢) t)`, and `E[|𝐇_t e|^p] = exp(β² A_𝖢(p) t)` for every
real `p`. -/
theorem hasLaw_log_norm_leftBrownian (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {e : Fin d → ℝ}
    (he : e ⬝ᵥ e = 1) (t : ℝ≥0) :
    HasLaw (fun ω => Real.log (euclidNorm (leftBrownian hG β t ω *ᵥ e)))
        (gaussianReal (β ^ 2 * tensorA d σS2 σΩ2 * t)
          (Real.toNNReal (β ^ 2 * tensorB d σS2 * t))) P ∧
      ∀ p : ℝ, Integrable (fun ω => euclidNorm (leftBrownian hG β t ω *ᵥ e) ^ p) P ∧
        ∫ ω, euclidNorm (leftBrownian hG β t ω *ᵥ e) ^ p ∂P =
          Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 p * t) :=
  by exact MatrixChaos.Provider.hasLaw_log_norm_leftBrownian hd hS hΩ hne hG β he t

end MatrixChaos
