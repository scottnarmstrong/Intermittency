module

import MatrixChaos.Provider.exists_isBrownianReal_log_norm_leftBrownian
public import MatrixChaos.Frozen.Defs.IsContinuousVersion
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.tensorA
public import MatrixChaos.Frozen.Defs.tensorB
public import Mathlib.Probability.BrownianMotion.Basic

/-! # `exists_isBrownianReal_log_norm_leftBrownian`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:111`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

variable {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- Proposition 2.6(i), `01-statements.tex:111` (pathwise). -/
theorem exists_isBrownianReal_log_norm_leftBrownian (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1)
    {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : IsContinuousVersion P Y (leftBrownian hG β)) :
    ∃ B : ℝ≥0 → Ω → ℝ, IsBrownianReal B P ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Real.log (euclidNorm (Y t ω *ᵥ e)) =
        β ^ 2 * tensorA d σS2 σΩ2 * t + β * Real.sqrt (tensorB d σS2) * B t ω :=
  by exact MatrixChaos.Provider.exists_isBrownianReal_log_norm_leftBrownian hd hS hΩ hne hG β he hY

end MatrixChaos
