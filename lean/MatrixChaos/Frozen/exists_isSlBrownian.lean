module

import MatrixChaos.Provider.exists_isSlBrownian
public import MatrixChaos.Frozen.Defs.IsSlBrownian

/-! # `exists_isSlBrownian`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:77`.

A non-vacuity theorem, not a statement of the paper. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- Non-vacuity of Definition 2.4 (not a statement of the paper): for `σ_S², σ_Ω² ≥ 0` a Brownian
motion on `sl(d)` with covariance `𝖢(σ_S², σ_Ω²)` exists. -/
theorem exists_isSlBrownian (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ IsSlBrownian P G σS2 σΩ2 :=
  by exact MatrixChaos.Provider.exists_isSlBrownian hd hS hΩ

end MatrixChaos
