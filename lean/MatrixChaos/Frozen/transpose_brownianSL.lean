module

import MatrixChaos.Provider.transpose_brownianSL
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.leftBrownian

/-! # `transpose_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:94`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(ii), third sentence, in this form: `𝐆ᵗ` is a Brownian motion on `sl(d)` with
covariance `Ĉ`, and `𝐅_tᵗ` is the left Brownian motion with covariance `Ĉ` and coupling `1` driven
by `𝐆ᵗ`, for every `t ≥ 0`. -/
theorem transpose_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2)) :
    ∃ hGt : IsSlBrownian P (fun t ω => (G t ω)ᵀ) (1 / 2) (1 / 2),
      ∀ t, (fun ω => (brownianSL hG t ω)ᵀ) =ᵐ[P] leftBrownian hGt 1 t :=
  by exact MatrixChaos.Provider.transpose_brownianSL hd hG

end MatrixChaos
