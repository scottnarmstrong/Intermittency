module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.leftBrownian
import MatrixChaos.Brownian.Api.Symmetries
import MatrixChaos.Brownian.Law.Transpose

/-! Proof of `MatrixChaos.transpose_brownianSL`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- Proposition 2.5(ii), third sentence, in this form: `𝐆ᵗ` is a Brownian motion on `sl(d)` with
covariance `Ĉ`, and `𝐅_tᵗ` is the left Brownian motion with covariance `Ĉ` and coupling `1` driven
by `𝐆ᵗ`, for every `t ≥ 0`. -/
theorem transpose_brownianSL (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2)) :
    ∃ hGt : IsSlBrownian P (fun t ω => (G t ω)ᵀ) (1 / 2) (1 / 2),
      ∀ t, (fun ω => (brownianSL hG t ω)ᵀ) =ᵐ[P] leftBrownian hGt 1 t :=
  ⟨hG.transpose hd, hG.transpose_brownianSL_ae_eq _⟩

end MatrixChaos.Provider
