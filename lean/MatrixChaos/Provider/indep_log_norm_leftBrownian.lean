module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.leftBrownian
public import MatrixChaos.Frozen.Defs.euclidNorm
public import MatrixChaos.Frozen.Defs.tensorA
public import MatrixChaos.Frozen.Defs.tensorB
import MatrixChaos.Lengths.Law.Brownian
import MatrixChaos.Frozen.leftBrownian_spec
import MatrixChaos.Tree.Cascade1.Frame

/-! Proof of `MatrixChaos.indep_log_norm_leftBrownian`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

variable {σS2 σΩ2 : ℝ}

/-- Proposition 2.8(i): let `s ≥ 0`, let `X` have the law of `𝐇_s` and be independent of a
`σ`-algebra `𝒢`, and let `Y` be a `𝒢`-measurable random vector with `Y ≠ 0` almost surely. Then
`log (|XY| / |Y|)` is independent of `𝒢` and has the law `𝒩(β² a(𝖢) s, β² b(𝖢) s)`. -/
theorem indep_log_norm_leftBrownian (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hG₀ : IsSlBrownian P₀ G₀ σS2 σΩ2) (β : ℝ) (s : ℝ≥0)
    {Ω₁ : Type*} {𝒢 : MeasurableSpace Ω₁} [mΩ₁ : MeasurableSpace Ω₁] {P₁ : Measure Ω₁}
    [IsProbabilityMeasure P₁] (h𝒢 : 𝒢 ≤ mΩ₁) {X : Ω₁ → Matrix (Fin d) (Fin d) ℝ}
    (hX : IdentDistrib X (leftBrownian hG₀ β s) P₁ P₀)
    (hXi : Indep (MeasurableSpace.comap X inferInstance) 𝒢 P₁) {Y : Ω₁ → Fin d → ℝ}
    (hYm : Measurable[𝒢] Y) (hY0 : ∀ᵐ ω ∂P₁, Y ω ≠ 0) :
    Indep (MeasurableSpace.comap
        (fun ω => Real.log (euclidNorm (X ω *ᵥ Y ω) / euclidNorm (Y ω))) inferInstance) 𝒢 P₁ ∧
      HasLaw (fun ω => Real.log (euclidNorm (X ω *ᵥ Y ω) / euclidNorm (Y ω)))
        (gaussianReal (β ^ 2 * tensorA d σS2 σΩ2 * s) (Real.toNNReal (β ^ 2 * tensorB d σS2 * s)))
        P₁ :=
  Cascade1.indep_log_norm h𝒢 hX hXi hYm hY0 fun _ hu =>
    Lengths.hasLaw_log_norm_leftBrownian_of_tendsto hd hS hΩ hne hG₀ β hu s
      (leftBrownian_spec hG₀ β s).1

end MatrixChaos.Provider
