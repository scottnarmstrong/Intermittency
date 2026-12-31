module

import MatrixChaos.Provider.indep_log_norm_brownianSL
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import MatrixChaos.Frozen.Defs.aHat
public import MatrixChaos.Frozen.Defs.bHat
public import MatrixChaos.Frozen.Defs.brownianSL
public import MatrixChaos.Frozen.Defs.euclidNorm

/-! # `indep_log_norm_brownianSL`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:161`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
  {G₀ : ℝ≥0 → Ω₀ → Matrix (Fin d) (Fin d) ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Proposition 2.8(iii) for (i): the assertion (i) for `𝐅_s` (`Ĉ`, `β = 1`): the law is
`𝒩(a s, b s)`. -/
theorem indep_log_norm_brownianSL (hd : 2 ≤ d) (hG₀ : IsSlBrownian P₀ G₀ (1 / 2) (1 / 2))
    (s : ℝ≥0) {Ω₁ : Type*} {𝒢 : MeasurableSpace Ω₁} [mΩ₁ : MeasurableSpace Ω₁]
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁] (h𝒢 : 𝒢 ≤ mΩ₁)
    {X : Ω₁ → Matrix (Fin d) (Fin d) ℝ} (hX : IdentDistrib X (brownianSL hG₀ s) P₁ P₀)
    (hXi : Indep (MeasurableSpace.comap X inferInstance) 𝒢 P₁) {Y : Ω₁ → Fin d → ℝ}
    (hYm : Measurable[𝒢] Y) (hY0 : ∀ᵐ ω ∂P₁, Y ω ≠ 0) :
    Indep (MeasurableSpace.comap
        (fun ω => Real.log (euclidNorm (X ω *ᵥ Y ω) / euclidNorm (Y ω))) inferInstance) 𝒢 P₁ ∧
      HasLaw (fun ω => Real.log (euclidNorm (X ω *ᵥ Y ω) / euclidNorm (Y ω)))
        (gaussianReal (aHat d * s) (Real.toNNReal (bHat d * s))) P₁ :=
  by exact MatrixChaos.Provider.indep_log_norm_brownianSL hd hG₀ s h𝒢 hX hXi hYm hY0

end MatrixChaos
