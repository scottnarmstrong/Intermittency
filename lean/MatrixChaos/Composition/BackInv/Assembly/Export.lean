module

public import MatrixChaos.Composition.BackInv.Assembly.Comp
public import MatrixChaos.Composition.BackProv.Reduction

/-! # `φ_{s,t}⁻¹ = ψ̄_{s,t}` almost surely

With `IsCompFlow.comp_backFlow_ae` (`φ_{s,t}(ψ̄_{s,t} y) = y` a.s. for each `y`) and
`compInvFlow_ae_eq_of_rightInverse` (`Composition/BackProv/Reduction.lean`).
-/

public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {g : ℝ≥0 → ℝ} {s t : ℝ≥0}

/-- **The inverse flow is the backward flow.** For any flow `φ` and any version `F` of the backward
flow (continuous in `y`, measurable in `ω`, with `L²`-convergent dyadic Euler compositions),
`φ_{s,t}⁻¹ = F ω` as maps, almost surely. -/
theorem IsCompFlow.compInvFlow_ae_eq_backFlow [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (hg : Continuous g)
    {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : IsCompFlow P W g φ) (hst : s ≤ t)
    {F : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hFc : ∀ ω, Continuous (F ω)) (hFm : ∀ y, Measurable fun ω => F ω y)
    (hF : ∀ y, Tendsto (fun n : ℕ =>
      eLpNorm (fun ω => compEulerBack W g s t (2 ^ n) ω y - F ω y) 2 P) atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, compInvFlow φ s t ω = F ω :=
  compInvFlow_ae_eq_of_rightInverse hφ hst hFc fun y =>
    hφ.comp_backFlow_ae hd hQ hW hg hst hFm hF y

end MatrixChaos
