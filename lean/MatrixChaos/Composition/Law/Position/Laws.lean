module

public import MatrixChaos.Composition.Law.Position.Schemes
public import MatrixChaos.Composition.Law.Position.Limit
public import MatrixChaos.Frozen.Defs.IsCompFlow
public import MatrixChaos.Frozen.Defs.compInvFlow

/-! # One-point laws of the flow and of its inverse (Proposition 3.3(iii), first part)

The forward law is proved for every flow `φ` from the `L²` convergence of the dyadic schemes. The
law of `Y_{s,t}(x) - x` follows in the same way from the backward convergence of
`tendsto_compEulerBack`, whose first conjunct is the hypothesis `hback`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The law of `φ_{s,t}(x) - x`, for every flow `φ`. -/
theorem IsCompFlow.hasLaw_sub (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (h0 : Q 0 = compSigma0Sq Q • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      0 < compSigma0Sq Q) {γ : ℝ} (hγ : 0 < γ) (hφ : IsCompFlow P W (fun _ => γ) φ) {s t : ℝ≥0}
    (hst : s ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun ω => φ s t ω x - x)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z =>
        Real.sqrt (1 / 2 * γ * compSigma0Sq Q * (Real.exp (-2 * s) - Real.exp (-2 * t))) • z) P := by
  refine hasLaw_of_tendsto_eLpNorm_two (X := fun n ω => compEulerFlow W (fun _ => γ) s t (2 ^ n) ω x - x)
    (fun n => hW.hasLaw_compEulerFlow_sub hd hQ h0 hγ.le hst (by positivity) x)
    ((hφ.measurable s t x).sub measurable_const).aemeasurable ?_
  simpa only [sub_sub_sub_cancel_right] using (hφ.tendsto_euler s t hst x).2

/-- The law of `Y_{s,t}(x) - x`, given the backward `L²` convergence of `tendsto_compEulerBack`. -/
theorem hasLaw_compInvFlow_sub_of_tendsto (hd : 2 ≤ d) (hQ : IsIsotropicDivFreeCov Q)
    (hW : IsCompNoise P W Q) (h0 : Q 0 = compSigma0Sq Q • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      0 < compSigma0Sq Q) {γ : ℝ} (hγ : 0 < γ) {s t : ℝ≥0} (hst : s ≤ t)
    (x : EuclideanSpace ℝ (Fin d))
    (hback : MemLp (fun ω => compInvFlow φ s t ω x) 2 P ∧
      Tendsto (fun n : ℕ => eLpNorm
        (fun ω => compEulerBack W (fun _ => γ) s t (2 ^ n) ω x - compInvFlow φ s t ω x) 2 P)
        atTop (𝓝 0)) :
    HasLaw (fun ω => compInvFlow φ s t ω x - x)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z =>
        Real.sqrt (1 / 2 * γ * compSigma0Sq Q * (Real.exp (-2 * s) - Real.exp (-2 * t))) • z) P := by
  refine hasLaw_of_tendsto_eLpNorm_two (X := fun n ω => compEulerBack W (fun _ => γ) s t (2 ^ n) ω x - x)
    (fun n => hW.hasLaw_compEulerBack_sub hd hQ h0 hγ.le hst (by positivity) x)
    (hback.1.aestronglyMeasurable.aemeasurable.sub aemeasurable_const) ?_
  simpa only [sub_sub_sub_cancel_right] using hback.2

end MatrixChaos
