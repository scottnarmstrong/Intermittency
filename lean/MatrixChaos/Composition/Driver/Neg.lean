module

public import MatrixChaos.Composition.Driver.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # The negative of a flow driver

If `V` is a flow driver then so is `-V` (all the properties of `IsFlowDriver` are invariant under
the sign: the increments change sign, the jets of an increment change sign, and the drift term is
quadratic in the increment), `sections/07-pf-composition.tex:3`. Used to pass between the noise `W`
and the driver `-W` of the forward Euler scheme.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : ℝ≥0 → MeasurableSpace Ω}
  {s₀ Λ : ℝ≥0} {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private theorem flowDriver_neg_increment (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d)) (u u' : ℝ≥0) (ω : Ω) :
    (fun y => -V u' ω y - -V u ω y) = -fun y => V u' ω y - V u ω y := by
  funext y
  simp only [Pi.neg_apply]
  abel

/-- **The negative of a flow driver is a flow driver.** -/
theorem IsFlowDriver.neg (h : IsFlowDriver P 𝓕 s₀ Λ V) :
    IsFlowDriver P 𝓕 s₀ Λ (fun u ω x => -V u ω x) := by
  refine ⟨h.le, h.mono, fun u x hu hΛ => ?_, fun u x => (h.measurable u x).neg,
    fun u ω => ContDiff.neg (h.smooth u ω), fun u u' hu huu' hΛ => ?_, fun u u' x hu huu' hΛ => ?_,
    fun q => ?_, fun u u' x hu huu' hΛ i => ?_⟩
  · have := (h.adapted u x hu hΛ).neg
    convert this using 2 with ω
    simp only [Pi.neg_apply]
    abel
  · have e : ∀ x, (fun ω => -V u' ω x - -V u ω x) = -fun ω => V u' ω x - V u ω x := fun x => by
      funext ω
      simp only [Pi.neg_apply]
      abel
    refine indep_of_indep_of_le_left (h.indep u u' hu huu' hΛ) (iSup_le fun x => ?_)
    refine le_iSup_of_le x ?_
    simp only [e]
    exact (comap_measurable (fun ω => V u' ω x - V u ω x)).neg.comap_le
  · have e : ∀ ω, -V u' ω x - -V u ω x = -(V u' ω x - V u ω x) := fun ω => by abel
    simp only [e, integral_neg, h.centred u u' x hu huu' hΛ, neg_zero]
  · obtain ⟨C, hC⟩ := h.moment q
    refine ⟨C, fun n hn u u' x hu huu' hΛ => ?_⟩
    simp only [flowDriver_neg_increment, iteratedFDeriv_neg_apply, norm_neg]
    exact hC n hn u u' x hu huu' hΛ
  · have e := h.drift_zero u u' x hu huu' hΛ i
    rw [← e]
    refine Finset.sum_congr rfl fun k _ => integral_congr_ae (ae_of_all _ fun ω => ?_)
    have e1 : (fun y => (-V u' ω y - -V u ω y) i) = -fun y => (V u' ω y - V u ω y) i :=
      funext fun y => by simp only [PiLp.sub_apply, PiLp.neg_apply, Pi.neg_apply]; ring
    beta_reduce
    rw [e1, fderiv_neg]
    simp only [neg_apply, PiLp.sub_apply, PiLp.neg_apply]
    ring

end MatrixChaos
