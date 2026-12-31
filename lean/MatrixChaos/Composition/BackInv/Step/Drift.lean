module

public import MatrixChaos.Composition.Driver.Basic
import MatrixChaos.Composition.Moments.Jets
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The first-order drift term `Df(x) f(x)` of an increment has mean zero

For the increment `f = V_{u'} - V_u` of a flow driver, `E[Df(x) f(x)] = 0` (`IsFlowDriver.drift_zero`)
and `Df(x) f(x)` is integrable.
-/

public section

open MeasureTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

theorem IsFlowDriver.integrable_fderiv_apply_self [IsFiniteMeasure P] (h : IsFlowDriver P 𝓕 s₀ Λ V)
    {u u' : ℝ≥0} (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω => fderiv ℝ (fun y => V u' ω y - V u ω y) x (V u' ω x - V u ω x)) P := by
  obtain ⟨C, hC⟩ := h.moment 2
  have hfm : ∀ y, StronglyMeasurable fun ω => V u' ω y - V u ω y := fun y =>
    ((h.measurable u' y).sub (h.measurable u y)).stronglyMeasurable
  have hDm := (h.stronglyMeasurable_jets u u' hfm x 0).1
  have h0 := (hC 0 (by norm_num) u u' x hu huu' hu').1
  have h1 := (hC 1 (by norm_num) u u' x hu huu' hu').1
  simp only [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] at h0 h1
  refine (h0.add h1).mono' (isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
    (hDm.prodMk (hfm x))).aestronglyMeasurable (.of_forall fun ω => ?_)
  have := ContinuousLinearMap.le_opNorm (fderiv ℝ (fun y => V u' ω y - V u ω y) x)
    (V u' ω x - V u ω x)
  show ‖fderiv ℝ (fun y => V u' ω y - V u ω y) x (V u' ω x - V u ω x)‖ ≤
    ‖V u' ω x - V u ω x‖ ^ 2 + ‖fderiv ℝ (fun y => V u' ω y - V u ω y) x‖ ^ 2
  nlinarith [sq_nonneg (‖fderiv ℝ (fun y => V u' ω y - V u ω y) x‖ - ‖V u' ω x - V u ω x‖)]

theorem IsFlowDriver.integral_fderiv_apply_self [IsFiniteMeasure P] (h : IsFlowDriver P 𝓕 s₀ Λ V)
    {u u' : ℝ≥0} (hu : s₀ ≤ u) (huu' : u ≤ u') (hu' : u' ≤ Λ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, fderiv ℝ (fun y => V u' ω y - V u ω y) x (V u' ω x - V u ω x) ∂P = 0 := by
  have hw := h.integrable_fderiv_apply_self hu huu' hu' x
  obtain ⟨C, hC⟩ := h.moment 2
  have hfm : ∀ y, StronglyMeasurable fun ω => V u' ω y - V u ω y := fun y =>
    ((h.measurable u' y).sub (h.measurable u y)).stronglyMeasurable
  have hDm := (h.stronglyMeasurable_jets u u' hfm x 0).1
  have h0 := (hC 0 (by norm_num) u u' x hu huu' hu').1
  have h1 := (hC 1 (by norm_num) u u' x hu huu' hu').1
  simp only [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one] at h0 h1
  have hdiff : ∀ ω, Differentiable ℝ fun y => V u' ω y - V u ω y := fun ω =>
    (((h.smooth u' ω).sub (h.smooth u ω)).of_le (by norm_num)).differentiable one_ne_zero
  ext i
  have e1 : (∫ ω, fderiv ℝ (fun y => V u' ω y - V u ω y) x (V u' ω x - V u ω x) ∂P) i =
      ∫ ω, fderiv ℝ (fun y => V u' ω y - V u ω y) x (V u' ω x - V u ω x) i ∂P :=
    ((EuclideanSpace.proj i).integral_comp_comm hw).symm
  have hfi : ∀ ω (k : Fin d), fderiv ℝ (fun y => (V u' ω y - V u ω y) i) x (EuclideanSpace.single k 1) =
      fderiv ℝ (fun y => V u' ω y - V u ω y) x (EuclideanSpace.single k 1) i := fun ω k => by
    have hf : fderiv ℝ (fun y => (V u' ω y - V u ω y) i) x =
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp
          (fderiv ℝ (fun y => V u' ω y - V u ω y) x) :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt.comp x
        (hdiff ω x).hasFDerivAt).fderiv
    rw [hf]
    rfl
  have e2 : ∀ ω, fderiv ℝ (fun y => V u' ω y - V u ω y) x (V u' ω x - V u ω x) i =
      ∑ k : Fin d, fderiv ℝ (fun y => (V u' ω y - V u ω y) i) x (EuclideanSpace.single k 1) *
        (V u' ω x - V u ω x) k := fun ω => by
    simp_rw [hfi]
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (V u' ω x - V u ω x)]
    simp [mul_comm]
  have hterm : ∀ k : Fin d, Integrable (fun ω =>
      fderiv ℝ (fun y => (V u' ω y - V u ω y) i) x (EuclideanSpace.single k 1) *
        (V u' ω x - V u ω x) k) P := fun k => by
    simp_rw [hfi]
    refine (h0.add h1).mono' ?_ (.of_forall fun ω => ?_)
    · have hl : Continuous fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) =>
          L (EuclideanSpace.single k 1) i :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp
          ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single k 1)).continuous)
      exact ((hl.comp_stronglyMeasurable hDm).mul
        ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
          (hfm x))).aestronglyMeasurable
    · have b1 : |fderiv ℝ (fun y => V u' ω y - V u ω y) x (EuclideanSpace.single k 1) i| ≤
          ‖fderiv ℝ (fun y => V u' ω y - V u ω y) x‖ := by
        have := PiLp.norm_apply_le
          (fderiv ℝ (fun y => V u' ω y - V u ω y) x (EuclideanSpace.single k 1)) i
        rw [Real.norm_eq_abs] at this
        refine this.trans ?_
        simpa using (fderiv ℝ (fun y => V u' ω y - V u ω y) x).le_opNorm (EuclideanSpace.single k 1)
      have b2 : |(V u' ω x - V u ω x) k| ≤ ‖V u' ω x - V u ω x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (V u' ω x - V u ω x) k
      rw [Real.norm_eq_abs, abs_mul]
      show _ ≤ ‖V u' ω x - V u ω x‖ ^ 2 + ‖fderiv ℝ (fun y => V u' ω y - V u ω y) x‖ ^ 2
      nlinarith [mul_le_mul b1 b2 (abs_nonneg _) (norm_nonneg _),
        sq_nonneg (‖fderiv ℝ (fun y => V u' ω y - V u ω y) x‖ - ‖V u' ω x - V u ω x‖)]
  rw [e1]
  simp_rw [e2]
  rw [integral_finsetSum _ fun k _ => hterm k]
  simp only [PiLp.zero_apply]
  simpa using h.drift_zero u u' x hu huu' hu' i

end MatrixChaos
