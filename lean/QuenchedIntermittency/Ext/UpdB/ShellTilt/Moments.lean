module

public import AnomalousScaling.Root.Defs.Shell
public import QuenchedIntermittency.Ext.UpdB.ShellTilt.Sites
import AnomalousScaling.Common.SubGaussian.Lemma
import AnomalousScaling.FirstOrder.Decoupling.Upper
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.CountGeo.ShellFields
import QuenchedIntermittency.Ext.UpdB.ShellTilt.Scalar

/-! # The moments of the observables of the single-shell tilt

Step D2(a) of `sections/13-bshells.tex` (lines 196–197): a function of the shell which is dominated
by its size on a unit cube, such as `X_z` or an entry at a point, has the Gaussian moment
`E e^{X²/4} ≤ 2`, and odd functions have mean zero. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.SubGaussian

namespace QuenchedIntermittency.ShellTilt

variable {d : ℕ}

theorem isProbabilityMeasure_zeroShellLaw (M : ABKModel d) :
    IsProbabilityMeasure (ShellField.zeroShellLaw M.P).toMeasure := inferInstance

/-- A measurable function dominated by the size of the shell on a unit cube is sub-Gaussian. -/
theorem lintegral_exp_sq_le_of_abs_le (M : ABKModel d) {S : Set (Vec d)} {x : Vec d}
    (hS : S ⊆ closure (cube x 0)) {F : ShellField d → ℝ} (hF : Measurable F)
    (h : ∀ j, ∀ t : ℝ, 0 ≤ t → (∀ y ∈ S, shellWeight 0 j y ≤ t) → |F j| ≤ t) :
    ∫⁻ j, ENNReal.ofReal (Real.exp (F j ^ 2 / 4)) ∂(ShellField.zeroShellLaw M.P).toMeasure ≤ 2 := by
  have hp : Measurable (fun ω : ℤ → ShellField d ↦ ω 0) := measurable_pi_apply 0
  change ∫⁻ j, _ ∂(M.P.toMeasure.map fun ω ↦ ω 0) ≤ 2
  rw [lintegral_map (by fun_prop) hp]
  have hpsi : psi2Norm (fun ω : ℤ → ShellField d ↦ F (ω 0)) M.P.toMeasure ≤ ENNReal.ofReal 2 := by
    refine (psi2Norm_le_two_of_gaussian_tail (hF.comp hp).aestronglyMeasurable
      fun t ht ↦ ?_).trans_eq (ENNReal.ofReal_ofNat 2).symm
    refine (measure_mono fun ω hω ↦ ?_).trans ((measure_lt_shellSize_le M 0 (n := 1)
      (fun _ ↦ x) (hS.trans fun y hy ↦ Set.mem_iUnion.2 ⟨0, hy⟩) ht).trans_eq
        (by rw [Nat.cast_one, one_mul]))
    rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hω
    rw [Set.mem_ofPred_eq]
    by_contra hc
    rw [not_lt] at hc
    refine absurd (h (ω 0) t (by linarith) fun y hy ↦ ?_) (not_le.2 hω)
    refine (ENNReal.ofReal_le_ofReal_iff (by linarith)).1 (le_trans ?_ hc)
    simp only [shellSize, Int.cast_zero, mul_zero, neg_zero, Real.rpow_zero, ENNReal.ofReal_one,
      one_mul]
    exact le_iSup₂ (f := fun y (_ : y ∈ S) ↦ ENNReal.ofReal (shellWeight 0 (ω 0) y)) y hy
  have := lintegral_exp_sq_le_two_of_le (hF.comp hp).aestronglyMeasurable two_pos hpsi
  simpa only [Real.norm_eq_abs, sq_abs, Function.comp_apply, show (2 : ℝ) ^ 2 = 4 by norm_num]
    using this

theorem matrixOperatorNorm_le_shellWeight (j : ShellField d) (x : Vec d) :
    matrixOperatorNorm (j x) ≤ shellWeight 0 j x := by
  have a₁ := ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv j x)
  have a₂ := ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv j x)
  unfold shellWeight
  have : 0 ≤ (3 : ℝ) ^ (0 : ℤ) * ShellField.matrixDerivativeNorm (ShellField.deriv j x) := by
    positivity
  have : 0 ≤ (3 : ℝ) ^ (2 * (0 : ℤ)) *
      ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j x) := by positivity
  linarith

/-- An entry of the shell at a point is sub-Gaussian. -/
theorem lintegral_exp_entry_sq_le (M : ABKModel d) (x : Vec d) (a b : Fin d) :
    ∫⁻ j : ShellField d, ENNReal.ofReal (Real.exp (j x a b ^ 2 / 4))
      ∂(ShellField.zeroShellLaw M.P).toMeasure ≤ 2 := by
  refine lintegral_exp_sq_le_of_abs_le M (S := {x}) (x := x) ?_
    (ShellField.measurable_eval_entry x a b) fun j t _ h ↦ ?_
  · refine Set.singleton_subset_iff.2 (subset_closure ?_)
    rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]
    positivity
  · exact (abs_entry_le_matrixOperatorNorm _ a b).trans
      ((matrixOperatorNorm_le_shellWeight j x).trans (h x rfl))

/-- The matrices admitted in the observables: antisymmetric, with `|A : B| ≤ |B|` for
antisymmetric `B`. -/
@[expose] def IsTiltMatrix (A : Mat d) : Prop :=
  A.transpose = -A ∧ ∀ B : Mat d, B.transpose = -B → |matInner A B| ≤ matrixOperatorNorm B

theorem shell_transpose (j : ShellField d) (x : Vec d) : (j x).transpose = -j x :=
  Matrix.ext fun a b ↦ ShellField.skew_entry j x b a

/-- The observable of a site is sub-Gaussian. -/
theorem lintegral_exp_siteObs_sq_le (M : ABKModel d) {A : Mat d} (hA : IsTiltMatrix A)
    (z : Fin d → ℤ) :
    ∫⁻ j, ENNReal.ofReal (Real.exp (siteObs A z j ^ 2 / 4))
      ∂(ShellField.zeroShellLaw M.P).toMeasure ≤ 2 := by
  refine lintegral_exp_sq_le_of_abs_le M (S := siteCube z) (x := site z) subset_closure
    (measurable_siteObs A z) fun j t _ h ↦ ?_
  have hv : volume.real (siteCube z) = 1 := by
    rw [Measure.real, siteCube, volume_cube, cubeVolume_eq_pow_scale]
    simp [originCube]
  have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := siteCube z)
    (f := fun x ↦ matInner A (j x)) (volume_cube_lt_top _ _) (C := t) fun y hy ↦ by
      rw [Real.norm_eq_abs]
      exact (hA.2 _ (shell_transpose j y)).trans
        ((matrixOperatorNorm_le_shellWeight j y).trans (h y hy))
  rwa [hv, mul_one, Real.norm_eq_abs] at hb

theorem zeroShellLaw_map_negate (M : ABKModel d) :
    (ShellField.zeroShellLaw M.P).toMeasure.map ShellField.negate =
      (ShellField.zeroShellLaw M.P).toMeasure := by
  have hp : Measurable (fun ω : ℤ → ShellField d ↦ ω 0) := measurable_pi_apply 0
  change (M.P.toMeasure.map fun ω ↦ ω 0).map ShellField.negate = M.P.toMeasure.map fun ω ↦ ω 0
  have h := congrArg (Measure.map fun ω : ℤ → ShellField d ↦ ω 0)
    (congrArg ProbabilityMeasure.toMeasure M.J3.negation)
  change (M.P.toMeasure.map ShellField.negateSequence).map _ = _ at h
  rw [Measure.map_map hp ShellField.measurable_negateSequence] at h
  rw [Measure.map_map ShellField.measurable_negate hp]
  exact h

/-- An odd function of the shell has mean zero. -/
theorem integral_eq_zero_of_odd (M : ABKModel d) {F : ShellField d → ℝ} (hF : Measurable F)
    (h : ∀ j, F (ShellField.negate j) = -F j) :
    ∫ j, F j ∂(ShellField.zeroShellLaw M.P).toMeasure = 0 := by
  have e := integral_map (μ := (ShellField.zeroShellLaw M.P).toMeasure)
    ShellField.measurable_negate.aemeasurable (f := F) hF.aestronglyMeasurable
  rw [zeroShellLaw_map_negate] at e
  simp only [h, integral_neg] at e
  linarith

theorem siteObs_negate (A : Mat d) (z : Fin d → ℤ) (j : ShellField d) :
    siteObs A z (ShellField.negate j) = -siteObs A z j := by
  unfold siteObs
  rw [← integral_neg]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [FirstOrder.dec_matInner_eq, ShellField.negate_apply, Matrix.neg_apply, mul_neg,
    Finset.sum_neg_distrib]

theorem integral_siteObs (M : ABKModel d) (A : Mat d) (z : Fin d → ℤ) :
    ∫ j, siteObs A z j ∂(ShellField.zeroShellLaw M.P).toMeasure = 0 :=
  integral_eq_zero_of_odd M (measurable_siteObs A z) (siteObs_negate A z)

theorem integral_entry (M : ABKModel d) (x : Vec d) (a b : Fin d) :
    ∫ j : ShellField d, j x a b ∂(ShellField.zeroShellLaw M.P).toMeasure = 0 :=
  integral_eq_zero_of_odd M (ShellField.measurable_eval_entry x a b) fun j ↦ by
    rw [ShellField.negate_apply, Matrix.neg_apply]

theorem integral_entry_mul_siteObs_sq (M : ABKModel d) (A : Mat d) (z : Fin d → ℤ) (x : Vec d)
    (a b : Fin d) :
    ∫ j : ShellField d, j x a b * siteObs A z j ^ 2
      ∂(ShellField.zeroShellLaw M.P).toMeasure = 0 :=
  integral_eq_zero_of_odd M ((ShellField.measurable_eval_entry x a b).mul
    ((measurable_siteObs A z).pow_const 2)) fun j ↦ by
      rw [ShellField.negate_apply, siteObs_negate, Matrix.neg_apply]
      ring

end QuenchedIntermittency.ShellTilt
