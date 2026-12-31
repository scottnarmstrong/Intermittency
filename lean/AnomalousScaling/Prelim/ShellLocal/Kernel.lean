module

public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A radial mollifier and its rescaled averages

Tools for the local estimate (e.pre.local), `05-preliminaries.tex:489–498`.  The kernel
`shellKernel` is smooth, supported in the Euclidean unit ball and has unit mass.  It is minus the
radial derivative of a second radial function: `∂ᵢ P = -zᵢ K`.  This identity turns the derivative in the scale of a
mollification of `∇v` into an average of the forcing.
-/

public section

open Homogenization MeasureTheory Set
open scoped BigOperators ContDiff

namespace AnomalousScaling.Prelim.ShellLocal

variable {d : ℕ}

private noncomputable def profile (q : ℝ) : ℝ := Real.smoothTransition (1 - q)

private theorem contDiff_profile : ContDiff ℝ ∞ profile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private theorem profile_of_one_le {q : ℝ} (h : 1 ≤ q) : profile q = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem contDiff_vecNormSq : ContDiff ℝ ∞ (vecNormSq : Vec d → ℝ) := by
  unfold vecNormSq vecDot
  exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul (contDiff_apply ℝ ℝ i)

/-- A function vanishing outside the Euclidean unit ball has compact support. -/
theorem hasCompactSupport_of_eq_zero_of_one_le {φ : Vec d → ℝ}
    (hs : ∀ z, 1 ≤ vecNormSq z → φ z = 0) : HasCompactSupport φ := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec d) 1) fun z hz => hs z ?_
  by_contra h
  have hm : z ∈ euclideanBall 0 1 := by
    simpa [euclideanBall, euclideanSqDist] using lt_of_not_ge h
  exact hz (Metric.ball_subset_closedBall (euclideanBall_subset_metricBall one_pos hm))

private noncomputable def kernelMass (d : ℕ) : ℝ := ∫ z : Vec d, profile (vecNormSq z)

private theorem kernelMass_pos : 0 < kernelMass d := by
  have hc : Continuous fun z : Vec d => profile (vecNormSq z) :=
    contDiff_profile.continuous.comp contDiff_vecNormSq.continuous
  refine hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    (hasCompactSupport_of_eq_zero_of_one_le fun z hz => profile_of_one_le hz)
    (fun z => Real.smoothTransition.nonneg _) ?_
  have h0 : vecNormSq (0 : Vec d) = 0 := by simp [vecNormSq, vecDot]
  rw [h0, profile, sub_zero, Real.smoothTransition.one]
  exact one_ne_zero

/-- The radial mollifier. -/
noncomputable def shellKernel (d : ℕ) (z : Vec d) : ℝ :=
  (kernelMass d)⁻¹ * profile (vecNormSq z)

private noncomputable def primitiveProfile (q : ℝ) : ℝ := (∫ r in q..1, profile r) / 2

/-- The radial function whose gradient is `-z K(z)`. -/
noncomputable def shellPrimitive (d : ℕ) (z : Vec d) : ℝ :=
  (kernelMass d)⁻¹ * primitiveProfile (vecNormSq z)

theorem contDiff_shellKernel : ContDiff ℝ ∞ (shellKernel d) :=
  contDiff_const.mul (contDiff_profile.comp contDiff_vecNormSq)

theorem shellKernel_eq_zero {z : Vec d} (h : 1 ≤ vecNormSq z) : shellKernel d z = 0 := by
  simp [shellKernel, profile_of_one_le h]

theorem integral_shellKernel : ∫ z : Vec d, shellKernel d z = 1 := by
  simp only [shellKernel]
  rw [integral_const_mul]
  exact inv_mul_cancel₀ kernelMass_pos.ne'

theorem shellKernel_neg (z : Vec d) : shellKernel d (-z) = shellKernel d z := by
  simp [shellKernel, vecNormSq, vecDot]

private theorem hasDerivAt_primitiveProfile (q : ℝ) :
    HasDerivAt primitiveProfile (-profile q / 2) q :=
  (intervalIntegral.integral_hasDerivAt_left
    (contDiff_profile.continuous.intervalIntegrable _ _)
    contDiff_profile.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    contDiff_profile.continuous.continuousAt).div_const 2

private theorem contDiff_primitiveProfile : ContDiff ℝ ∞ primitiveProfile := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun q => (hasDerivAt_primitiveProfile q).differentiableAt, ?_⟩
  rw [show deriv primitiveProfile = fun q => -profile q / 2 from
    funext fun q => (hasDerivAt_primitiveProfile q).deriv]
  exact contDiff_profile.neg.div_const 2

theorem contDiff_shellPrimitive : ContDiff ℝ ∞ (shellPrimitive d) :=
  contDiff_const.mul (contDiff_primitiveProfile.comp contDiff_vecNormSq)

theorem shellPrimitive_eq_zero {z : Vec d} (h : 1 ≤ vecNormSq z) : shellPrimitive d z = 0 := by
  have h0 : ∫ r in (1 : ℝ)..vecNormSq z, profile r = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun r hr =>
      profile_of_one_le (by rw [uIcc_of_le h] at hr; exact hr.1), intervalIntegral.integral_zero]
  rw [shellPrimitive, primitiveProfile, intervalIntegral.integral_symm, h0]
  simp

theorem euclideanCoordDeriv_shellPrimitive (i : Fin d) (z : Vec d) :
    euclideanCoordDeriv i (shellPrimitive d) z = -(z i) * shellKernel d z := by
  have hq : HasFDerivAt (vecNormSq : Vec d → ℝ)
      (∑ j : Fin d, (z j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j +
        z j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j)) z := by
    unfold vecNormSq vecDot
    exact HasFDerivAt.fun_sum fun j _ => (hasFDerivAt_apply j z).mul (hasFDerivAt_apply j z)
  have hP := ((hasDerivAt_primitiveProfile (vecNormSq z)).comp_hasFDerivAt z hq).const_mul
    (kernelMass d)⁻¹
  unfold euclideanCoordDeriv
  rw [show fderiv ℝ (shellPrimitive d) z = _ from hP.fderiv]
  simp [shellKernel, basisVec_apply, Finset.sum_add_distrib, Finset.sum_ite_eq']
  ring

/-! ## Rescaled averages -/

/-- The average of `h` against `φ` rescaled to the length `s` and centred at `x`. -/
@[expose] noncomputable def scaleAvg (φ h : Vec d → ℝ) (s : ℝ) (x : Vec d) : ℝ :=
  ∫ y, (s ^ d)⁻¹ * φ (s⁻¹ • (y - x)) * h y

/-- A rescaled kernel lives on the Euclidean ball of radius the scale. -/
theorem mem_euclideanBall_of_ne_zero {φ : Vec d → ℝ}
    (hs : ∀ z, 1 ≤ vecNormSq z → φ z = 0) {s : ℝ} (h0 : 0 < s) {x y : Vec d}
    (h : φ (s⁻¹ • (y - x)) ≠ 0) : y ∈ euclideanBall x s := by
  have h1 : vecNormSq (s⁻¹ • (y - x)) < 1 := lt_of_not_ge fun hc => h (hs _ hc)
  rw [vecNormSq_smul, inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one] at h1
  exact h1

private theorem integral_comp_rescale (φ : Vec d → ℝ) {s : ℝ} (h0 : 0 < s) (x : Vec d) :
    ∫ y, (s ^ d)⁻¹ * φ (s⁻¹ • (y - x)) = ∫ z, φ z := by
  rw [integral_const_mul, integral_sub_right_eq_self (fun y => φ (s⁻¹ • y)) x,
    Measure.integral_comp_inv_smul_of_nonneg volume φ h0.le, Module.finrank_fin_fun, smul_eq_mul]
  exact inv_mul_cancel_left₀ (pow_ne_zero _ h0.ne') _

private theorem integrable_rescale {φ : Vec d → ℝ} (hφ : Continuous φ)
    (hs : ∀ z, 1 ≤ vecNormSq z → φ z = 0) {s : ℝ} (h0 : 0 < s) (x : Vec d) :
    Integrable fun y => (s ^ d)⁻¹ * φ (s⁻¹ • (y - x)) :=
  (((hφ.integrable_of_hasCompactSupport
    (hasCompactSupport_of_eq_zero_of_one_le hs)).comp_smul (inv_ne_zero h0.ne')).comp_sub_right
      x).const_mul _

/-- The integrand of a rescaled average is integrable for locally integrable data. -/
theorem integrable_scaleAvg {φ h : Vec d → ℝ} (hφ : Continuous φ)
    (hs : ∀ z, 1 ≤ vecNormSq z → φ z = 0) (hh : LocallyIntegrable h) {s : ℝ} (h0 : 0 < s)
    (x : Vec d) : Integrable fun y => (s ^ d)⁻¹ * φ (s⁻¹ • (y - x)) * h y := by
  have hc : Continuous fun y => (s ^ d)⁻¹ * φ (s⁻¹ • (y - x)) :=
    continuous_const.mul (hφ.comp (by fun_prop))
  have hcs : HasCompactSupport fun y => (s ^ d)⁻¹ * φ (s⁻¹ • (y - x)) := by
    refine HasCompactSupport.intro (isCompact_closedBall x s) fun y hy => ?_
    by_contra hne
    have hm := mem_euclideanBall_of_ne_zero hs h0 (right_ne_zero_of_mul hne)
    exact hy (Metric.ball_subset_closedBall (euclideanBall_subset_metricBall h0 hm))
  simpa only [smul_eq_mul] using hh.integrable_smul_left_of_hasCompactSupport hc hcs

/-- A rescaled average of bounded data. -/
theorem abs_scaleAvg_le_of_bound {φ h : Vec d → ℝ} (hφ : Continuous φ)
    (hs : ∀ z, 1 ≤ vecNormSq z → φ z = 0) {M : ℝ} (hM : ∀ y, |h y| ≤ M)
    {s : ℝ} (h0 : 0 < s) (x : Vec d) : |scaleAvg φ h s x| ≤ M * ∫ z, |φ z| := by
  rw [← integral_comp_rescale (fun z => |φ z|) h0 x, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (f := fun y => (s ^ d)⁻¹ * φ (s⁻¹ • (y - x)) * h y)
    ((integrable_rescale hφ.abs (fun z hz => by simp [hs z hz]) h0 x).const_mul M)
    (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s ^ d)⁻¹),
    mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM y) (by positivity)

private theorem abs_integral_mul_le_setIntegral {k h : Vec d → ℝ} {B : ℝ} {E : Set (Vec d)}
    (hh : IntegrableOn h E) (hk : ∀ y, |k y| ≤ B)
    (hz : ∀ y ∉ E, k y = 0) : |∫ y, k y * h y| ≤ B * ∫ y in E, |h y| := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := E)
    (fun y hy => by rw [hz y hy, zero_mul]), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (f := fun y => k y * h y) (hh.norm.const_mul B)
    (.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hk y) (abs_nonneg _)

/-- A rescaled average controlled by the mass of the data on the ball. -/
theorem abs_scaleAvg_le_setIntegral {φ h : Vec d → ℝ}
    (hs : ∀ z, 1 ≤ vecNormSq z → φ z = 0) {B : ℝ} (hB : ∀ z, |φ z| ≤ B) {s : ℝ} (h0 : 0 < s)
    {x : Vec d} {E : Set (Vec d)} (hh : IntegrableOn h E)
    (hsub : euclideanBall x s ⊆ E) :
    |scaleAvg φ h s x| ≤ (s ^ d)⁻¹ * B * ∫ y in E, |h y| := by
  refine abs_integral_mul_le_setIntegral hh (fun y => ?_) fun y hy => ?_
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s ^ d)⁻¹)]
    exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  · by_contra hne
    exact hy (hsub (mem_euclideanBall_of_ne_zero hs h0 (right_ne_zero_of_mul hne)))

private theorem norm_rescale_sub (s : ℝ) (h0 : 0 < s) (x x' y : Vec d) :
    ‖s⁻¹ • (y - x) - s⁻¹ • (y - x')‖ = ‖x - x'‖ / s := by
  rw [← smul_sub, sub_sub_sub_cancel_left, norm_smul, norm_inv, Real.norm_of_nonneg h0.le,
    norm_sub_rev, inv_mul_eq_div]

/-- Increment of a rescaled average, controlled by the mass of the data. -/
theorem abs_scaleAvg_sub_le_setIntegral {φ h : Vec d → ℝ} (hφ : Continuous φ)
    (hs : ∀ z, 1 ≤ vecNormSq z → φ z = 0) {L : NNReal} (hL : LipschitzWith L φ)
    (hh : LocallyIntegrable h) {s : ℝ} (h0 : 0 < s) {x x' : Vec d} {E : Set (Vec d)}
    (hhE : IntegrableOn h E) (hsub : euclideanBall x s ⊆ E)
    (hsub' : euclideanBall x' s ⊆ E) :
    |scaleAvg φ h s x - scaleAvg φ h s x'| ≤
      (s ^ d)⁻¹ * (L * (‖x - x'‖ / s)) * ∫ y in E, |h y| := by
  unfold scaleAvg
  rw [← integral_sub (integrable_scaleAvg hφ hs hh h0 x) (integrable_scaleAvg hφ hs hh h0 x')]
  simp_rw [← sub_mul, ← mul_sub]
  refine abs_integral_mul_le_setIntegral hhE (fun y => ?_) fun y hy => ?_
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s ^ d)⁻¹), ← norm_rescale_sub s h0 x x' y]
    exact mul_le_mul_of_nonneg_left (hL.dist_le_mul _ _ |>.trans_eq (by rw [dist_eq_norm]))
      (by positivity)
  · have hx : φ (s⁻¹ • (y - x)) = 0 := by
      by_contra hne
      exact hy (hsub (mem_euclideanBall_of_ne_zero hs h0 hne))
    have hx' : φ (s⁻¹ • (y - x')) = 0 := by
      by_contra hne
      exact hy (hsub' (mem_euclideanBall_of_ne_zero hs h0 hne))
    rw [hx, hx', sub_zero, mul_zero]

/-- Increment of a rescaled average of bounded data: it is at most `C min(1, |x - x'| / s)`. -/
theorem exists_abs_scaleAvg_sub_le_of_bound {φ : Vec d → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hs : ∀ z, 1 ≤ vecNormSq z → φ z = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h : Vec d → ℝ), AEStronglyMeasurable h → ∀ M : ℝ, (∀ y, |h y| ≤ M) →
      ∀ s, 0 < s → ∀ x x' : Vec d,
        |scaleAvg φ h s x - scaleAvg φ h s x'| ≤ C * M * min 1 (‖x - x'‖ / s) := by
  obtain ⟨L, hL⟩ :=
    hφ.lipschitzWith_of_hasCompactSupport (hasCompactSupport_of_eq_zero_of_one_le hs) one_ne_zero
  have hI : 0 ≤ ∫ z, |φ z| := integral_nonneg fun _ => abs_nonneg _
  let V : ℝ := volume.real (Metric.closedBall (0 : Vec d) 2)
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨L * V + 2 * ∫ z, |φ z|, by positivity, fun h hm M hM s h0 x x' => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hloc : LocallyIntegrable h :=
    (locallyIntegrable_const M).mono hm
      (.of_forall fun y => by simpa [abs_of_nonneg hM0] using hM y)
  rcases le_or_gt (‖x - x'‖ / s) 1 with hle | hgt
  · rw [min_eq_right hle]
    set a : Vec d := s⁻¹ • (x - x') with ha
    have hna : ‖a‖ = ‖x - x'‖ / s := by
      rw [ha, norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_eq_div]
    have hshift : ∀ y : Vec d, s⁻¹ • (y - x') = s⁻¹ • (y - x) + a := fun y => by
      rw [ha, ← smul_add, sub_add_sub_cancel]
    have hψ : Continuous fun z => |φ z - φ (z + a)| :=
      (hφ.continuous.sub (hφ.continuous.comp (continuous_add_const a))).abs
    have hsupp : ∀ z ∉ Metric.closedBall (0 : Vec d) 2, |φ z - φ (z + a)| = 0 := by
      intro z hz
      rw [mem_closedBall_zero_iff, not_le] at hz
      have hunit : ∀ w : Vec d, φ w ≠ 0 → ‖w‖ ≤ 1 := fun w hw => by
        have hm : w ∈ euclideanBall 0 1 := by
          simpa [euclideanBall, euclideanSqDist] using lt_of_not_ge fun hc => hw (hs w hc)
        exact mem_closedBall_zero_iff.1
          (Metric.ball_subset_closedBall (euclideanBall_subset_metricBall one_pos hm))
      have h1 : φ z = 0 := by
        by_contra hne
        linarith [hunit z hne]
      have h2 : φ (z + a) = 0 := by
        by_contra hne
        have := hunit _ hne
        have h3 := norm_le_add_norm_add z a
        linarith [hna ▸ hle]
      rw [h1, h2, sub_zero, abs_zero]
    have hψi : Integrable fun z => |φ z - φ (z + a)| :=
      hψ.integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall _ _) hsupp)
    have hbound : ∫ z, |φ z - φ (z + a)| ≤ L * ‖a‖ * V := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp]
      refine (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const
        (f := fun z => |φ z - φ (z + a)|) measure_closedBall_lt_top fun z _ => ?_)
      rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
      refine (hL.norm_sub_le _ _).trans_eq ?_
      rw [sub_add_cancel_left, norm_neg]
    have hdiff : |scaleAvg φ h s x - scaleAvg φ h s x'| ≤ M * ∫ z, |φ z - φ (z + a)| := by
      unfold scaleAvg
      rw [← integral_sub (integrable_scaleAvg hφ.continuous hs hloc h0 x)
        (integrable_scaleAvg hφ.continuous hs hloc h0 x'),
        ← integral_comp_rescale (fun z => |φ z - φ (z + a)|) h0 x, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (f := fun y =>
        (s ^ d)⁻¹ * φ (s⁻¹ • (y - x)) * h y - (s ^ d)⁻¹ * φ (s⁻¹ • (y - x')) * h y)
        (((hψi.comp_smul (inv_ne_zero h0.ne')).comp_sub_right x |>.const_mul _).const_mul M)
        (.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, ← sub_mul, ← mul_sub, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (s ^ d)⁻¹), hshift y, mul_comm M]
      exact mul_le_mul_of_nonneg_left (hM y) (by positivity)
    calc
      _ ≤ M * (L * ‖a‖ * V) := hdiff.trans (mul_le_mul_of_nonneg_left hbound hM0)
      _ = L * V * M * (‖x - x'‖ / s) := by rw [hna]; ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_left hgt.le, mul_one]
    calc
      _ ≤ |scaleAvg φ h s x| + |scaleAvg φ h s x'| := abs_sub _ _
      _ ≤ M * (∫ z, |φ z|) + M * ∫ z, |φ z| :=
        add_le_add (abs_scaleAvg_le_of_bound hφ.continuous hs hM h0 x)
          (abs_scaleAvg_le_of_bound hφ.continuous hs hM h0 x')
      _ = (2 * ∫ z, |φ z|) * M := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

end AnomalousScaling.Prelim.ShellLocal
