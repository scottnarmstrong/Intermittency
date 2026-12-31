module

public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Homogeneous
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The pairings of the mean field with the truncated kernels

Step D3 of `sections/13-bshells.tex` (lines 214–216): for a bounded function `φ` supported in
`½ 3^{r₀} ≤ |w|_∞ ≤ ½ 3^L`, the pairings `T(n)` with the kernel truncated at the length `3^{-n}` do
not depend on `n` for `n > -r₀`, are small for `n < -L`, and have bounded increments. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Set
open AnomalousScaling QuenchedIntermittency.ShellGrowth
open scoped ContDiff

namespace QuenchedIntermittency.ShellQuadrupole

variable {d : ℕ}

/-- The kernel `3^{nd} k(3^n w)`, truncated at the length `3^{-n}`. -/
@[expose] noncomputable def scaledKernel (i b : Fin d) (n : ℤ) (w : Vec d) : ℝ :=
  ((3 : ℝ) ^ n) ^ d * smoothKernel i b ((3 : ℝ) ^ n • w)

/-- The pairing `T(n) = ∫ φ(w) 3^{nd} k(3^n w) dw`. -/
@[expose] noncomputable def truncPairing (φ : Vec d → ℝ) (i b : Fin d) (n : ℤ) : ℝ :=
  ∫ w, φ w * scaledKernel i b n w

theorem continuous_scaledKernel (i b : Fin d) (n : ℤ) : Continuous (scaledKernel i b n) :=
  continuous_const.mul ((contDiff_smoothKernel i b).continuous.comp (continuous_const_smul _))

theorem scaledKernel_of_gt (i b : Fin d) {n : ℤ} {w : Vec d} (h : 1 < (3 : ℝ) ^ n * vecNorm w) :
    scaledKernel i b n w = dipoleKernel i b w := by
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  rw [scaledKernel, smoothKernel_of_gt i b (by rwa [quad_vecNorm_smul, abs_of_pos h3]),
    dipoleKernel_eq, homogKernel_smul _ h3]

theorem contDiff_dipoleAngle (i b : Fin d) : ContDiff ℝ ∞ (dipoleAngle i b) := by
  unfold dipoleAngle
  fun_prop

/-- The truncated kernel is bounded. -/
theorem exists_smoothKernel_bound (i b : Fin d) :
    ∃ C : ℝ, 0 < C ∧ ∀ w, |smoothKernel i b w| ≤ C := by
  obtain ⟨C₁, h₁⟩ := (isCompact_closedBall (0 : Vec d) 1).exists_bound_of_continuousOn
    (contDiff_smoothKernel i b).continuous.continuousOn
  obtain ⟨C₂, hC₂, h₂⟩ := exists_homogKernel_bounds (contDiff_dipoleAngle i b)
  refine ⟨|C₁| + C₂, by positivity, fun w ↦ ?_⟩
  rcases le_or_gt (vecNorm w) 1 with hw | hw
  · have := h₁ w (mem_closedBall_zero_iff.2 ((norm_le_vecNorm w).trans hw))
    exact this.trans ((le_abs_self _).trans (le_add_of_nonneg_right hC₂.le))
  · rw [smoothKernel_of_gt i b hw, dipoleKernel_eq]
    refine ((h₂ w).1.trans (mul_le_of_le_one_right hC₂.le ?_)).trans
      (le_add_of_nonneg_left (abs_nonneg _))
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hw.le)

/-- **The three bounds for the pairings.** -/
theorem exists_truncPairing_bounds (hd : 0 < d) (i b : Fin d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : Vec d → ℝ) (B : ℝ) (r₀ L : ℕ), Continuous φ → 0 ≤ B →
      (∀ w, |φ w| ≤ B) → (∀ w, φ w ≠ 0 → (3 : ℝ) ^ r₀ / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ (3 : ℝ) ^ L / 2) →
      (∀ n : ℤ, 1 - r₀ ≤ n → truncPairing φ i b n = ∫ w, φ w * dipoleKernel i b w) ∧
      (∀ n : ℤ, n ≤ -L → |truncPairing φ i b n| ≤ C * B * (3 : ℝ) ^ (n + L)) ∧
      ∀ n : ℤ, |truncPairing φ i b (n + 1) - truncPairing φ i b n| ≤ C * B := by
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨C₀, hC₀, hk⟩ := exists_smoothKernel_bound i b
  let D (w : Vec d) : ℝ := (3 : ℝ) ^ d * smoothKernel i b ((3 : ℝ) • w) - smoothKernel i b w
  have hDc : Continuous D := by
    have := (contDiff_smoothKernel i b).continuous
    fun_prop
  have hD0 (w : Vec d) (hw : 1 < vecNorm w) : D w = 0 := by
    have h1 := scaledKernel_of_gt i b (n := 1) (w := w) (by rw [zpow_one]; linarith)
    rw [scaledKernel, zpow_one] at h1
    simp only [D]
    rw [h1, smoothKernel_of_gt i b hw, sub_self]
  have hDi : Integrable (fun w ↦ |D w|) :=
    (hDc.integrable_of_hasCompactSupport (hasCompactSupport_of_vecNorm hD0)).abs
  refine ⟨C₀ + ∫ w, |D w|, add_pos_of_pos_of_nonneg hC₀ (integral_nonneg fun _ ↦ abs_nonneg _),
    fun φ B r₀ L hφ hB hφB hs ↦ ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, fun n ↦ ?_⟩⟩
  · refine integral_congr_ae (.of_forall fun w ↦ ?_)
    by_cases hw : φ w = 0
    · simp only [hw, zero_mul]
    · simp only
      rw [scaledKernel_of_gt]
      have h1 : (3 : ℝ) ^ (1 - (r₀ : ℤ)) ≤ 3 ^ n := zpow_le_zpow_right₀ (by norm_num) hn
      have h2 : (3 : ℝ) ^ (1 - (r₀ : ℤ)) * (3 ^ r₀ / 2) = 3 / 2 := by
        rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one, zpow_natCast]
        field_simp
      have h3 := mul_le_mul h1 ((hs w hw).1.trans (norm_le_vecNorm w)) (by positivity) (by positivity)
      linarith
  · have hI : 0 ≤ ∫ w, |D w| := integral_nonneg fun _ ↦ abs_nonneg _
    let K : Set (Vec d) := Metric.closedBall 0 ((3 : ℝ) ^ L / 2)
    have hv : volume.real K = ((3 : ℝ) ^ L) ^ d := by
      rw [Measure.real, Real.volume_pi_closedBall _ (by positivity),
        ENNReal.toReal_ofReal (by positivity), Fintype.card_fin]
      congr 1
      ring
    have h3 : (0 : ℝ) < 3 ^ n := by positivity
    have e : truncPairing φ i b n = ∫ w in K, φ w * scaledKernel i b n w := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ ?_).symm
      have : φ w = 0 := by
        by_contra h
        exact hw (mem_closedBall_zero_iff.2 (hs w h).2)
      rw [this, zero_mul]
    have hb := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := K)
      (f := fun w ↦ φ w * scaledKernel i b n w) (C := B * (((3 : ℝ) ^ n) ^ d * C₀))
      measure_closedBall_lt_top fun w _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, scaledKernel, abs_mul, abs_of_pos (pow_pos h3 d)]
        exact mul_le_mul (hφB w) (mul_le_mul_of_nonneg_left (hk _) (by positivity)) (by positivity) hB
    rw [e, ← Real.norm_eq_abs]
    refine hb.trans ?_
    rw [hv]
    have h4 : ((3 : ℝ) ^ n) ^ d * ((3 : ℝ) ^ L) ^ d ≤ 3 ^ (n + L) := by
      rw [← mul_pow, ← zpow_natCast (3 : ℝ) L, ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
      exact pow_le_of_le_one (by positivity) (zpow_le_one_of_nonpos₀ (by norm_num) (by omega)) hd.ne'
    calc B * (((3 : ℝ) ^ n) ^ d * C₀) * ((3 : ℝ) ^ L) ^ d
        = C₀ * B * (((3 : ℝ) ^ n) ^ d * ((3 : ℝ) ^ L) ^ d) := by ring
      _ ≤ C₀ * B * 3 ^ (n + L) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hB) (by positivity)
        linarith
  · have hcs : HasCompactSupport φ := HasCompactSupport.intro
      (isCompact_closedBall (0 : Vec d) ((3 : ℝ) ^ L / 2)) fun w hw ↦ by
        by_contra h
        exact hw (mem_closedBall_zero_iff.2 (hs w h).2)
    have hi (n : ℤ) : Integrable fun w ↦ φ w * scaledKernel i b n w :=
      (hφ.mul (continuous_scaledKernel i b n)).integrable_of_hasCompactSupport hcs.mul_right
    have h3 : (0 : ℝ) < 3 ^ n := by positivity
    have e (w : Vec d) : scaledKernel i b (n + 1) w - scaledKernel i b n w =
        ((3 : ℝ) ^ n) ^ d * D ((3 : ℝ) ^ n • w) := by
      simp only [scaledKernel, D, smul_smul, zpow_add_one₀ (by norm_num : (3 : ℝ) ≠ 0), mul_pow,
        mul_comm (3 : ℝ) (3 ^ n)]
      ring
    have hs' := Measure.integral_comp_smul (volume : Measure (Vec d)) (fun w ↦ |D w|) ((3 : ℝ) ^ n)
    rw [Module.finrank_fin_fun, abs_of_pos (by positivity), smul_eq_mul] at hs'
    have hDs : Integrable fun w : Vec d ↦ B * (((3 : ℝ) ^ n) ^ d * |D ((3 : ℝ) ^ n • w)|) :=
      ((hDi.comp_smul h3.ne').const_mul _).const_mul _
    rw [truncPairing, truncPairing, ← integral_sub (hi _) (hi _), ← Real.norm_eq_abs]
    have h5 : ∫ w : Vec d, B * (((3 : ℝ) ^ n) ^ d * |D ((3 : ℝ) ^ n • w)|) = B * ∫ w, |D w| := by
      rw [integral_const_mul, integral_const_mul, hs']
      field_simp
    refine (norm_integral_le_of_norm_le hDs (.of_forall fun w ↦ ?_)).trans (h5.trans_le ?_)
    · rw [← mul_sub, e, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (pow_pos h3 d)]
      exact mul_le_mul_of_nonneg_right (hφB w) (by positivity)
    · nlinarith [mul_nonneg hC₀.le hB]

end QuenchedIntermittency.ShellQuadrupole
