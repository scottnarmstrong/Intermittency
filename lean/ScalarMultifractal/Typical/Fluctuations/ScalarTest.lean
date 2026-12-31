module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The test functions of the density (Proposition 10.11, Step 2)

Source: `sections/10b-heights.tex:139`. For a smooth compactly supported `f` the function
`y ↦ y f ((log y - m) / σ)` is smooth if `m / σ` is large; its first four derivatives, its Lipschitz
constant and its supremum are bounded. The bounds of derivatives of products and compositions, up to
the order four. -/

public section

open Set
open scoped ContDiff

namespace ScalarMultifractal.Typical.Fluctuations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first four derivatives of a product. -/
theorem norm_iteratedFDerivWithin_mul_le_of_le {s : Set E} (hs : UniqueDiffOn ℝ s) {F G : E → ℝ}
    (hF : ContDiffOn ℝ 4 F s)
    (hG : ContDiffOn ℝ 4 G s) {x : E} (hx : x ∈ s) {A B : ℝ}
    (hA : ∀ i : ℕ, i ≤ 4 → ‖iteratedFDerivWithin ℝ i F s x‖ ≤ A)
    (hB : ∀ i : ℕ, i ≤ 4 → ‖iteratedFDerivWithin ℝ i G s x‖ ≤ B) (n : ℕ) (hn : n ≤ 4) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ F y * G y) s x‖ ≤ 16 * A * B := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by norm_num))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (by norm_num))
  refine (norm_iteratedFDerivWithin_mul_le (N := 4) hF hG hs hx (by exact_mod_cast hn)).trans ?_
  calc _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [mul_assoc]
        have hi' : i ≤ n := by simpa [Nat.lt_succ_iff] using hi
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hA i (by omega)) (hB (n - i) (by omega))
          (norm_nonneg _) hA0) (Nat.cast_nonneg _)
    _ = 2 ^ n * (A * B) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n
    _ ≤ 2 ^ 4 * (A * B) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn)
      (by positivity)
    _ = _ := by ring

/-- The first four derivatives of a composition with a function of one variable. -/
theorem norm_iteratedFDerivWithin_comp_le_of_le {s : Set E} (hs : UniqueDiffOn ℝ s) {F : ℝ → ℝ}
    {G : E → ℝ} (hF : ContDiff ℝ 4 F)
    (hG : ContDiffOn ℝ 4 G s) {x : E} (hx : x ∈ s) {A D : ℝ} (hD1 : 1 ≤ D)
    (hA : ∀ i : ℕ, i ≤ 4 → ‖iteratedFDeriv ℝ i F (G x)‖ ≤ A)
    (hD : ∀ i : ℕ, 1 ≤ i → i ≤ 4 → ‖iteratedFDerivWithin ℝ i G s x‖ ≤ D) (n : ℕ) (hn : n ≤ 4) :
    ‖iteratedFDerivWithin ℝ n (fun y ↦ F (G y)) s x‖ ≤ 24 * A * D ^ 4 := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by norm_num))
  have h := norm_iteratedFDerivWithin_comp_le (N := 4) (hF.contDiffOn (s := univ)) hG (n := n)
    (by exact_mod_cast hn) uniqueDiffOn_univ hs
    (mapsTo_univ _ _) hx (C := A) (D := D)
    (fun i hi ↦ by rw [iteratedFDerivWithin_univ]; exact hA i (hi.trans hn))
    fun i h1 hi ↦ (hD i h1 (hi.trans hn)).trans (le_self_pow₀ hD1 (by omega))
  refine h.trans ?_
  have h1 : (n.factorial : ℝ) ≤ 24 := by exact_mod_cast (Nat.factorial_le hn).trans (by decide)
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 hA0) (pow_le_pow_right₀ hD1 hn) (by positivity)
    (by positivity)

/-- The function `y ↦ y f ((log y - m) / σ)`. -/
@[expose] noncomputable def logTest (f : ℝ → ℝ) (m σ y : ℝ) : ℝ := y * f ((Real.log y - m) / σ)

section LogTest

variable {f : ℝ → ℝ} {R m σ : ℝ}

private theorem contDiff_four (hf : ContDiff ℝ ∞ f)
    : ContDiff ℝ 4 f := by exact_mod_cast contDiff_infty.1 hf 4

/-- The test function vanishes near zero. -/
private theorem logTest_eq_zero (hR : ∀ z, R ≤ |z| → f z = 0) (hσ : 0 < σ) (hm : R * σ ≤ m) {y : ℝ}
    (hy : |y| < 1) :
    logTest f m σ y = 0 := by
  rcases eq_or_ne y 0 with rfl | h0
  · simp [logTest]
  · have h1 : Real.log y ≤ 0 := by
      rw [← Real.log_abs]
      exact Real.log_nonpos (abs_nonneg _) hy.le
    have h2 : R ≤ |(Real.log y - m) / σ| := by
      rw [abs_div, abs_of_pos hσ, le_div_iff₀ hσ]
      exact (le_trans hm (by linarith)).trans (neg_le_abs _)
    rw [logTest, hR _ h2, mul_zero]

private theorem contDiff_logTest (hf : ContDiff ℝ ∞ f) (hR : ∀ z, R ≤ |z| → f z = 0) (hσ : 0 < σ)
    (hm : R * σ ≤ m) :
    ContDiff ℝ 4 (logTest f m σ) := by
  refine contDiff_iff_contDiffAt.2 fun y ↦ ?_
  rcases eq_or_ne y 0 with rfl | h0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with y hy
    exact logTest_eq_zero hR hσ hm (by simpa using hy)
  · have h1 : ContDiffAt ℝ 4 f ((Real.log y - m) / σ) := (contDiff_four hf).contDiffAt
    exact contDiffAt_id.mul
      (h1.comp y (((Real.contDiffAt_log.2 h0).sub contDiffAt_const).div_const σ))

/-- The derivatives of the logarithm away from zero. -/
private theorem norm_iteratedFDeriv_log_le {y : ℝ} (hy : 1 / 2 < y) (hσ : 1 ≤ σ) (i : ℕ)
    (h1 : 1 ≤ i) (h4 : i ≤ 4) :
    ‖iteratedFDerivWithin ℝ i (fun y ↦ (Real.log y - m) / σ) (Ioi (1 / 2)) y‖ ≤ 96 := by
  rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi hy, norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hd : deriv (fun y ↦ (Real.log y - m) / σ) = fun y ↦ σ⁻¹ * y⁻¹ := by
    funext y
    simp [div_eq_inv_mul]
  have hy0 : 0 < y := by linarith
  have hσ0 : 0 < σ := by linarith
  rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field, iteratedDeriv_eq_iterate,
    iter_deriv_inv', Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (inv_pos.2 hσ0), Nat.abs_cast,
      abs_of_pos (zpow_pos hy0 _)]
  have h2 : (k.factorial : ℝ) ≤
    6 := by exact_mod_cast (Nat.factorial_le (show k ≤ 3 by omega)).trans (by decide)
  have h3 : y ^ (-1 - k : ℤ) ≤ 16 := by
    have : y ^ (-1 - k : ℤ) = y⁻¹ ^ (k + 1) := by
      rw [show (-1 - k : ℤ) = -((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
        zpow_natCast, inv_pow]
    rw [this]
    have h5 : y⁻¹ ≤ 2 := by rw [inv_le_comm₀ hy0 (by norm_num)]; linarith
    calc y⁻¹ ^ (k + 1) ≤ 2 ^ (k + 1) := pow_le_pow_left₀ (by positivity) h5 _
      _ ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 16 := by norm_num
  calc _ ≤ 1 * (6 * 16) := mul_le_mul (inv_le_one_of_one_le₀ hσ)
         (mul_le_mul h2 h3 (by positivity) (by norm_num)) (by positivity) one_pos.le
    _ = 96 := by norm_num

/-- **The test function of the density.** Smoothness, the first four derivatives on the half line,
the Lipschitz constant and the supremum, with constants which depend only on `f`. -/
theorem exists_logTest_bounds (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ m σ : ℝ, 1 ≤ σ → R * σ ≤ m →
      ContDiff ℝ 4 (logTest f m σ) ∧
      (∀ y, 0 ≤ y → ∀ i : ℕ, i ≤ 4 → ‖iteratedFDeriv ℝ i (logTest f m σ) y‖ ≤ C * (1 + y)) ∧
      (∀ x y, |logTest f m σ x - logTest f m σ y| ≤ C * |x - y|) ∧
      ∀ y, 0 ≤ y → |logTest f m σ y| ≤ C * Real.exp (2 * m) := by
  obtain ⟨B, hB0, hB⟩ := hc.exists_bound_iteratedFDeriv hf 4
  obtain ⟨R₁, hR₁⟩ := hc.isCompact.isBounded.subset_closedBall 0
  set R := max R₁ 0 + 1 with hRdef
  have hR0 : 0 < R := by positivity
  have hR (z : ℝ) (hz : R ≤ |z|) : f z = 0 := by
    by_contra h
    have h1 := hR₁ (subset_tsupport f h)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h1
    linarith [le_max_left R₁ 0]
  have hf0 (z : ℝ) : |f z| ≤ B := by
    have := hB 0 (by norm_num) z
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hf1 (z : ℝ) : |deriv f z| ≤ B := by
    have := hB 1 (by norm_num) z
    rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, Real.norm_eq_abs] at this
  refine ⟨384 * 96 ^ 4 * B + 2 * B + 1, R, by positivity, hR0, fun m σ hσ hm ↦ ?_⟩
  have hσ0 : 0 < σ := by linarith
  have hsm := contDiff_logTest hf hR hσ0 hm
  refine ⟨hsm, fun y hy i hi ↦ ?_, fun x y ↦ ?_, fun y hy ↦ ?_⟩
  · rcases lt_or_ge (1 / 2) y with h | h
    · have hu : UniqueDiffOn ℝ (Ioi (1 / 2 : ℝ)) := isOpen_Ioi.uniqueDiffOn
      have hL : ContDiffOn ℝ 4 (fun y ↦ (Real.log y - m) / σ) (Ioi (1 / 2)) := fun x hx ↦
        (((Real.contDiffAt_log.2 (by have : (1 / 2 : ℝ) < x := hx; linarith)).sub
          contDiffAt_const).div_const σ).contDiffWithinAt
      have h1 (i : ℕ) (hi : i ≤ 4) : ‖iteratedFDerivWithin ℝ i (fun y : ℝ ↦ y) (Ioi (1 / 2)) y‖ ≤
        1 + y := by
        rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi h,
          norm_iteratedFDeriv_eq_norm_iteratedDeriv]
        match i with
        | 0 => rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg hy]; linarith
        | 1 => simp [iteratedDeriv_one, hy]
        | k + 2 =>
          rw [iteratedDeriv_succ', show deriv (fun y : ℝ ↦ y) = fun _ ↦ (1 : ℝ) from funext fun x ↦
            deriv_id x, iteratedDeriv_const]
          simp
          linarith
      have h2 := norm_iteratedFDerivWithin_mul_le_of_le hu contDiffOn_id
        ((contDiff_four hf).comp_contDiffOn hL)
        (show y ∈ Ioi (1 / 2 : ℝ) from h) h1
          (norm_iteratedFDerivWithin_comp_le_of_le hu (contDiff_four hf) hL h (D := 96)
          (by norm_num) (fun i hi ↦ hB i hi _) fun i hi hi' ↦ norm_iteratedFDeriv_log_le h hσ i
            hi hi') i hi
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi h] at h2
      refine h2.trans ?_
      have h3 : 0 ≤ (2 * B + 1) * (1 + y) := by positivity
      linarith
    · have h1 : logTest f m σ =ᶠ[nhds y] fun _ ↦ 0 := by
        filter_upwards [Metric.ball_mem_nhds y (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
        exact logTest_eq_zero hR hσ0 hm (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [(h1.iteratedFDeriv ℝ i).eq_of_nhds]
      have h2 : ‖iteratedFDeriv ℝ i (fun _ : ℝ ↦ (0 : ℝ)) y‖ = 0 := by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_const]
        simp
      rw [h2]
      positivity
  · have hd : ∀ x ∈ (univ : Set ℝ), ‖deriv (logTest f m σ) x‖ ≤ 2 * B := by
      intro x _
      rcases eq_or_ne x 0 with rfl | h0
      · have h1 : logTest f m σ =ᶠ[nhds 0] fun _ ↦ 0 := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with x hx
          exact logTest_eq_zero hR hσ0 hm (by simpa using hx)
        rw [h1.deriv_eq]
        simpa using hB0
      · have h1 : HasDerivAt (fun y ↦ (Real.log y - m) / σ) (x⁻¹ / σ) x :=
          ((Real.hasDerivAt_log h0).sub_const m).div_const σ
        have h2 :=
          (hasDerivAt_id x).fun_mul
          (((hf.differentiable (by simp)) ((Real.log x - m) / σ)).hasDerivAt.comp x h1)
        have h3 : deriv (logTest f m σ) x = f ((Real.log x - m) / σ) +
          deriv f ((Real.log x - m) / σ) * σ⁻¹ := by
          refine (h2.congr_deriv ?_).deriv
          simp only [id, Function.comp_apply]
          field_simp
        rw [h3, Real.norm_eq_abs]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (inv_pos.2 hσ0)]
        have := mul_le_mul (hf1 ((Real.log x - m) / σ)) (inv_le_one_of_one_le₀ hσ)
          (by positivity) hB0
        linarith [hf0 ((Real.log x - m) / σ)]
    have h1 := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun x _ ↦
      (hsm.differentiable (by norm_num)) x) hd (mem_univ y) (mem_univ x)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    have : 0 ≤ 384 * 96 ^ 4 * B + 1 := by positivity
    linarith
  · rcases hy.eq_or_lt with rfl | hy
    · simp only [logTest, zero_mul, abs_zero]
      positivity
    rcases le_or_gt R |(Real.log y - m) / σ| with h | h
    · rw [logTest, hR _ h, mul_zero, abs_zero]
      positivity
    · have h1 : Real.log y ≤ 2 * m := by
        have h2 := (le_abs_self _).trans h.le
        rw [div_le_iff₀ hσ0] at h2
        linarith
      rw [logTest, abs_mul, abs_of_pos hy, mul_comm]
      refine mul_le_mul ((hf0 _).trans ?_) ((Real.log_le_iff_le_exp hy).1 h1) hy.le (by positivity)
      have : 0 ≤ 384 * 96 ^ 4 * B + B + 1 := by positivity
      linarith

end LogTest

end ScalarMultifractal.Typical.Fluctuations
