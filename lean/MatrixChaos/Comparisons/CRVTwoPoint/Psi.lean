module

public import MatrixChaos.Comparisons.CRVTwoPoint.Laplace
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The limiting two-point function `Ψ`

`crvPsi d θ k = d² ∬ (u · v)² exp (k ((1 + θ) (u · v)² - θ)) dσ(u) dσ(v)` is the limit of the
normalized two-point function of the matrix exponentials of a Gaussian pair as the variance tends
to infinity at fixed covariance `k`. It is continuous and positive, and
`Ψ(k) ~ C e^k k^{-(d-1)/2}` as `k → ∞`. -/

public section

open MeasureTheory Matrix Filter Topology Asymptotics

namespace MatrixChaos.Comparisons

variable {d : ℕ}

/-- The function `Ψ(k) = d² ∬ (u · v)² exp (k ((1 + θ) (u · v)² - θ)) dσ(u) dσ(v)`, where `σ` is
the uniform probability measure on the unit sphere of `ℝ^d`. -/
@[expose] noncomputable def crvPsi (d : ℕ) (θ k : ℝ) : ℝ :=
  (d : ℝ) ^ 2 * ∫ u, ∫ v, (u ⬝ᵥ v) ^ 2 * Real.exp (k * ((1 + θ) * (u ⬝ᵥ v) ^ 2 - θ))
    ∂crvSphere d ∂crvSphere d

private noncomputable def psiInt (θ k x : ℝ) : ℝ := x ^ 2 * Real.exp (k * ((1 + θ) * x ^ 2 - θ))

private theorem crvPsi_eq (hd : 0 < d) (θ k : ℝ) :
    crvPsi d θ k = (d : ℝ) ^ 2 * ∫ w, psiInt θ k (w ⬝ᵥ crvE d) ∂crvSphere d := by
  rw [crvPsi, integral_congr_ae (g := fun _ => ∫ w, psiInt θ k (w ⬝ᵥ crvE d) ∂crvSphere d),
    integral_const, probReal_univ, one_smul]
  filter_upwards [ae_crvSphere hd] with u hu
  rw [← integral_crvSphere_dot hu (crvE_dot_self hd) (psiInt θ k)]
  exact integral_congr_ae (Eventually.of_forall fun v => by
    simp only [psiInt, dotProduct_comm u v])

private theorem abs_exponent_le (θ k : ℝ) {x : ℝ} (hx : x ^ 2 ≤ 1) :
    |k * ((1 + θ) * x ^ 2 - θ)| ≤ |k| * (|1 + θ| + |θ|) := by
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
  exact add_le_add_left (mul_le_of_le_one_right (abs_nonneg _) hx) _

private theorem continuous_psiInt (θ k : ℝ) :
    Continuous fun w : Fin d → ℝ => psiInt θ k (w ⬝ᵥ crvE d) := by
  unfold psiInt dotProduct; fun_prop

private theorem psiInt_le (θ : ℝ) {k K x : ℝ} (hk : |k| ≤ K) (hx : x ^ 2 ≤ 1) :
    ‖psiInt θ k x‖ ≤ Real.exp (K * (|1 + θ| + |θ|)) := by
  rw [psiInt, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_left (Real.exp_pos _).le hx).trans (Real.exp_le_exp.2 ?_)
  exact ((le_abs_self _).trans (abs_exponent_le θ k hx)).trans
    (mul_le_mul_of_nonneg_right hk (by positivity))

private theorem integrable_psiInt (hd : 0 < d) (θ k : ℝ) :
    Integrable (fun w => psiInt θ k (w ⬝ᵥ crvE d)) (crvSphere d) :=
  Integrable.of_bound (continuous_psiInt θ k).aestronglyMeasurable _
    ((ae_crvSphere hd).mono fun _ hw => psiInt_le θ le_rfl (crvDot_sq_le hw (crvE_dot_self hd)))

theorem continuous_crvPsi (hd : 0 < d) (θ : ℝ) : Continuous (crvPsi d θ) := by
  simp only [funext (crvPsi_eq hd θ)]
  refine continuous_const.mul (continuous_iff_continuousAt.2 fun k₀ => ?_)
  refine continuousAt_of_dominated
    (bound := fun _ => Real.exp ((|k₀| + 1) * (|1 + θ| + |θ|)))
    (Eventually.of_forall fun k => (continuous_psiInt θ k).aestronglyMeasurable) ?_
    (integrable_const _) (Eventually.of_forall fun w => ?_)
  · filter_upwards [Metric.ball_mem_nhds k₀ one_pos] with k hk
    refine (ae_crvSphere hd).mono fun w hw => psiInt_le θ ?_ (crvDot_sq_le hw (crvE_dot_self hd))
    have h1 : |k - k₀| < 1 := hk
    have h2 := abs_add_le k₀ (k - k₀)
    rw [add_sub_cancel] at h2
    linarith
  · unfold psiInt; fun_prop

theorem crvPsi_pos (hd : 0 < d) (θ k : ℝ) : 0 < crvPsi d θ k := by
  have hd' : (0 : ℝ) < d := mod_cast hd
  rw [crvPsi_eq hd]
  refine mul_pos (by positivity) ?_
  have h : (d : ℝ)⁻¹ * Real.exp (-(|k| * (|1 + θ| + |θ|))) ≤
      ∫ w, psiInt θ k (w ⬝ᵥ crvE d) ∂crvSphere d := by
    rw [← integral_crvSphere_dot_sq hd (crvE_dot_self hd), ← integral_mul_const]
    refine integral_mono_of_nonneg (Eventually.of_forall fun w => by positivity)
      (integrable_psiInt hd θ k) ?_
    filter_upwards [ae_crvSphere hd] with w hw
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_of_abs_le
      (abs_exponent_le θ k (crvDot_sq_le hw (crvE_dot_self hd))))) (sq_nonneg _)
  exact lt_of_lt_of_le (by positivity) h

private theorem mul_exp_neg_le {b t : ℝ} (hb : 0 < b) :
    t * Real.exp (-(b * t)) ≤ 2 / b * Real.exp (-(b / 2 * t)) := by
  have h : b / 2 * t ≤ Real.exp (b / 2 * t) := by linarith [Real.add_one_le_exp (b / 2 * t)]
  have h1 := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(b * t))).le
  rw [← Real.exp_add, show b / 2 * t + -(b * t) = -(b / 2 * t) by ring] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg zero_le_two hb.le)
  refine le_of_eq_of_le ?_ h2
  field_simp

/-- **Asymptotics of `Ψ`**: `Ψ(k) ~ C e^k k^{-(d-1)/2}` as `k → ∞`, with `C ∈ (0, ∞)`. -/
theorem crvPsi_isEquivalent (hd : 0 < d) {θ : ℝ} (hθ : -1 < θ) : ∃ C : ℝ, 0 < C ∧
    crvPsi d θ ~[atTop] fun k => C * Real.exp k * k ^ (-((d : ℝ) - 1) / 2) := by
  obtain ⟨κ, hκ, hlim⟩ := exists_tendsto_crvPhi hd
  have he := crvE_dot_self hd
  have hd' : (0 : ℝ) < d := mod_cast hd
  have ha : 0 < 1 + θ := by linarith
  set ρ : ℝ := ((d : ℝ) - 1) / 2 with hρ
  let r (b : ℝ) : ℝ := ∫ w, (1 - (w ⬝ᵥ crvE d) ^ 2) *
    Real.exp (-(b * (1 - (w ⬝ᵥ crvE d) ^ 2))) ∂crvSphere d
  have hri (b : ℝ) : Integrable (fun w => (1 - (w ⬝ᵥ crvE d) ^ 2) *
      Real.exp (-(b * (1 - (w ⬝ᵥ crvE d) ^ 2)))) (crvSphere d) := by
    refine (integrable_crvPhi hd he b).bdd_mul (c := 1) ?_ ?_
    · have : Continuous fun w : Fin d → ℝ => 1 - (w ⬝ᵥ crvE d) ^ 2 := by
        unfold dotProduct; fun_prop
      exact this.aestronglyMeasurable
    · filter_upwards [ae_crvSphere hd] with w hw
      have h1 := crvDot_sq_le hw he
      rw [Real.norm_of_nonneg (by linarith)]
      linarith [sq_nonneg (w ⬝ᵥ crvE d)]
  have hr0 (b : ℝ) : 0 ≤ r b := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_crvSphere hd] with w hw
    have h1 := crvDot_sq_le hw he
    exact mul_nonneg (by linarith) (Real.exp_pos _).le
  have hr1 {b : ℝ} (hb : 0 < b) : r b ≤ 2 / b * crvPhi d (b / 2) := by
    rw [crvPhi, ← integral_const_mul]
    exact integral_mono (hri b) ((integrable_crvPhi hd he (b / 2)).const_mul (2 / b))
      fun w => mul_exp_neg_le hb
  have hΨ (k : ℝ) : crvPsi d θ k =
      (d : ℝ) ^ 2 * (Real.exp k * (crvPhi d (k * (1 + θ)) - r (k * (1 + θ)))) := by
    rw [crvPsi_eq hd, crvPhi, ← integral_sub (integrable_crvPhi hd he _) (hri _)]
    rw [← integral_const_mul (Real.exp k)]
    refine congrArg _ (integral_congr_ae (Eventually.of_forall fun w => ?_))
    simp only [psiInt]
    rw [show k * ((1 + θ) * (w ⬝ᵥ crvE d) ^ 2 - θ) =
      k + -(k * (1 + θ) * (1 - (w ⬝ᵥ crvE d) ^ 2)) by ring, Real.exp_add]
    ring
  have hrlim : Tendsto (fun b : ℝ => b ^ ρ * r b) atTop (𝓝 0) := by
    have h1 : Tendsto (fun b : ℝ => 2 / b * (2 ^ ρ * ((b / 2) ^ ρ * crvPhi d (b / 2)))) atTop
        (𝓝 0) := by
      have h2 := (hlim.comp (tendsto_id.atTop_div_const (r := (2 : ℝ)) two_pos)).const_mul (2 ^ ρ)
      simpa using (tendsto_const_nhds (x := (2 : ℝ)).div_atTop tendsto_id).mul h2
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [eventually_ge_atTop 0] with b hb
      exact mul_nonneg (Real.rpow_nonneg hb _) (hr0 b)
    · filter_upwards [eventually_gt_atTop 0] with b hb
      refine (mul_le_mul_of_nonneg_left (hr1 hb) (Real.rpow_nonneg hb.le _)).trans_eq ?_
      rw [← mul_assoc (2 ^ ρ : ℝ), ← Real.mul_rpow two_pos.le (by positivity),
        mul_div_cancel₀ _ two_ne_zero]
      ring
  have hmain : Tendsto (fun k : ℝ => k ^ ρ * Real.exp (-k) * crvPsi d θ k) atTop
      (𝓝 ((d : ℝ) ^ 2 * (1 + θ) ^ (-ρ) * κ)) := by
    have h1 := ((hlim.sub hrlim).comp (tendsto_id.atTop_mul_const ha)).const_mul
      ((d : ℝ) ^ 2 * (1 + θ) ^ (-ρ))
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have h2 : (1 + θ) ^ (-ρ) * (1 + θ) ^ ρ = 1 := by
      rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
    have h3 : Real.exp (-k) * Real.exp k = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    simp only [Function.comp_apply, id, hΨ, Real.mul_rpow hk.le ha.le]
    linear_combination ((d : ℝ) ^ 2 * k ^ ρ *
      (crvPhi d (k * (1 + θ)) - r (k * (1 + θ)))) * (h2 - h3)
  have hC : 0 < (d : ℝ) ^ 2 * (1 + θ) ^ (-ρ) * κ := by
    have := Real.rpow_pos_of_pos ha (-ρ)
    positivity
  refine ⟨_, hC, isEquivalent_of_tendsto_one ?_⟩
  have h1 := hmain.div_const ((d : ℝ) ^ 2 * (1 + θ) ^ (-ρ) * κ)
  rw [div_self hC.ne'] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have h2 : k ^ (-((d : ℝ) - 1) / 2) = (k ^ ρ)⁻¹ := by
    rw [← Real.rpow_neg hk.le, hρ, neg_div]
  rw [Pi.div_apply, h2, Real.exp_neg]
  have := Real.rpow_pos_of_pos hk ρ
  field_simp

end MatrixChaos.Comparisons
