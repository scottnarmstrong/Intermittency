module

public import MatrixChaos.Comparisons.CRVLimit.Kernel
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The limiting second moment of small balls

`∬_{B_ℓ × B_ℓ} Ψ(K(x - y)) dx dy ~ C ℓ^{2d - g_*} (g_* log(1/ℓ))^{-(d-1)/2}` as `ℓ → 0⁺`. After the
scaling `x = ℓ x'` the argument of `Ψ` is `T + w`, with `T = g_* log(1/ℓ) → ∞` and `w` bounded
below and convergent; since `Ψ(k) ~ C₀ e^k k^{-(d-1)/2}`, the integral divided by
`ℓ^{2d - g_*} T^{-(d-1)/2}` converges by domination by a multiple of `|x' - y'|^{-g_*}`. -/

public section

open MeasureTheory Filter Topology Metric Set Asymptotics

namespace MatrixChaos.Comparisons

variable {d : ℕ} {θ gstar L : ℝ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
  {Keps : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Along `T → ∞`, `Ψ(T + w) e^{-T} T^ρ → C₀ e^{w₀}` if `w → w₀`. -/
private theorem tendsto_scaled {ψ : ℝ → ℝ} {C₀ ρ w₀ : ℝ}
    (hψ : Tendsto (fun k => ψ k * Real.exp (-k) * k ^ ρ) atTop (𝓝 C₀)) {l : Filter ℝ}
    {T w : ℝ → ℝ} (hT : Tendsto T l atTop) (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun ℓ => ψ (T ℓ + w ℓ) * Real.exp (-T ℓ) * T ℓ ^ ρ) l (𝓝 (C₀ * Real.exp w₀)) := by
  have hS : Tendsto (fun ℓ => T ℓ + w ℓ) l atTop := hT.atTop_add hw
  have h1 : Tendsto (fun ℓ => T ℓ / (T ℓ + w ℓ)) l (𝓝 1) := by
    have h2 : Tendsto (fun ℓ => 1 - w ℓ / (T ℓ + w ℓ)) l (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (hw.div_atTop hS)
    rw [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hS.eventually_gt_atTop 0] with ℓ h3
    field_simp
    ring
  have h3 := ((hψ.comp hS).mul (Real.continuous_exp.continuousAt.tendsto.comp hw)).mul
    (h1.rpow_const (p := ρ) (.inl one_ne_zero))
  rw [Real.one_rpow, mul_one] at h3
  refine h3.congr' ?_
  filter_upwards [hS.eventually_gt_atTop 0, hT.eventually_gt_atTop 0] with ℓ h4 h5
  have h6 := Real.rpow_pos_of_pos h4 ρ
  simp only [Function.comp_apply]
  rw [Real.div_rpow h5.le h4.le, neg_add, Real.exp_add, Real.exp_neg (w ℓ)]
  field_simp

/-- The bound for the domination: for `T` large, uniformly in `w ≥ -M`. -/
private theorem exists_scaled_le {ψ : ℝ → ℝ} {C₀ ρ : ℝ} (hρ : 0 ≤ ρ)
    (hψ : Tendsto (fun k => ψ k * Real.exp (-k) * k ^ ρ) atTop (𝓝 C₀)) (M : ℝ) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T w : ℝ, T₀ ≤ T → -M ≤ w →
      ψ (T + w) * Real.exp (-T) * T ^ ρ ≤ (|C₀| + 1) * 2 ^ ρ * Real.exp w := by
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 (hψ.eventually
    (gt_mem_nhds (show C₀ < |C₀| + 1 by linarith [le_abs_self C₀])))
  refine ⟨2 * |M| + 2 * |k₀| + 1, by positivity, fun T w hT hw => ?_⟩
  have hM := le_abs_self M
  have hT0 : 0 < T := by linarith [abs_nonneg M, abs_nonneg k₀]
  have h1 : T / 2 ≤ T + w := by linarith [abs_nonneg k₀]
  have h0 : 0 < T + w := by linarith
  have h2 := (hk₀ (T + w) (by linarith [le_abs_self k₀, abs_nonneg k₀])).le
  have h3 : T ^ ρ ≤ 2 ^ ρ * (T + w) ^ ρ := by
    rw [← Real.mul_rpow two_pos.le h0.le]
    exact Real.rpow_le_rpow hT0.le (by linarith) hρ
  have h4 : 0 < (T + w) ^ ρ := Real.rpow_pos_of_pos h0 ρ
  have h5 : ψ (T + w) ≤ (|C₀| + 1) * Real.exp (T + w) * ((T + w) ^ ρ)⁻¹ := by
    rw [Real.exp_neg] at h2
    rw [← div_eq_mul_inv, le_div_iff₀ h4]
    have h6 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (T + w)).le
    refine le_of_eq_of_le ?_ h6
    field_simp
  calc ψ (T + w) * Real.exp (-T) * T ^ ρ
      ≤ (|C₀| + 1) * Real.exp (T + w) * ((T + w) ^ ρ)⁻¹ * Real.exp (-T) *
        (2 ^ ρ * (T + w) ^ ρ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le) h3
          (Real.rpow_nonneg hT0.le _) (by positivity)
    _ = (|C₀| + 1) * 2 ^ ρ * Real.exp w := by
        rw [Real.exp_add, Real.exp_neg]
        field_simp

/-- Scaling: `∬_{B_ℓ × B_ℓ} Ψ(K(x - y)) = ℓ^{2d} ∬_{B_1 × B_1} Ψ(K(ℓ (x - y)))`. -/
private theorem crvLimitMoment_ball (θ : ℝ) (K : EuclideanSpace ℝ (Fin d) → ℝ) {ℓ : ℝ}
    (hℓ : 0 < ℓ) : crvLimitMoment θ K (ball 0 ℓ) = ℓ ^ (2 * (d : ℝ)) *
      ∫ p in ball (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        crvPsi d θ (K (ℓ • (p.1 - p.2))) := by
  have : (volume : Measure (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h := Measure.setIntegral_comp_smul_of_pos
    (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (fun p => crvPsi d θ (K (p.1 - p.2))) (ball 0 1) hℓ
  have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) = 2 * d := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin]
    ring
  have hpow : ℓ ^ (2 * (d : ℝ)) = ℓ ^ (2 * d) := by
    rw [← Real.rpow_natCast]
    push_cast
    rfl
  rw [smul_unitBall_of_pos hℓ, hfr, ← Prod.mk_zero_zero, ← ball_prod_same, ← ball_prod_same,
    smul_eq_mul] at h
  simp only [Prod.smul_fst, Prod.smul_snd, ← smul_sub] at h
  rw [hpow, h, crvLimitMoment, mul_inv_cancel_left₀ (by positivity)]

/-- `Ψ(k) e^{-k} k^ρ → C₀ > 0`. -/
private theorem exists_tendsto_crvPsi (hd : 0 < d) (hθ : -1 < θ) : ∃ C₀ : ℝ, 0 < C₀ ∧
    Tendsto (fun k => crvPsi d θ k * Real.exp (-k) * k ^ (((d : ℝ) - 1) / 2)) atTop (𝓝 C₀) := by
  obtain ⟨C₀, hC₀, h⟩ := crvPsi_isEquivalent hd hθ
  refine ⟨C₀, hC₀, ?_⟩
  have h1 := ((isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop 0] with k hk
    positivity)).1 h).const_mul C₀
  rw [mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have h2 := Real.rpow_pos_of_pos hk (((d : ℝ) - 1) / 2)
  rw [Pi.div_apply, neg_div, Real.rpow_neg hk.le, Real.exp_neg]
  field_simp

/-- For `|z| < 2` and small `ℓ`, `K(ℓ z) = g_* log(1/ℓ) + (g_* log(L/|z|) + g(ℓ z))`. -/
private theorem crvK_smul (hL : 0 < L) {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ z, z ≠ 0 → K z = gstar * max (Real.log (L / ‖z‖)) 0 + g z) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hℓ' : ℓ < L / 2) {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) (hz2 : ‖z‖ < 2) :
    K (ℓ • z) = gstar * Real.log (1 / ℓ) + (gstar * Real.log (L / ‖z‖) + g (ℓ • z)) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : 1 ≤ L / (ℓ * ‖z‖) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    nlinarith
  rw [hK _ (smul_ne_zero hℓ.ne' hz), norm_smul, Real.norm_of_nonneg hℓ.le,
    max_eq_left (Real.log_nonneg h1), show L / (ℓ * ‖z‖) = 1 / ℓ * (L / ‖z‖) by field_simp,
    Real.log_mul (by positivity) (by positivity)]
  ring

private theorem exp_mul_log_le (hg : 0 < gstar) (hL : 0 < L) {r : ℝ} (hr : 0 < r) :
    Real.exp (gstar * Real.log (L / r)) ≤ L ^ gstar * (min r 1) ^ (-gstar) := by
  rw [mul_comm gstar, ← Real.rpow_def_of_pos (by positivity), Real.div_rpow hL.le hr.le,
    div_eq_mul_inv, ← Real.rpow_neg hr.le]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (lt_min hr one_pos)
    (min_le_left _ _) (neg_nonpos.2 hg.le)) (by positivity)

private theorem tendsto_mul_log_inv (hg : 0 < gstar) :
    Tendsto (fun ℓ : ℝ => gstar * Real.log (1 / ℓ)) (𝓝[>] 0) atTop := by
  refine Tendsto.const_mul_atTop hg ?_
  refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr fun ℓ => ?_
  simp [Real.log_inv]

/-- The rescaled integral over `B_1 × B_1` converges to a positive limit. -/
private theorem exists_tendsto_scaled_integral (hd : 2 ≤ d) (h : IsCRVData θ gstar L K Keps)
    (hg : gstar < d) : ∃ C : ℝ, 0 < C ∧ Tendsto (fun ℓ : ℝ =>
      ∫ p in ball (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        crvPsi d θ (K (ℓ • (p.1 - p.2))) * Real.exp (-(gstar * Real.log (1 / ℓ))) *
          (gstar * Real.log (1 / ℓ)) ^ (((d : ℝ) - 1) / 2)) (𝓝[>] 0) (𝓝 C) := by
  have hKm := measurable_crvK h
  obtain ⟨g, hgc, ⟨B, hB⟩, hK⟩ := h.exists_g
  have hg0 := h.gstar_pos
  have hL := h.L_pos
  obtain ⟨C₀, hC₀, hψ⟩ := exists_tendsto_crvPsi (by omega : 0 < d) h.theta_mem.1
  have hρ : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (2 : ℝ) ≤ d := mod_cast hd
    linarith
  obtain ⟨T₀, hT₀, hbd⟩ := exists_scaled_le hρ hψ (B - gstar * Real.log (L / 2))
  have hT := tendsto_mul_log_inv hg0
  have hgm := hgc.measurable
  have hΨm := (continuous_crvPsi (by omega : 0 < d) θ).measurable
  set S := ball (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ ball (0 : EuclideanSpace ℝ (Fin d)) 1 with hS
  have hSm : MeasurableSet S := measurableSet_ball.prod measurableSet_ball
  -- the pairs to consider: off the diagonal and at distance less than `2`
  have hae : ∀ᵐ p ∂(volume : Measure (EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))).restrict S, p.1 - p.2 ≠ 0 ∧ ‖p.1 - p.2‖ < 2 := by
    filter_upwards [ae_sub_ne_zero (by omega) _, ae_restrict_mem hSm] with p hp hpS
    have h1 := mem_ball_zero_iff.1 hpS.1
    have h2 := mem_ball_zero_iff.1 hpS.2
    exact ⟨hp, (norm_sub_le _ _).trans_lt (by linarith)⟩
  have hexp {r b : ℝ} (hr : 0 < r) (hb : b ≤ B) : Real.exp (gstar * Real.log (L / r) + b) ≤
      Real.exp B * L ^ gstar * (min r 1) ^ (-gstar) := by
    rw [add_comm, Real.exp_add, mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.2 hb) (exp_mul_log_le hg0 hL hr) (Real.exp_pos _).le
      (Real.exp_pos _).le
  have hint : IntegrableOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      C₀ * Real.exp (gstar * Real.log (L / ‖p.1 - p.2‖) + g 0)) S := by
    refine Integrable.const_mul ((integrableOn_crvBound hd hg isBounded_ball
      (Real.exp B * L ^ gstar)).mono'
        (by fun_prop : Measurable _).aestronglyMeasurable ?_) C₀
    filter_upwards [hae] with p hp
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hexp (norm_pos_iff.2 hp.1) ((le_abs_self _).trans (hB 0))
  refine ⟨_, ?_, tendsto_integral_filter_of_dominated_convergence
    (fun p => (|C₀| + 1) * 2 ^ (((d : ℝ) - 1) / 2) *
      (Real.exp B * L ^ gstar * (min ‖p.1 - p.2‖ 1) ^ (-gstar)))
    (f := fun p => C₀ * Real.exp (gstar * Real.log (L / ‖p.1 - p.2‖) + g 0)) ?_ ?_
    ((integrableOn_crvBound hd hg isBounded_ball _).const_mul _) ?_⟩
  · rw [integral_pos_iff_support_of_nonneg (fun p => by positivity) hint]
    have hsupp : Function.support (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        C₀ * Real.exp (gstar * Real.log (L / ‖p.1 - p.2‖) + g 0)) = univ :=
      eq_univ_of_forall fun p => (by positivity :
        C₀ * Real.exp (gstar * Real.log (L / ‖p.1 - p.2‖) + g 0) ≠ 0)
    rw [hsupp, Measure.restrict_apply_univ, hS, Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos (measure_ball_pos _ _ one_pos).ne' (measure_ball_pos _ _ one_pos).ne'
  · refine Eventually.of_forall fun ℓ => Measurable.aestronglyMeasurable ?_
    exact ((hΨm.comp (hKm.comp (by fun_prop))).mul_const _).mul_const _
  · filter_upwards [Ioo_mem_nhdsGT (half_pos hL), hT.eventually_ge_atTop T₀] with ℓ hℓ hTℓ
    filter_upwards [hae] with p hp
    have hr := norm_pos_iff.2 hp.1
    have h1 := crvPsi_pos (by omega : 0 < d) θ (K (ℓ • (p.1 - p.2)))
    have h2 : 0 ≤ (gstar * Real.log (1 / ℓ)) ^ (((d : ℝ) - 1) / 2) :=
      Real.rpow_nonneg (hT₀.le.trans hTℓ) _
    rw [Real.norm_of_nonneg (by positivity), crvK_smul hL hK hℓ.1 hℓ.2 hp.1 hp.2]
    refine (hbd _ _ hTℓ ?_).trans (mul_le_mul_of_nonneg_left
      (hexp hr ((le_abs_self _).trans (hB _))) (by positivity))
    have h3 := mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left hL.le hr hp.2.le)) hg0.le
    linarith [neg_abs_le (g (ℓ • (p.1 - p.2))), hB (ℓ • (p.1 - p.2))]
  · filter_upwards [hae] with p hp
    have hw : Tendsto (fun ℓ : ℝ => gstar * Real.log (L / ‖p.1 - p.2‖) + g (ℓ • (p.1 - p.2)))
        (𝓝[>] 0) (𝓝 (gstar * Real.log (L / ‖p.1 - p.2‖) + g 0)) := by
      have h1 : Continuous fun ℓ : ℝ => g (ℓ • (p.1 - p.2)) := by fun_prop
      have h2 := h1.tendsto 0
      rw [zero_smul] at h2
      exact tendsto_const_nhds.add (h2.mono_left nhdsWithin_le_nhds)
    refine (tendsto_scaled hψ hT hw).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with ℓ hℓ
    rw [crvK_smul hL hK hℓ.1 hℓ.2 hp.1 hp.2]

/-- **Small balls**: `∬_{B_ℓ × B_ℓ} Ψ(K(x - y)) ~ C ℓ^{2d - g_*} (g_* log(1/ℓ))^{-(d-1)/2}`. -/
theorem crvLimitMoment_ball_isEquivalent (hd : 2 ≤ d) (h : IsCRVData θ gstar L K Keps)
    (hg : gstar < d) : ∃ C : ℝ, 0 < C ∧
      (fun ℓ : ℝ => crvLimitMoment θ K (ball 0 ℓ)) ~[𝓝[>] 0]
        fun ℓ => C * ℓ ^ (2 * (d : ℝ) - gstar) *
          (gstar * Real.log (1 / ℓ)) ^ (-((d : ℝ) - 1) / 2) := by
  obtain ⟨C, hC, hlim⟩ := exists_tendsto_scaled_integral hd h hg
  refine ⟨C, hC, isEquivalent_of_tendsto_one ?_⟩
  have h1 := hlim.div_const C
  rw [div_self hC.ne'] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_mul_log_inv h.gstar_pos).eventually_gt_atTop 0] with ℓ hℓ hT
  have hℓ0 : 0 < ℓ := hℓ
  have h2 := Real.rpow_pos_of_pos hT (((d : ℝ) - 1) / 2)
  have h3 : Real.exp (-(gstar * Real.log (1 / ℓ))) = ℓ ^ gstar := by
    rw [Real.rpow_def_of_pos hℓ0, one_div, Real.log_inv]
    congr 1
    ring
  have h4 := Real.rpow_pos_of_pos hℓ0 gstar
  have h5 := Real.rpow_pos_of_pos hℓ0 (2 * (d : ℝ))
  rw [Pi.div_apply, crvLimitMoment_ball θ K hℓ0, integral_mul_const, integral_mul_const, h3,
    neg_div, Real.rpow_neg hT.le, Real.rpow_sub hℓ0]
  field_simp

end MatrixChaos.Comparisons
