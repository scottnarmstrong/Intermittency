module

public import IntermittentField.Inviscid.Derivative.Bound
public import IntermittentField.Inviscid.Derivative.L1Measurable
public import IntermittentField.Inviscid.PreA.MomentsE

/-! # (e.inv.derivative.L2): `‖ t ‖u̇^t‖_{L¹(D)} ‖_{L²(ℙ)} ≤ C` (07:76)

From the pathwise bound `ivderiv_L1_le` and the moments (e.inv.pre.moments) of `R`, `E`:
`R²(1 + E) ≤ R⁴ + 2 + E¹⁶`. -/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

private theorem ivderiv_real_ineq {C₁ R E L : ℝ} (hL : L ≤ C₁ * R * Real.sqrt (1 + E)) (hL0 : 0 ≤ L)
    (hE : 0 ≤ E) : L ^ 2 ≤ C₁ ^ 2 * (R ^ 4 + 2 + E ^ 16) := by
  have h1 : L ^ 2 ≤ (C₁ * R * Real.sqrt (1 + E)) ^ 2 := pow_le_pow_left₀ hL0 hL 2
  rw [mul_pow, Real.sq_sqrt (by linarith)] at h1
  have h2 : E ^ 2 ≤ 1 + E ^ 16 := by
    rcases le_total E 1 with h | h
    · nlinarith [pow_nonneg hE 16]
    · nlinarith [pow_le_pow_right₀ h (show 2 ≤ 16 by norm_num)]
  have h3 : R ^ 2 * (1 + E) ≤ R ^ 4 + 2 + E ^ 16 := by
    nlinarith [sq_nonneg (R ^ 2 - (1 + E)), sq_nonneg (R ^ 2), sq_nonneg (E - 1)]
  calc L ^ 2 ≤ (C₁ * R) ^ 2 * (1 + E) := h1
    _ = C₁ ^ 2 * (R ^ 2 * (1 + E)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

private theorem ivderiv_enn_ineq {C₁ R E L : ℝ} (hL : L ≤ C₁ * R * Real.sqrt (1 + E))
    (hL0 : 0 ≤ L) (hR : 0 ≤ R) (hE : 0 ≤ E) :
    ENNReal.ofReal L ^ 2 ≤ ENNReal.ofReal (C₁ ^ 2) *
      (ENNReal.ofReal R ^ (4 : ℝ) + 2 + ENNReal.ofReal E ^ (16 : ℝ)) := by
  rw [← ENNReal.ofReal_pow hL0, ENNReal.ofReal_rpow_of_nonneg hR (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg hE (by norm_num),
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_add (by positivity)
      (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := ivderiv_real_ineq hL hL0 hE
  simpa [Real.rpow_natCast] using this

/-- (e.inv.derivative.L2): `‖ν ‖u̇^ν‖_{L¹(D)}‖_{L²(ℙ)} ≤ C` for unit `e`, uniformly in the viscosity and
the rotation-invariant shell models (07:76). -/
theorem ivderiv_L1_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∃ C : ℝ, 0 < C ∧ ∀ M : ABKModel d,
      IsShellModel M γ cstar → IsRotationInvariant M → ∀ ν : {v : ℝ // 0 < v}, ∀ e : Vec d,
        vecNormSq e ≤ 1 →
          eLpNorm (fun ω ↦ ν.1 * ivderiv_L1 e ω ν.1) 2 M.P.toMeasure ≤ ENNReal.ofReal C := by
  obtain ⟨γ₁, C₁, hγ₁, hC₁, hL⟩ := ivderiv_L1_le d hd cstar hc
  obtain ⟨Ctail, hCt, hm⟩ := ivpre_moments_E d cstar hc 2 le_rfl 11 le_rfl
  obtain ⟨γ₂, hγ₂, -, -, hm2⟩ := hm Ctail le_rfl
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle ↦ ?_⟩
  obtain ⟨-, hq⟩ := hm2 γ hγ (hle.trans (min_le_right _ _))
  obtain ⟨B, C', hB, hC', hmom⟩ := hq 4
  refine ⟨Real.sqrt (C₁ ^ 2 * (B.toReal + 2)), Real.sqrt_pos.2 (by positivity),
    fun M hM hrot ν e he ↦ ?_⟩
  have hs := (hmom M hM hrot ν).1
  set μ := M.P.toMeasure
  have hsum : (∫⁻ ω, ENNReal.ofReal (ivpre_R M ν ω) ^ (4 : ℝ) ∂μ) +
      (∫⁻ ω, ivpre_E M ν ω ^ (16 : ℝ) ∂μ) ≤ B :=
    le_trans (le_trans (le_self_add) (le_self_add)) hs
  have hmR : Measurable fun ω ↦ ENNReal.ofReal (ivpre_R M ν ω) ^ (4 : ℝ) :=
    (ivpre_measurable_R M ν).ennreal_ofReal.pow_const _
  have hmE : Measurable fun ω ↦ ivpre_E M ν ω ^ (16 : ℝ) :=
    (ivpre_measurable_E M ν).pow_const _
  have key : (∫⁻ ω, ENNReal.ofReal (ν.1 * ivderiv_L1 e ω ν.1) ^ 2 ∂μ) ≤
      ENNReal.ofReal (C₁ ^ 2) * ((∫⁻ ω, ENNReal.ofReal (ivpre_R M ν ω) ^ (4 : ℝ) ∂μ) + 2 +
        ∫⁻ ω, ivpre_E M ν ω ^ (16 : ℝ) ∂μ) := by
    calc _ ≤ ∫⁻ ω, ENNReal.ofReal (C₁ ^ 2) * (ENNReal.ofReal (ivpre_R M ν ω) ^ (4 : ℝ) + 2 +
          ivpre_E M ν ω ^ (16 : ℝ)) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hL γ hγ (hle.trans (min_le_left _ _)) M hM ν] with ω ⟨hE, h⟩
          have := ivderiv_enn_ineq (h e he) (mul_nonneg ν.2.le (ivderiv_L1_nonneg e ω ν.1))
            (zero_le_one.trans (ivpre_one_le_R M ν ω)) ENNReal.toReal_nonneg
          rwa [ENNReal.ofReal_toReal hE.ne] at this
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ hmE, lintegral_add_left hmR, lintegral_const, measure_univ,
            mul_one]
  have hfin : ENNReal.ofReal (C₁ ^ 2) * ((∫⁻ ω, ENNReal.ofReal (ivpre_R M ν ω) ^ (4 : ℝ) ∂μ) + 2 +
        ∫⁻ ω, ivpre_E M ν ω ^ (16 : ℝ) ∂μ) ≤ ENNReal.ofReal (C₁ ^ 2 * (B.toReal + 2)) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_add ENNReal.toReal_nonneg (by norm_num),
      ENNReal.ofReal_toReal hB.ne, ENNReal.ofReal_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    calc _ = ((∫⁻ ω, ENNReal.ofReal (ivpre_R M ν ω) ^ (4 : ℝ) ∂μ) +
          ∫⁻ ω, ivpre_E M ν ω ^ (16 : ℝ) ∂μ) + 2 := by ring
      _ ≤ B + 2 := by gcongr
  have hf : AEStronglyMeasurable (fun ω ↦ ν.1 * ivderiv_L1 e ω ν.1) μ :=
    (measurable_const.mul ((ivderiv_measurable_L1 e).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf,
    show (2 : ℝ≥0∞).toReal = 2 from rfl]
  have h2 : (∫⁻ ω, ‖ν.1 * ivderiv_L1 e ω ν.1‖ₑ ^ (2 : ℝ) ∂μ) ≤
      ENNReal.ofReal (C₁ ^ 2 * (B.toReal + 2)) := by
    refine le_trans (le_of_eq (lintegral_congr fun ω ↦ ?_)) (key.trans hfin)
    rw [Real.enorm_of_nonneg (mul_nonneg ν.2.le (ivderiv_L1_nonneg e ω ν.1)),
      ENNReal.rpow_two]
  calc _ ≤ ENNReal.ofReal (C₁ ^ 2 * (B.toReal + 2)) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow h2 (by norm_num)
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), one_div,
        Real.sqrt_eq_rpow, one_div]

end IntermittentField
