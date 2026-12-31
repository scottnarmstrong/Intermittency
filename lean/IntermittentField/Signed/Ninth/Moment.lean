module

public import IntermittentField.Signed.Ninth.PathEnn
import IntermittentField.Inviscid.Balance.LpLim.Moment
import IntermittentField.Inviscid.Balance.Event.Prob
import IntermittentField.Inviscid.PreA.EnergyMoments
import IntermittentField.Inviscid.Coarse.Moments
import IntermittentField.Inviscid.Limit.Solution
import IntermittentField.Inviscid.Limit.Sup
import IntermittentField.Inviscid.Negative.Path.Finite

/-!
# The `L^p` moment of the pathwise Cauchy bound

`sections/07-inviscid.tex:291-296`. The factors `r_ν = K_{a,ν}^{1/2} R_ν` have moments of every order bounded
uniformly in `ν` (`ivcoarse_moments`, `ivpre_R_moments`, with `r ≤ K + R²`), and the oscillation is
measurable; the `p`-th moment of `‖𝟙_{A_*}(F^ν - F^μ)‖_{H^{-s}}` is bounded by
`C (3^{(s-a/2)n})^p + C (3^{-n})^p E[(∑_k osc_{ν₀}(e_k))^p]` for `ν, μ ≤ ν₀`, `n ≤ -2`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Matrix Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

theorem cnlim_measurable_r [NeZero d] (M : ABKModel d) (a : ℝ) (ν : {v : ℝ // 0 < v}) :
    Measurable (cnlim_r M a ν) :=
  ENNReal.measurable_ofReal.comp ((Real.continuous_sqrt.measurable.comp
    (ivneg_measurable_K M a ν).ennreal_toReal).mul (ivpre_measurable_R M ν))


/-- Uniform moments of `r_ν`. -/
theorem cnlim_r_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ a : ℝ, γ < a → ∀ p : ℝ, 1 ≤ p →
      ∃ Cr : ℝ≥0∞, Cr ≠ ⊤ ∧ ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ ν : {v : ℝ // 0 < v}, ∫⁻ ω, cnlim_r M a ν ω ^ p ∂M.P.toMeasure ≤ Cr := by
  obtain ⟨γ₁, h₁, hK⟩ := ivcoarse_moments d hd cstar hc
  obtain ⟨γ₂, h₂, hR⟩ := ivpre_R_moments d cstar hc
  refine ⟨min γ₁ γ₂, lt_min h₁ h₂, fun γ hγ hle a hγa p hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  obtain ⟨CK, hCK⟩ := hK γ hγ (hle.trans (min_le_left _ _)) a hγa p hp
  obtain ⟨B, hBt, hB⟩ := hR γ hγ (hle.trans (min_le_right _ _)) (2 * p)
  refine ⟨2 ^ p * (ENNReal.ofReal CK + B), ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le
    (by norm_num)) (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hBt.ne⟩), fun M hM hrot ν ↦ ?_⟩
  have hpt : ∀ ω, cnlim_r M a ν ω ^ p ≤ 2 ^ p * (ivcoarse_K M a ν ω ^ p +
      ENNReal.ofReal (ivpre_R M ν ω) ^ (2 * p)) := fun ω ↦ by
    refine (ENNReal.rpow_le_rpow (ivbal_sqrt_mul_le _ (ivpre_one_le_R M ν ω)) hp0.le).trans ?_
    refine (ivbal_rpow_add_le _ _ hp0).trans ?_
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    simp
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)),
    lintegral_add_left ((ivneg_measurable_K M a ν).pow_const p)]
  exact mul_le_mul' le_rfl (add_le_add (hCK M hM hrot ν) (hB M hM hrot ν))

/-- **The moment bound** (07:291-296): for `ν, μ ≤ ν₀` and `n ≤ -2`,
`E‖𝟙_{A_*}(F^ν - F^μ)‖^p_{H^{-s}} ≤ C X_n^p + C Y_n^p E[(∑_k osc_{ν₀}(e_k))^p]`. -/
theorem cnlim_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s a : ℝ, 0 < s → s < 1 → γ < a → a < 2 * s → ∀ e : Vec d, vecDot e e = 1 → ∀ p : ℝ, 1 ≤ p →
      ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ n : ℤ, n ≤ -2 → ∀ (ν₀ : ℝ) (ν μ : {v : ℝ // 0 < v}), ν.1 ≤ ν₀ → μ.1 ≤ ν₀ →
        ∫⁻ ω, MatrixChaos.sobolevNegNorm s (fun Φ ↦ cnlim_L e ν ω Φ - cnlim_L e μ ω Φ) ^ p ∂M.P.toMeasure ≤
          C * ENNReal.ofReal (((3 : ℝ) ^ n) ^ (s - a / 2)) ^ p +
            C * ENNReal.ofReal ((3 : ℝ) ^ n)⁻¹ ^ p * ∫⁻ ω, cnlim_osc ν₀ ω ^ p ∂M.P.toMeasure := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hr⟩ := cnlim_r_moment d hd cstar hcstar.1
  obtain ⟨γ₂, h₂, hKae⟩ := ivneg_K_ae_ne_top d hd cstar hcstar.1
  obtain ⟨γ₃, h₃, hinvs⟩ := ivlim_ae_inviscidSolution d hd cstar hcstar.1
  refine ⟨min (min γ₁ γ₂) (min γ₃ (1 / 32)), lt_min (lt_min h₁ h₂) (lt_min h₃ (by norm_num)),
    fun γ hγ hle M hM hrot s a hs hs1 hγa ha e he p hp ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨l1, l2⟩, l3, l4⟩ := hle
  have hp0 : 0 < p := by linarith
  obtain ⟨K, hK, hpath⟩ := cnlim_path_enn hd hs hs1 ha
  obtain ⟨Cr, hCrt, hCr⟩ := hr γ hγ l1 a hγa p hp
  obtain ⟨α, -, hα⟩ := hinvs γ hγ l3
  have hKae' := hKae γ hγ l2 a hγa M hM hrot
  have hinv := (hα M hM hrot).1
  have hM' := hM
  obtain ⟨rfl, -, -⟩ := hM'
  have hprop := ivbridge_regEvent_properties M hM hcstar.1
  have hreg : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M := by
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hprop.1).2 hprop.2.1
  have hT : ∀ ω ∈ ivbridge_regEvent M, ∀ k : ℤ, Shell.dilate M.gamma k ω ∈ ivbridge_regEvent M :=
    fun ω hω k ↦ (hprop.2.2 k ω).2 hω
  set Kp : ℝ≥0∞ := 2 ^ p * (ENNReal.ofReal K ^ p * (2 ^ p * (Cr + Cr))) with hKp
  set Kq : ℝ≥0∞ := 2 ^ p * (ENNReal.ofReal K * 2) ^ p with hKq
  have h2p : (2 : ℝ≥0∞) ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)
  refine ⟨Kp + Kq, ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top h2p (ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top) (ENNReal.mul_ne_top h2p
      (ENNReal.add_ne_top.2 ⟨hCrt, hCrt⟩))), ENNReal.mul_ne_top h2p (ENNReal.rpow_ne_top_of_nonneg hp0.le
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num)))⟩, fun n hn ν₀ ν μ hν hμ ↦ ?_⟩
  set X : ℝ≥0∞ := ENNReal.ofReal (((3 : ℝ) ^ n) ^ (s - a / 2)) with hX
  set Y : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ n)⁻¹ with hY
  have hae : ∀ᵐ ω ∂M.P.toMeasure, MatrixChaos.sobolevNegNorm s (fun Φ ↦ cnlim_L e ν ω Φ - cnlim_L e μ ω Φ) ^ p ≤
      (ENNReal.ofReal K * X * (cnlim_r M a ν ω + cnlim_r M a μ ω) +
        ENNReal.ofReal K * Y * 2 * cnlim_osc ν₀ ω) ^ p := by
    filter_upwards [hreg, hinv, hKae' ν, hKae' μ] with ω h1 h2 h3 h4
    refine ENNReal.rpow_le_rpow ((hpath M ⟨hγ, l4⟩ h1 (hT ω h1) (fun m ξ ↦ (h2 m ξ).1) e he ν μ ν₀ hν hμ h3 h4
      hn).trans (le_of_eq ?_)) hp0.le
    simp only [hX, hY]
    ring
  refine (lintegral_mono_ae hae).trans ?_
  set A : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
    ENNReal.ofReal K * X * (cnlim_r M a ν ω + cnlim_r M a μ ω) with hA
  set B : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal K * Y * 2 * cnlim_osc ν₀ ω with hB
  have hmA : Measurable fun ω ↦ A ω ^ p :=
    (measurable_const.mul ((cnlim_measurable_r M a ν).add (cnlim_measurable_r M a μ))).pow_const p
  have hIA : ∫⁻ ω, A ω ^ p ∂M.P.toMeasure ≤ (ENNReal.ofReal K) ^ p * X ^ p * (2 ^ p * (Cr + Cr)) := by
    have h1 : ∀ ω, A ω ^ p ≤ (ENNReal.ofReal K) ^ p * X ^ p * (2 ^ p * (cnlim_r M a ν ω ^ p +
        cnlim_r M a μ ω ^ p)) := fun ω ↦ by
      simp only [hA]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
      exact mul_le_mul' le_rfl (ivbal_rpow_add_le _ _ hp0)
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le
      ENNReal.ofReal_ne_top) (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)),
      lintegral_const_mul' _ _ h2p, lintegral_add_left ((cnlim_measurable_r M a ν).pow_const p)]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add (hCr M hM hrot ν) (hCr M hM hrot μ)))
  have hIB : ∫⁻ ω, B ω ^ p ∂M.P.toMeasure = (ENNReal.ofReal K * 2) ^ p * Y ^ p *
      ∫⁻ ω, cnlim_osc ν₀ ω ^ p ∂M.P.toMeasure := by
    have : ∀ ω, B ω ^ p = (ENNReal.ofReal K * 2) ^ p * Y ^ p * cnlim_osc ν₀ ω ^ p := fun ω ↦ by
      simp only [hB]
      rw [show ENNReal.ofReal K * Y * 2 * cnlim_osc ν₀ ω = (ENNReal.ofReal K * 2) * Y * cnlim_osc ν₀ ω by ring,
        ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    simp only [this]
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))) (ENNReal.rpow_ne_top_of_nonneg hp0.le
      ENNReal.ofReal_ne_top))]
  calc ∫⁻ ω, (A ω + B ω) ^ p ∂M.P.toMeasure ≤ ∫⁻ ω, 2 ^ p * (A ω ^ p + B ω ^ p) ∂M.P.toMeasure :=
        lintegral_mono fun ω ↦ ivbal_rpow_add_le _ _ hp0
    _ = 2 ^ p * (∫⁻ ω, A ω ^ p ∂M.P.toMeasure + ∫⁻ ω, B ω ^ p ∂M.P.toMeasure) := by
        rw [lintegral_const_mul' _ _ h2p, lintegral_add_left hmA]
    _ ≤ 2 ^ p * ((ENNReal.ofReal K) ^ p * X ^ p * (2 ^ p * (Cr + Cr)) +
          (ENNReal.ofReal K * 2) ^ p * Y ^ p * ∫⁻ ω, cnlim_osc ν₀ ω ^ p ∂M.P.toMeasure) := by
        rw [hIB]; exact mul_le_mul' le_rfl (add_le_add hIA le_rfl)
    _ = Kp * X ^ p + Kq * Y ^ p * ∫⁻ ω, cnlim_osc ν₀ ω ^ p ∂M.P.toMeasure := by
        simp only [hKp, hKq]; ring
    _ ≤ _ := add_le_add (mul_le_mul' le_self_add le_rfl)
        (mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl)

end IntermittentField
