module

public import IntermittentField.Signed.Ninth.Moment
import IntermittentField.Inviscid.Cells.Lp
import IntermittentField.Inviscid.Limit.Sup
import MatrixChaos.Common.Sobolev.Basic.Dual

/-!
# `L^p`-Cauchy property of `𝟙_{A_*} J^ν_0 e eᵀ` in `H^{-s}` (07:290-296)

`sections/07-inviscid.tex:290-296`. For `s > γ/2` and `p ≥ 1`, `E‖𝟙_{A_*}(F^ν - F^μ)‖^p_{H^{-s}} → 0` as
`ν, μ ↓ 0`: first `n → -∞` makes `C (3^{(s-a/2)n})^p` small (`s > a/2`), then `ν₀ ↓ 0` makes the oscillation
term small (`ivcells_tendsto_lintegral_osc`). Orders `s ≥ 1/2` follow from `s = 1/2` (`sobolevNegNorm_mono`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Matrix Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `E[(∑_k osc_{ν₀}(e_k))^p] → 0` as `ν₀ ↓ 0`. -/
theorem cnlim_osc_tendsto (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ p : ℝ, 1 ≤ p →
        Tendsto (fun ν₀ : ℝ ↦ ∫⁻ ω, cnlim_osc ν₀ ω ^ p ∂M.P.toMeasure) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨γA, hγA, h⟩ := ivcells_tendsto_lintegral_osc d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot p hp ↦ ?_⟩
  have hp0 : 0 < p := by linarith
  have hlim : Tendsto (fun ν₀ : ℝ ↦ (d : ℝ≥0∞) ^ (p - 1) * ∑ k : Fin d, ∫⁻ ω,
      ivlim_osc 0 (Pi.single k 1 : Vec d) ω ν₀ ^ p ∂M.P.toMeasure) (𝓝[>] 0) (𝓝 0) := by
    have hs := tendsto_finsetSum (Finset.univ : Finset (Fin d)) fun k _ ↦ h γ hγ hle M hM hrot
      (Pi.single k 1 : Vec d) p hp0
    simp only [Finset.sum_const_zero] at hs
    simpa using ENNReal.Tendsto.const_mul hs (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by linarith)
      (ENNReal.natCast_ne_top d)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) (fun ν₀ ↦ ?_)
  calc ∫⁻ ω, cnlim_osc ν₀ ω ^ p ∂M.P.toMeasure ≤ ∫⁻ ω, (d : ℝ≥0∞) ^ (p - 1) * ∑ k : Fin d,
        ivlim_osc 0 (Pi.single k 1 : Vec d) ω ν₀ ^ p ∂M.P.toMeasure := by
        refine lintegral_mono fun ω ↦ ?_
        have := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin d))
          (fun k ↦ ivlim_osc 0 (Pi.single k 1 : Vec d) ω ν₀) hp
        simpa [cnlim_osc] using this
    _ = _ := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (ENNReal.natCast_ne_top d)),
          lintegral_finsetSum _ fun k _ ↦ (ivlim_measurable_osc (Pi.single k 1 : Vec d) ν₀).pow_const p]

/-- **`L^p`-Cauchy** (07:290-296): for `s > γ/2` and `p ≥ 1`, `E‖𝟙_{A_*}(F^ν - F^μ)‖^p_{H^{-s}} → 0` as
`ν, μ ↓ 0`. -/
theorem cnlim_cauchy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e : Vec d, vecDot e e = 1 → ∀ s : ℝ, γ / 2 < s → ∀ p : ℝ, 1 ≤ p → ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ ν₀ : ℝ, 0 < ν₀ ∧ ∀ ν μ : {v : ℝ // 0 < v}, ν.1 ≤ ν₀ → μ.1 ≤ ν₀ →
        ∫⁻ ω, MatrixChaos.sobolevNegNorm s (fun Φ ↦ cnlim_L e ν ω Φ - cnlim_L e μ ω Φ) ^ p
          ∂M.P.toMeasure ≤ ε := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hmom⟩ := cnlim_moment d hd cstar hcstar
  obtain ⟨γ₂, h₂, hosc⟩ := cnlim_osc_tendsto d hd cstar hcstar
  refine ⟨min (min γ₁ γ₂) (1 / 32), lt_min (lt_min h₁ h₂) (by norm_num),
    fun γ hγ hle M hM hrot e he s hs p hp ε hε ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨l1, l2⟩, l3⟩ := hle
  have hp0 : 0 < p := by linarith
  set s' : ℝ := min s (1 / 2) with hs'
  have hs'0 : 0 < s' := lt_min (by linarith) (by norm_num)
  have hs'1 : s' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hγs' : γ / 2 < s' := lt_min hs (by linarith)
  set a : ℝ := (γ + 2 * s') / 2 with ha
  have hγa : γ < a := by rw [ha]; linarith
  have ha2 : a < 2 * s' := by rw [ha]; linarith
  have hκ : 0 < s' - a / 2 := by rw [ha]; linarith
  obtain ⟨C, hCt, hC⟩ := hmom γ hγ l1 M hM hrot s' a hs'0 hs'1 hγa ha2 e he p hp
  -- the first term
  have hu : Tendsto (fun m : ℕ ↦ (3 : ℝ) ^ (-((m : ℤ) + 2))) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
    refine this.congr fun m ↦ ?_
    simp only [Function.comp_apply, one_div, inv_pow]
    rw [_root_.zpow_neg, ← zpow_natCast]
    push_cast
    rfl
  have hv : Tendsto (fun m : ℕ ↦ C * ENNReal.ofReal (((3 : ℝ) ^ (-((m : ℤ) + 2))) ^ (s' - a / 2)) ^ p)
      atTop (𝓝 0) := by
    have h1 := ((Real.continuousAt_rpow_const 0 (s' - a / 2) (Or.inr hκ.le)).tendsto.comp hu)
    rw [Real.zero_rpow hκ.ne'] at h1
    have h1' := ENNReal.tendsto_ofReal h1
    rw [ENNReal.ofReal_zero] at h1'
    have h2 := ((ENNReal.continuous_rpow_const (y := p)).tendsto 0).comp h1'
    rw [ENNReal.zero_rpow_of_pos hp0] at h2
    have := ENNReal.Tendsto.const_mul (a := C) h2 (Or.inr hCt)
    simpa using this
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_nhds_zero.1 hv) (ε / 2) (ENNReal.half_pos hε.ne')).exists
  set n : ℤ := -((m : ℤ) + 2) with hn
  have hn2 : n ≤ -2 := by omega
  -- the second term
  have hY : C * ENNReal.ofReal ((3 : ℝ) ^ n)⁻¹ ^ p ≠ ⊤ :=
    ENNReal.mul_ne_top hCt (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top)
  have hG : Tendsto (fun ν₀ : ℝ ↦ C * ENNReal.ofReal ((3 : ℝ) ^ n)⁻¹ ^ p *
      ∫⁻ ω, cnlim_osc ν₀ ω ^ p ∂M.P.toMeasure) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (hosc γ hγ l2 M hM hrot p hp) (Or.inr hY)
  obtain ⟨ν₀, hν₀, hν₀0⟩ := (((ENNReal.tendsto_nhds_zero.1 hG) (ε / 2) (ENNReal.half_pos hε.ne')).and
    self_mem_nhdsWithin).exists
  refine ⟨ν₀, hν₀0, fun ν μ hν hμ ↦ ?_⟩
  calc ∫⁻ ω, MatrixChaos.sobolevNegNorm s (fun Φ ↦ cnlim_L e ν ω Φ - cnlim_L e μ ω Φ) ^ p ∂M.P.toMeasure
      ≤ ∫⁻ ω, MatrixChaos.sobolevNegNorm s' (fun Φ ↦ cnlim_L e ν ω Φ - cnlim_L e μ ω Φ) ^ p
        ∂M.P.toMeasure := lintegral_mono fun ω ↦
        ENNReal.rpow_le_rpow (MatrixChaos.sobolevNegNorm_mono (min_le_left s (1 / 2)) _) hp0.le
    _ ≤ _ := hC n hn2 ν₀ ν μ hν hμ
    _ ≤ ε / 2 + ε / 2 := add_le_add hm hν₀
    _ = ε := ENNReal.add_halves ε

end IntermittentField
