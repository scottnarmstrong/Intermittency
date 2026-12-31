module

public import SpontaneousStochasticity.Interfaces.Gain
import SpontaneousStochasticity.Gain.ActiveVariance
import SpontaneousStochasticity.Gain.VarianceRatio
import SpontaneousStochasticity.ABKHomogenization.Relative
import Algsuperdiff.Section5.Support.SmallGammaRpow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The uniform active-scale variance estimate -/

public section

namespace SpontaneousStochasticity.Gain

open MeasureTheory Interfaces
open scoped Topology

private theorem comparison_variance_small_threshold {C : ℝ} (hC : 0 < C) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ 1 / 32 ∧ ∀ gamma : ℝ, 0 < gamma → gamma ≤ delta →
      C * Real.sqrt gamma * |Real.log gamma| ≤ 1 / 100 ∧
      (3 : ℝ) ^ (2 * Real.sqrt gamma) ≤ 3 / 2 ∧ Real.sqrt gamma ≤ 1 / 200 := by
  obtain ⟨δ₁, hδ₁, hlog⟩ :=
    Algsuperdiff.Section5.Support.exists_sqrt_mul_abs_log_rpow_le
      (K := C) (q := 1) (eps := 1 / 100) hC.le (by norm_num) (by norm_num)
  have hcont : Continuous fun x : ℝ => (3 : ℝ) ^ (2 * Real.sqrt x) :=
    (Real.continuous_const_rpow (by norm_num : (3 : ℝ) ≠ 0)).comp
      (continuous_const.mul Real.continuous_sqrt)
  obtain ⟨δ₂, hδ₂, hpow⟩ := Metric.continuousAt_iff.mp
    (hcont.continuousAt : ContinuousAt (fun x : ℝ => (3 : ℝ) ^ (2 * Real.sqrt x)) 0)
    (1 / 2) (by norm_num)
  refine ⟨min δ₁ (min (δ₂ / 2) ((1 / 200 : ℝ) ^ 2)), ?_, ?_, ?_⟩
  · exact lt_min hδ₁ (lt_min (by positivity) (by norm_num))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  intro gamma hg hgle
  have hgδ := hgle.trans (min_le_right _ _)
  have he := hlog gamma hg (hgle.trans (min_le_left _ _))
  change C * (Real.sqrt gamma * |Real.log gamma| ^ (1 : ℝ)) ≤ 1 / 100 at he
  rw [Real.rpow_one, ← mul_assoc] at he
  refine ⟨he, ?_, ?_⟩
  · have hx : dist gamma 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hg]
      linarith only [hgδ.trans (min_le_left _ _), hδ₂]
    have hp := hpow hx
    simp only [Real.sqrt_zero, mul_zero, Real.rpow_zero, Real.dist_eq] at hp
    linarith only [(abs_lt.mp hp).2]
  · simpa only [Real.sqrt_sq (by norm_num : 0 ≤ (1 / 200 : ℝ))] using
      Real.sqrt_le_sqrt (hgδ.trans (min_le_right _ _))

/-- The variance statement from sections/04-fixed-cutoff.tex:803 and :829–833. The explicit variance
definition and the ABK relative estimate suffice. -/
theorem comparisonGainActiveVarianceStmt_cond : Interfaces.Gain.comparisonGainActiveVarianceStmt := by
  intro d cstar _hd hcstar
  obtain ⟨δ₁, C, hδ₁, hδ₁le, hC, hrel⟩ :=
    ABKHomogenization.effectiveDiffusivity_relative d cstar hcstar
  obtain ⟨δ₂, hδ₂, _, hsmall⟩ := comparison_variance_small_threshold hC
  refine ⟨C, hC, fun c1 hc1 hc1_le => ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂,
    (min_le_left _ _).trans hδ₁le, ?_⟩⟩
  intro gamma hg hgle P hP ν m h0 hact
  dsimp only
  let h := Blocks.blockWidth c1 gamma
  let σ : ℝ := effectiveDiffusivity P hP m ν
  let μ := Compare.comparisonVariance gamma cstar σ m h h0
  let ε := C * Real.sqrt gamma * |Real.log gamma|
  let W := c1 * Real.log 3 * Real.sqrt gamma
  let Z := cstar * gamma⁻¹ * (3 : ℝ) ^ (2 * gamma * (m : ℝ))
  obtain ⟨⟨hg', hc', hm⟩, _, _, hh, hh0, hcut⟩ := hact
  obtain ⟨hεsmall, hweight, hsqrtsmall⟩ := hsmall gamma hg (hgle.trans (min_le_right _ _))
  change ε ≤ 1 / 100 at hεsmall
  have hε₀ : 0 ≤ ε := by dsimp [ε]; positivity
  have hε : ε < 1 := by linarith only [hεsmall]
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  have hZ : 0 < Z :=
    mul_pos (mul_pos hcstar (inv_pos.mpr hg)) (Real.rpow_pos_of_pos (by norm_num) _)
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hW : 0 < W := mul_pos (mul_pos hc1 hlog) (Real.sqrt_pos.2 hg)
  have hν := comparison_active_viscosity_sq hg' hc' ν m hm
  obtain ⟨hN₁, hN₂⟩ := comparison_upper_block_card_bounds c1 gamma h0 hh hh0 hcut
  obtain ⟨hσ₁, hσ₂⟩ := comparison_diffusivity_square_bounds hσ hZ hε₀ hε hν
    ((hrel gamma hg (hgle.trans (min_le_left _ _)) P hP).2 m ν)
  have horder : h0 ≤ h := by change 4 * h0 ≤ h at hcut; omega
  obtain ⟨hμ₁, hμ₂⟩ := comparison_variance_ratio hg hcstar hc1 hσ hε₀ hε
    (by omega : 0 ≤ h0) horder hN₁ hN₂ hσ₁ hσ₂
  have hγh : gamma * (h : ℝ) ≤ Real.sqrt gamma := by
    have hwidth : (h : ℝ) ≤ c1 * (Real.sqrt gamma)⁻¹ := Int.floor_le _
    have hsqrt := Real.sqrt_pos.2 hg
    calc
      _ ≤ gamma * (c1 * (Real.sqrt gamma)⁻¹) :=
        mul_le_mul_of_nonneg_left hwidth hg.le
      _ = c1 * Real.sqrt gamma := by
        field_simp [hsqrt.ne']
        exact (Real.sq_sqrt hg.le).symm
      _ ≤ _ := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hc1_le hsqrt.le
  have hweight' : (3 : ℝ) ^ (2 * gamma * (h : ℝ)) ≤ 3 / 2 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [hγh] : 2 * gamma * (h : ℝ) ≤ 2 * Real.sqrt gamma)).trans hweight
  have hlow : (1 / 2 : ℝ) ≤ μ / W := by
    refine le_trans ?_ hμ₁
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 99 / 100)
      (show (99 / 100 : ℝ) ≤ 1 - ε by linarith only [hεsmall]) 2
    linarith only [hp]
  have hhigh : μ / W ≤ 2 := by
    refine hμ₂.trans ?_
    have hp := pow_le_pow_left₀ (show 0 ≤ 1 + ε by positivity)
      (show 1 + ε ≤ 101 / 100 by linarith only [hεsmall]) 2
    have hm := mul_le_mul hweight' hp (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    exact hm.trans (by norm_num)
  have hμlow : W / 2 ≤ μ := by
    have hh := (le_div_iff₀ hW).mp hlow
    linarith only [hh]
  have hμhigh := (div_le_iff₀ hW).mp hhigh
  have hlogsmall : Real.log 3 ≤ 2 := by
    have hl := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num)
    linarith only [hl]
  have hwsmall : W ≤ 1 / 100 := by
    have hm := mul_le_mul hc1_le hlogsmall hlog.le (by norm_num : (0 : ℝ) ≤ 1)
    have hw := mul_le_mul hm hsqrtsmall (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 * 2)
    exact hw.trans (by norm_num)
  exact ⟨hν, hN₁, hN₂, hε, hσ₁, hσ₂, hμ₁, hμ₂, hμlow, by linarith only [hμhigh],
    by linarith only [hμhigh, hwsmall]⟩

end SpontaneousStochasticity.Gain
