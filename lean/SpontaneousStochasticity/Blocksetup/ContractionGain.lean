module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The comparison gain at the lower cutoff -/

public section

namespace SpontaneousStochasticity.Blocksetup

open Interfaces Interfaces.Blocksetup

/-- Shrink any positive input threshold to satisfy the section-wide smallness bounds. -/
theorem exists_contractionRegime_threshold {R g : ℝ} (hR : 1 ≤ R) (hg : 0 < g) :
    ∃ t : ℝ, 0 < t ∧ t ≤ g ∧ t ≤ 1 / 32 ∧
      R * Real.sqrt t + t ≤ 1 / 4 ∧ 8 * t ≤ 1 / 128 := by
  let a := (16 * R)⁻¹
  have ha : 0 < a := inv_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans_le hR))
  let t := min g (min (a ^ 2) (1 / 1024))
  have hta : t ≤ a ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have htcap : t ≤ 1 / 1024 := (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt := Real.sqrt_le_sqrt hta
  rw [Real.sqrt_sq ha.le] at hsqrt
  have hmul := mul_le_mul_of_nonneg_left hsqrt (zero_le_one.trans hR)
  have hra : R * a = 1 / 16 := by
    dsimp only [a]
    field_simp [ne_of_gt (zero_lt_one.trans_le hR)]
  rw [hra] at hmul
  exact ⟨t, lt_min hg (lt_min (sq_pos_of_pos ha) (by norm_num)), min_le_left _ _,
    by linarith only [htcap], by linarith only [hmul, htcap], by linarith only [htcap]⟩

private theorem contraction_log_three_bounds : 1 ≤ Real.log 3 ∧ Real.log 3 ≤ 3 / 2 := by
  have hlo : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
  have hhi₂ := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
  have hhi₃ := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num)
  have heq := Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num : (3 / 2 : ℝ) ≠ 0)
  rw [show (2 : ℝ) * (3 / 2) = 3 by norm_num] at heq
  exact ⟨(Real.le_log_iff_exp_le (by norm_num)).2 hlo, by linarith only [hhi₂, hhi₃, heq]⟩

/-- The gain in sections/05-contraction.tex:35–39. Conditional on
`e.comparison.contraction` and `p.comparison.gain` (active variance). -/
theorem contractionGainStmt_cond
    (h_contraction : Gain.comparisonContractionStmt)
    (h_variance : Gain.comparisonGainActiveVarianceStmt) : contractionGainStmt := by
  intro ψ hψ d cstar hd hc
  dsimp only
  intro Creg hregConst K1 cH _henergy c1 hc1 hc1one
  obtain ⟨gA, hgA, _, hA⟩ := h_contraction ψ hψ d hd cstar c1 hc hc1 hc1one
  obtain ⟨_, _, hV⟩ := h_variance d cstar hd hc
  obtain ⟨gV, hgV, _, hV⟩ := hV c1 hc1 hc1one
  obtain ⟨_, _, _, _, _, hR, _⟩ := hregConst
  obtain ⟨t, ht, htg, htcap, htreg, ht8⟩ :=
    exists_contractionRegime_threshold hR (lt_min hgA hgV)
  refine ⟨t, ht, htcap, htreg, ht8, ?_⟩
  intro gamma hgamma hreg P hP ν m h0 hblock
  have hK : 1 ≤ contractionBlockK K1 Creg cH :=
    hR.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hblock' : Energy.IsActiveEnergyBlock gamma cstar ν 1 m c1 h0 := by
    obtain ⟨hm, hc1', hcK, hh, hh0, hhquarter⟩ := hblock
    exact ⟨hm, hc1', hcK.trans (inv_le_one_of_one_le₀ hK), hh, hh0, hhquarter⟩
  have hγA := hgamma.trans (htg.trans (min_le_left _ _))
  have hγV := hgamma.trans (htg.trans (min_le_right _ _))
  obtain ⟨_, _, _, _, _, _, _, _, hμlo, hμhi, hμcap⟩ :=
    hV gamma hreg.1 hγV P hP ν m h0 hblock'
  intro e he F hF
  obtain ⟨hS, hder⟩ := hA gamma hreg.1 hγA P hP ν m h0 hblock' e he F hF
  obtain ⟨hSlo, _⟩ := hS
  obtain ⟨hdlo, hdhi⟩ := hder
  let σ : ℝ := effectiveDiffusivity P hP m ν
  let μ := Compare.comparisonVariance gamma cstar σ m (Blocks.blockWidth c1 gamma) h0
  have hσ : 0 < σ := (effectiveDiffusivity P hP m ν).2
  obtain ⟨hloglo, hloghi⟩ := contraction_log_three_bounds
  have hscale : 0 ≤ c1 * Real.sqrt gamma := mul_nonneg hc1.le (Real.sqrt_nonneg _)
  have hlow := mul_le_mul_of_nonneg_left hloglo hscale
  have hhigh := mul_le_mul_of_nonneg_left hloghi hscale
  have hμ₁ : c1 * Real.sqrt gamma / 2 ≤ μ := by
    change c1 * Real.log 3 * Real.sqrt gamma / 2 ≤ μ at hμlo
    rw [mul_right_comm] at hμlo
    linarith only [hlow, hμlo]
  have hμ₂ : μ ≤ 3 * c1 * Real.sqrt gamma := by
    change μ ≤ 2 * (c1 * Real.log 3 * Real.sqrt gamma) at hμhi
    rw [mul_right_comm c1] at hμhi
    linarith only [hhigh, hμhi]
  have hμ : 0 ≤ μ := (div_nonneg hscale (by norm_num)).trans hμ₁
  have hSdom := (le_div_iff₀ hσ).mp hSlo
  have hσS : σ ≤ _ := (le_mul_of_one_le_left hσ.le
    (show 1 ≤ 1 + (47 / 50) * μ by
      linarith only [hμ])).trans hSdom
  have hSpos := hσ.trans_le hσS
  have hder_pos := (show 0 < 1 - (21 / 10) * μ by
    change μ ≤ 1 / 50 at hμcap
    linarith only [hμcap]).trans_le hdlo
  exact ⟨hσS, by simpa only [zero_mul] using (lt_div_iff₀ hSpos).mp hder_pos,
    ((div_le_iff₀ hSpos).mp hdhi).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hμ]) hSpos.le), hμ₁, hμ₂⟩

end SpontaneousStochasticity.Blocksetup
