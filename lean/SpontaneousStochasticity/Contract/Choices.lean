module

public import SpontaneousStochasticity.Interfaces.Omit
import Algsuperdiff.Frozen.Section3.HomogenizationStep
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith

/-! # Small-disorder choices for the sensitivity estimate

The analytic block estimates use the same integer omission width. The
threshold below makes the three errors in sections/05-contraction.tex:370
small relative to the lower bound on the comparison gain.
-/

public section

namespace SpontaneousStochasticity.Contract

open Filter Interfaces.Omit
open scoped Topology

/-- The homogenization constant for the omission width is the constant of
ABK Proposition 3.23. -/
theorem exists_omissionHomogenizationConstant (d : ℕ) :
    ∃ Chom : ℝ, isOmissionHomogenizationConstant d Chom :=
  Algsuperdiff.Frozen.Section3.homogenization_step d

private theorem omissionLowerWidth_one_le {d : ℕ} {Chom eps gamma : ℝ}
    (hChom : 1 ≤ Chom) (hgamma : 0 < gamma) (hgamma' : gamma ≤ 1) :
    1 ≤ omissionLowerWidth d Chom eps gamma := by
  have hFirst : 0 ≤ omissionFirstWidth Chom eps := by
    unfold omissionFirstWidth
    have hc : (0 : ℤ) ≤ ⌈2 * Chom * |Real.log (eps ^ 2)|⌉ := by positivity
    exact add_nonneg (hc.trans (le_max_left _ _)) (by norm_num)
  have hLog : (0 : ℤ) ≤ ⌈Real.log gamma⁻¹ / Real.log 3⌉ := by
    apply Int.ceil_nonneg
    exact div_nonneg (Real.log_nonneg ((one_le_inv₀ hgamma).2 hgamma'))
      (Real.log_nonneg (by norm_num))
  unfold omissionLowerWidth
  have hProduct := mul_nonneg (show (0 : ℤ) ≤ (d : ℤ) + 2 by positivity)
    (add_nonneg hFirst hLog)
  omega

/-- The width and scalar error bounds from sections/05-contraction.tex:370,
uniform for gains at least (c_1sqrt{gamma}/2). The threshold can be
decreased below any previously chosen positive threshold.

Hypothesis: the statement `e.block.widths` (admissible). -/
theorem sensitivityBlockChoices_cond
    (h_widths : blockWidthsAdmissibleStmt)
    (d : ℕ) (Chom C5 C c1 eps limit : ℝ)
    (hChom : isOmissionHomogenizationConstant d Chom) (hC5 : 1 ≤ C5) (hC : 0 < C)
    (hc1 : 0 < c1) (heps : 0 < eps) (hepsHalf : eps ≤ 1 / 2)
    (hepsSmall : eps ≤ (1 / (32 * C5)) * c1) (hlimit : 0 < limit) :
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ limit ∧ gamma0 ≤ 1 / 32 ∧
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
        let h := Blocks.blockWidth c1 gamma
        let h0 := omissionLowerWidth d Chom eps gamma
        4 ≤ h ∧ 1 ≤ h0 ∧ (h0 : ℝ) ≤ (h : ℝ) / 4 ∧
        gamma * (h0 : ℝ) ≤ eps * Real.sqrt gamma ∧
        ∀ mu : ℝ, c1 * Real.sqrt gamma / 2 ≤ mu →
          C * gamma * (h0 : ℝ) ≤ mu / 16 ∧
          C5 * eps * Real.sqrt gamma ≤ mu / 16 ∧
          (5 / 3) * C5 * eps ^ 2 * gamma ^ 3 ≤ mu / 4 := by
  obtain ⟨hTendsto, gw, hgw, _, hWidth⟩ := h_widths d Chom c1 eps hChom hc1 heps hepsHalf
  have hEventually : ∀ᶠ g : ℝ in 𝓝[>] 0,
      Real.sqrt g * (omissionLowerWidth d Chom eps g : ℝ) < c1 / (32 * C) :=
    hTendsto.eventually (gt_mem_nhds (div_pos hc1 (by positivity)))
  obtain ⟨gs, hgs, hSmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hEventually
  let bound := min (1 / 32 : ℝ) (c1 / (32 * C5))
  let gamma0 := min limit (min gw (min gs bound))
  have hbound : 0 < bound := lt_min (by norm_num) (div_pos hc1 (by positivity))
  have hgamma0 : 0 < gamma0 := lt_min hlimit (lt_min hgw (lt_min hgs hbound))
  have hgb : gamma0 ≤ bound := le_trans (min_le_right _ _)
    (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨gamma0, hgamma0, min_le_left _ _, hgb.trans (min_le_left _ _), ?_⟩
  intro gamma hg hgle
  have hg1 : gamma ≤ 1 :=
    (hgle.trans (hgb.trans (min_le_left _ _))).trans (by norm_num)
  obtain ⟨hh, hh0le, hErr⟩ := hWidth gamma hg
    (hgle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨hh, omissionLowerWidth_one_le hChom.1 hg hg1, hh0le, hErr, ?_⟩
  intro mu hmu
  have hs : 0 ≤ Real.sqrt gamma := Real.sqrt_nonneg _
  have hsSq := Real.sq_sqrt hg.le
  have hClose := hSmall ⟨hg, hgle.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
  change Real.sqrt gamma * (omissionLowerWidth d Chom eps gamma : ℝ) < _ at hClose
  have hClose' := (lt_div_iff₀ (show 0 < 32 * C by positivity)).mp hClose
  have hReinsert := mul_le_mul_of_nonneg_right hClose'.le hs
  rw [show (Real.sqrt gamma * (omissionLowerWidth d Chom eps gamma : ℝ) *
    (32 * C)) * Real.sqrt gamma =
    32 * (C * gamma * (omissionLowerWidth d Chom eps gamma : ℝ)) by
      linear_combination
        (32 * C * (omissionLowerWidth d Chom eps gamma : ℝ)) * hsSq] at hReinsert
  have heps' : eps * (32 * C5) ≤ c1 := by
    apply (le_div_iff₀ (show 0 < 32 * C5 by positivity)).mp
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hepsSmall
  have hOmit := mul_le_mul_of_nonneg_right heps' hs
  have hgSmall : gamma * (32 * C5) ≤ c1 :=
    (le_div_iff₀ (show 0 < 32 * C5 by positivity)).mp
      (hgle.trans (hgb.trans (min_le_right _ _)))
  have hs1 : Real.sqrt gamma ≤ 1 := by simpa using Real.sqrt_le_sqrt hg1
  have hgSqrt : gamma ≤ Real.sqrt gamma := by
    calc
      gamma = Real.sqrt gamma * Real.sqrt gamma := by rw [← pow_two, hsSq]
      _ ≤ Real.sqrt gamma := mul_le_of_le_one_left hs hs1
  have hepsSq : eps ^ 2 ≤ 1 := by
    nlinarith only [heps, hepsHalf]
  have hgSq : gamma ^ 2 ≤ Real.sqrt gamma := by
    rw [pow_two]
    exact (mul_le_of_le_one_left hg.le hg1).trans hgSqrt
  have hProd := mul_le_mul hgSmall (mul_le_mul hepsSq hgSq (sq_nonneg _) zero_le_one)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hc1.le
  have hCube : 32 * (C5 * eps ^ 2 * gamma ^ 3) ≤ c1 * Real.sqrt gamma := by
    calc
      _ = (gamma * (32 * C5)) * (eps ^ 2 * gamma ^ 2) := by ring
      _ ≤ c1 * (1 * Real.sqrt gamma) := hProd
      _ = _ := by rw [one_mul]
  exact ⟨by linarith only [hReinsert, hmu],
    by linarith only [hOmit, hmu],
    by linarith only [hCube, hmu, mul_nonneg hc1.le hs]⟩

end SpontaneousStochasticity.Contract
