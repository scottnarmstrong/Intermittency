module

public import SpontaneousStochasticity.Interfaces.Omit
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-! # The common width and weight for the coupled estimate

This file proves the parameter and coefficient inequalities in
sections/05-contraction.tex:566–578. All row estimates can use the
same disorder threshold and the same integer block width.
-/

public section

namespace SpontaneousStochasticity.Contract

open Interfaces.Omit
open scoped ENNReal

/-- The choices in sections/05-contraction.tex:568,573,578, with a threshold
below any common threshold for the two rows.

Hypothesis: the statement `e.block.widths` (admissible). -/
theorem contractionWeights_cond
    (h_widths : blockWidthsAdmissibleStmt)
    (d : ℕ) (Chom Kinv cbar c2 C1 C2 limit : ℝ)
    (hChom : isOmissionHomogenizationConstant d Chom)
    (hK : 0 < Kinv) (hcbar : 0 < cbar) (hcbar' : cbar ≤ 1)
    (hc2 : 0 < c2) (hc2' : c2 ≤ 1 / 2)
    (hC1 : 1 ≤ C1) (hC2 : 1 ≤ C2) (hlimit : 0 < limit) :
    let c1 := min Kinv cbar
    let eps := c2 * c1 / (16 * C1 * C2)
    let cb := min (c1 / 2) (c2 * c1 / (4 * C2))
    0 < c1 ∧ c1 ≤ min cbar Kinv ∧ 0 < eps ∧ eps ≤ c2 * c1 ∧
    0 < cb ∧ cb ≤ 1 ∧
    ∃ gamma0 : ℝ, 0 < gamma0 ∧ gamma0 ≤ limit ∧ gamma0 ≤ 1 / 32 ∧
      ∀ gamma : ℝ, 0 < gamma → gamma ≤ gamma0 →
        let h := Blocks.blockWidth c1 gamma
        let h0 := omissionLowerWidth d Chom eps gamma
        let w := c2 * c1 * Real.sqrt gamma / (4 * C2)
        Real.sqrt gamma * (h0 : ℝ) ≤ eps ∧ c2 * c1 * Real.sqrt gamma ≤ 1 / 3 ∧
        4 ≤ c1 * (Real.sqrt gamma)⁻¹ ∧
        cb * (Real.sqrt gamma)⁻¹ ≤ (h : ℝ) ∧ (h : ℝ) ≤ (Real.sqrt gamma)⁻¹ ∧
        cb * Real.sqrt gamma ≤ w ∧ w ≤ Real.sqrt gamma := by
  dsimp only
  let c1 := min Kinv cbar
  let eps := c2 * c1 / (16 * C1 * C2)
  let cb := min (c1 / 2) (c2 * c1 / (4 * C2))
  change 0 < c1 ∧ c1 ≤ min cbar Kinv ∧ 0 < eps ∧ eps ≤ c2 * c1 ∧
    0 < cb ∧ cb ≤ 1 ∧ _
  have hc1 : 0 < c1 := lt_min hK hcbar
  have hc1' : c1 ≤ 1 := (min_le_right _ _).trans hcbar'
  have ha : 0 < c2 * c1 := mul_pos hc2 hc1
  have ha' : c2 * c1 ≤ 1 / 2 :=
    (mul_le_of_le_one_right hc2.le hc1').trans hc2'
  have hDen : 1 ≤ 16 * C1 * C2 := by
    calc
      1 ≤ 16 * 1 * 1 := by norm_num
      _ ≤ 16 * C1 * C2 := by gcongr
  have heps : 0 < eps := div_pos ha (by linarith only [hDen])
  have heps' : eps ≤ c2 * c1 := by
    dsimp only [eps]
    exact div_le_self ha.le hDen
  have hcb : 0 < cb := lt_min (by positivity) (div_pos ha (by positivity))
  obtain ⟨_, gw, hgw, _, hWidth⟩ :=
    h_widths d Chom c1 eps hChom hc1 heps (heps'.trans ha')
  let gamma0 := min limit (min gw (1 / 32))
  have hgBound : gamma0 ≤ 1 / 32 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨hc1, (min_comm Kinv cbar).le, heps, heps', hcb,
    (min_le_left _ _).trans (show c1 / 2 ≤ 1 by linarith only [hc1']),
    gamma0, lt_min hlimit (lt_min hgw (by norm_num)), min_le_left _ _, hgBound, ?_⟩
  intro gamma hg hgle
  have hs : 0 < Real.sqrt gamma := Real.sqrt_pos.2 hg
  have hs' : Real.sqrt gamma ≤ 1 / 2 := by
    have hg' : gamma ≤ (1 / 2 : ℝ) ^ 2 := (hgle.trans hgBound).trans (by norm_num)
    simpa only [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using Real.sqrt_le_sqrt hg'
  obtain ⟨hh, _, hErr⟩ := hWidth gamma hg
    (hgle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hErr' : Real.sqrt gamma * (omissionLowerWidth d Chom eps gamma : ℝ) ≤ eps := by
    apply le_of_mul_le_mul_left _ hs
    calc
      _ = gamma * (omissionLowerWidth d Chom eps gamma : ℝ) := by
        rw [← mul_assoc, ← pow_two, Real.sq_sqrt hg.le]
      _ ≤ eps * Real.sqrt gamma := hErr
      _ = _ := mul_comm _ _
  have hFloor : 4 ≤ c1 * (Real.sqrt gamma)⁻¹ := Int.le_floor.mp hh
  have hHalfFloor : c1 / 2 * (Real.sqrt gamma)⁻¹ ≤ (Blocks.blockWidth c1 gamma : ℝ) := by
    have hh' := Int.lt_floor_add_one (c1 * (Real.sqrt gamma)⁻¹)
    unfold Blocks.blockWidth
    linarith only [hFloor, hh']
  refine ⟨hErr', ?_, hFloor, ?_, ?_, ?_, ?_⟩
  · have hb := mul_le_mul ha' hs' hs.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith only [hb]
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.mpr hs.le)).trans
      hHalfFloor
  · exact (Int.floor_le _).trans (mul_le_of_le_one_left (inv_nonneg.mpr hs.le) hc1')
  · calc
      _ ≤ (c2 * c1 / (4 * C2)) * Real.sqrt gamma :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le
      _ = _ := by ring
  · apply (div_le_iff₀ (show 0 < 4 * C2 by positivity)).mpr
    rw [mul_comm (Real.sqrt gamma)]
    exact mul_le_mul_of_nonneg_right (by linarith only [ha', hC2]) hs.le

/-- The coefficients in the weighted sum of the two rows, as in
sections/05-contraction.tex:574–578. This remains valid for extended
nonnegative pairing moments. -/
theorem contraction_weightedCoefficients
    {a b C2 : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1 / 3)
    (hC2 : 1 ≤ C2) (theta rho : ENNReal) :
    let w := a / (4 * C2)
    ENNReal.ofReal b ≤ ENNReal.ofReal (w / 2) →
    ENNReal.ofReal (1 - a) * theta + ENNReal.ofReal b * rho +
        ENNReal.ofReal w * (ENNReal.ofReal C2 * theta + (1 / 4 : ENNReal) * rho) ≤
      ENNReal.ofReal (1 - (3 / 4) * a) * (theta + ENNReal.ofReal w * rho) := by
  intro w hErr
  have hw : 0 ≤ w := div_nonneg ha (by positivity)
  have hC2p : 0 < C2 := by positivity
  have hCost : w * C2 = a / 4 := by
    dsimp only [w]
    field_simp
  have hTheta : ENNReal.ofReal (1 - a) + ENNReal.ofReal w * ENNReal.ofReal C2 =
      ENNReal.ofReal (1 - (3 / 4) * a) := by
    rw [← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_add (by linarith only [ha'])
      (mul_nonneg hw (by positivity)), hCost]
    congr 1
    ring
  have hQuarter : (1 / 4 : ENNReal) = ENNReal.ofReal ((1 / 4 : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have hRho : ENNReal.ofReal b + ENNReal.ofReal w * (1 / 4 : ENNReal) ≤
      ENNReal.ofReal (1 - (3 / 4) * a) * ENNReal.ofReal w := by
    calc
      _ ≤ ENNReal.ofReal (w / 2) + ENNReal.ofReal w * (1 / 4 : ENNReal) :=
        add_le_add hErr le_rfl
      _ = ENNReal.ofReal ((3 / 4) * w) := by
        rw [hQuarter, ← ENNReal.ofReal_mul hw,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ ≤ ENNReal.ofReal ((1 - (3 / 4) * a) * w) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith only [ha']) hw)
      _ = _ := ENNReal.ofReal_mul (by linarith only [ha'])
  calc
    _ = (ENNReal.ofReal (1 - a) + ENNReal.ofReal w * ENNReal.ofReal C2) * theta +
          (ENNReal.ofReal b + ENNReal.ofReal w * (1 / 4 : ENNReal)) * rho := by
      simp only [add_mul, mul_add, mul_assoc]
      rw [add_add_add_comm]
    _ ≤ _ := by
      rw [hTheta, mul_add, ← mul_assoc]
      exact add_le_add le_rfl (mul_le_mul' hRho le_rfl)

end SpontaneousStochasticity.Contract
