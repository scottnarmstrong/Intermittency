module

public import SpontaneousStochasticity.Interfaces.Blocksetup
public import SpontaneousStochasticity.Interfaces.Contract
public import SpontaneousStochasticity.Interfaces.Localblock
public import SpontaneousStochasticity.Interfaces.Reinsert
import SpontaneousStochasticity.Contract.Choices
import SpontaneousStochasticity.Contract.Weights
import SpontaneousStochasticity.Contract.Sensitivity
import Mathlib.Tactic.Linarith

/-! # Coupled contraction at all active scales -/

public section

namespace SpontaneousStochasticity.Contract

open Interfaces.Contract Interfaces.Localblock Interfaces.Omit Interfaces.Reinsert
open Interfaces.Energy Interfaces.Blocksetup
open scoped ENNReal

/-- The two rows with the shared width and weight give Proposition 2.4.
The block-energy constants are chosen once and passed to both rows.

The block estimates with joint conclusions supply the two rows. -/
theorem contractionStmt_cond2
    (h_blockEnergy : blockEnergyStmt)
    (h_widths : blockWidthsAdmissibleStmt)
    (h_omission : omissionStmt) (h_reinsertion : reinsertionStmt)
    (h_gain : contractionGainStmt) (h_local : localBlockStmt) :
    contractionStmt := by
  intro d cstar hcstar hd Creg hReg
  obtain ⟨cH, K1, hEnergy⟩ := h_blockEnergy d cstar hd hcstar
  obtain ⟨Chom, hHom⟩ := exists_omissionHomogenizationConstant d
  let K := contractionBlockK K1 Creg cH
  have hCreg : 1 ≤ Creg := by
    obtain ⟨_, _, _, _, _, hCreg, _⟩ := hReg
    exact hCreg
  have hK : 1 ≤ K := hCreg.trans ((le_max_left _ _).trans (le_max_right _ _))
  have hKinv : 0 < K⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hK)
  obtain ⟨c2, C1, hc2, hc2Half, hC1, hS⟩ :=
    sensitivityBlock_cond h_widths h_omission h_reinsertion h_gain
      d cstar hcstar hd Creg K1 cH Chom hReg hEnergy hHom
  obtain ⟨cbar, C2, hcbar, hcbarOne, hC2, hL⟩ :=
    h_local d cstar hcstar hd Creg K1 cH hReg hEnergy
  let c1 := min K⁻¹ cbar
  let eps := c2 * c1 / (16 * C1 * C2)
  let cb := min (c1 / 2) (c2 * c1 / (4 * C2))
  have hc1 : 0 < c1 := lt_min hKinv hcbar
  have hc1K : c1 ≤ K⁻¹ := min_le_left _ _
  have hc1L : c1 ≤ min cbar K⁻¹ := (min_comm _ _).le
  have hden : 1 ≤ 16 * C1 * C2 := by
    calc
      1 ≤ 16 * 1 * 1 := by norm_num
      _ ≤ 16 * C1 * C2 := by gcongr
  have heps : 0 < eps := div_pos (mul_pos hc2 hc1) (zero_lt_one.trans_le hden)
  have heps' : eps ≤ c2 * c1 := div_le_self (mul_nonneg hc2.le hc1.le) hden
  obtain ⟨gs, hgs, _, hS⟩ := hS c1 eps hc1 hc1K heps heps'
  obtain ⟨gl, hgl, _, _, _, hL⟩ := hL c1 hc1 hc1L
  obtain ⟨_, _, _, _, hcb, hcbOne, gamma0, hg0, hg0lim, hg032, hW⟩ :=
    contractionWeights_cond h_widths d Chom K⁻¹ cbar c2 C1 C2 (min gs gl) hHom
      hKinv hcbar hcbarOne hc2 hc2Half hC1 hC2 (lt_min hgs hgl)
  refine ⟨cb, gamma0, hcb, hcbOne, hg0, hg032, ?_⟩
  intro gamma hg hγ
  let h := Blocks.blockWidth c1 gamma
  let h0 := omissionLowerWidth d Chom eps gamma
  let a := c2 * c1 * Real.sqrt gamma
  let w := a / (4 * C2)
  obtain ⟨h0le, ha, _, hhlo, hhhi, hwlo, hwhi⟩ := hW gamma hg hγ
  refine ⟨h, w, hhlo, hhhi, hwlo, hwhi, ?_⟩
  intro P hP ν m hm
  let θ := ENNReal.ofReal (cutoffSensitivity P hP m ν)
  let ρ := Pairing.localPairingFourthMoment hP Creg m ν
  let b := C1 * (eps * Real.sqrt gamma + gamma * (h0 : ℝ))
  have hγlim := hγ.trans hg0lim
  have hRow₁ := hS gamma hg (hγlim.trans (min_le_left _ _)) P hP ν m hm
  have hRow₂ := hL gamma hg (hγlim.trans (min_le_right _ _)) P hP ν m hm
  rw [ENNReal.ofReal_mul (zero_le_one.trans hC2)] at hRow₂
  have ha0 : 0 ≤ a := by dsimp only [a]; positivity
  have hs : 0 ≤ Real.sqrt gamma := Real.sqrt_nonneg _
  have hErr : gamma * (h0 : ℝ) ≤ eps * Real.sqrt gamma := by
    have H := mul_le_mul_of_nonneg_right h0le hs
    change Real.sqrt gamma * (h0 : ℝ) * Real.sqrt gamma ≤ _ at H
    rwa [mul_right_comm, ← pow_two, Real.sq_sqrt hg.le] at H
  have hErr' : b ≤ w / 2 := by
    calc
      _ ≤ 2 * C1 * eps * Real.sqrt gamma := by
        dsimp only [b]
        linarith only [mul_le_mul_of_nonneg_left hErr (zero_le_one.trans hC1)]
      _ = _ := by
        dsimp only [eps, w, a]
        field_simp [ne_of_gt (zero_lt_one.trans_le hC1), ne_of_gt (zero_lt_one.trans_le hC2)]
        ring
  have hcb' : cb ≤ 3 / 4 * (c2 * c1) := by
    apply (min_le_right _ _).trans
    apply (div_le_iff₀ (show 0 < 4 * C2 by positivity)).2
    have H := mul_le_mul_of_nonneg_left hC2 (show 0 ≤ 3 * (c2 * c1) by positivity)
    linarith only [H, mul_nonneg hc2.le hc1.le]
  calc
    _ ≤ (ENNReal.ofReal (1 - a) * θ + ENNReal.ofReal b * ρ) +
          ENNReal.ofReal w * (ENNReal.ofReal C2 * θ + (1 / 4 : ENNReal) * ρ) :=
      add_le_add hRow₁ (mul_le_mul' le_rfl hRow₂)
    _ ≤ ENNReal.ofReal (1 - (3 / 4) * a) * (θ + ENNReal.ofReal w * ρ) :=
      contraction_weightedCoefficients ha0 ha hC2 θ ρ (ENNReal.ofReal_le_ofReal hErr')
    _ ≤ _ := by
      apply mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have H := mul_le_mul_of_nonneg_right hcb' hs
      dsimp only [a]
      linarith only [H]

end SpontaneousStochasticity.Contract
