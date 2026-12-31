module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
import IntermittentField.Propagation.Law.Scales
import QuenchedIntermittency.Ext.UpdB.OrderLowerBlock.SharpAmplitude
import QuenchedIntermittency.Ext.UpdB.OrderTiltEvent.BlockSize

/-! # Elementary thresholds for the errors of a block

Section 11, Step 6f (`12-order.tex:349`): the choice of the truncation radius, of the lengths `L_s`,
`J` and of the parameter `δ` which make the terms of the error `ℛ` of one block small.
-/

public section

open Algsuperdiff.Section3 AnomalousScaling IntermittentField
open QuenchedIntermittency.OrderTiltEvent

namespace QuenchedIntermittency.OrderLowerBlock

/-- `P 3^{-c x}` is small for large `x`. -/
theorem exists_mul_rpow_neg_le (P : ℝ) {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ∃ x₁ : ℕ, ∀ x : ℝ, x₁ ≤ x → P * (3 : ℝ) ^ (-(c * x)) ≤ κ := by
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_ge (|P| / (κ * (c * Real.log 3)))
  refine ⟨n, fun x hx ↦ ?_⟩
  have h1 := (div_le_iff₀ (by positivity)).1 (hn.trans hx)
  have h2 : c * x * Real.log 3 ≤ (3 : ℝ) ^ (c * x) := by
    rw [Real.rpow_def_of_pos three_pos]
    have := Real.add_one_le_exp (Real.log 3 * (c * x))
    linarith only [this]
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (c * x) := Real.rpow_pos_of_pos three_pos _
  rw [Real.rpow_neg three_pos.le, ← div_eq_mul_inv, div_le_iff₀ h3]
  have h4 := mul_le_mul_of_nonneg_left h2 hκ.le
  linarith only [le_abs_self P, h1, h4]

/-- `P (1 + J) 3^{-J}` is small for large `J`. -/
theorem exists_mul_one_add_zpow_le {P κ : ℝ} (hP : 0 ≤ P) (hκ : 0 < κ) :
    ∃ J₁ : ℕ, ∀ J : ℤ, J₁ ≤ J → P * ((1 + (J : ℝ)) * (3 : ℝ) ^ (-J)) ≤ κ := by
  obtain ⟨n, hn⟩ := exists_mul_rpow_neg_le (2 * P) (c := 1 / 2) (by norm_num) hκ
  refine ⟨n, fun J hJ ↦ ?_⟩
  have hJ' : (n : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ0 : (0 : ℝ) ≤ J := (Nat.cast_nonneg n).trans hJ'
  refine le_trans ?_ (hn J hJ')
  have h1 : 1 + (J : ℝ) ≤ 2 * (3 : ℝ) ^ (1 / 2 * (J : ℝ)) := by
    rw [Real.rpow_def_of_pos three_pos]
    have h2 := Real.add_one_le_exp (Real.log 3 * (1 / 2 * (J : ℝ)))
    have h3 : 1 ≤ Real.log 3 := by
      rw [Real.le_log_iff_exp_le three_pos]
      linarith only [Real.exp_one_lt_d9]
    have h4 := mul_le_mul_of_nonneg_right h3 hJ0
    linarith only [h2, h4]
  have e : (3 : ℝ) ^ (-J) = (3 : ℝ) ^ (-(1 / 2 * (J : ℝ))) * (3 : ℝ) ^ (-(1 / 2 * (J : ℝ))) := by
    rw [← Real.rpow_add three_pos, ← Real.rpow_intCast]; congr 1; push_cast; ring
  have h5 : (3 : ℝ) ^ (1 / 2 * (J : ℝ)) * (3 : ℝ) ^ (-(1 / 2 * (J : ℝ))) = 1 := by
    rw [← Real.rpow_add three_pos, add_neg_cancel, Real.rpow_zero]
  have h6 : (0 : ℝ) < (3 : ℝ) ^ (-(1 / 2 * (J : ℝ))) := Real.rpow_pos_of_pos three_pos _
  calc P * ((1 + (J : ℝ)) * (3 : ℝ) ^ (-J))
      ≤ P * (2 * (3 : ℝ) ^ (1 / 2 * (J : ℝ)) * (3 : ℝ) ^ (-J)) := by gcongr
    _ = 2 * P * ((3 : ℝ) ^ (1 / 2 * (J : ℝ)) * (3 : ℝ) ^ (-(1 / 2 * (J : ℝ)))) *
          (3 : ℝ) ^ (-(1 / 2 * (J : ℝ))) := by rw [e]; ring
    _ = _ := by rw [h5, mul_one]

/-- The fluctuation factor of a block of `N` shells, of which `act ≥ (N + a)/2` are active, is at
most `4 √(2δ) act`, if `act ≥ log (D/δ)/(2δ)`. -/
theorem sqrt_blockWeight_le_act {D δ act : ℝ} (hD : 1 ≤ D) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2))
    (N a : ℕ) (hN : 0 < N) (h1 : (N : ℝ) + a ≤ 2 * act) (h2 : act ≤ N)
    (h3 : Real.log (D / δ) / (2 * δ) ≤ act) :
    Real.sqrt (N * Real.log (D / (δ * (1 - δ) ^ (N + a)))) ≤ 4 * Real.sqrt (2 * δ) * act := by
  have hδ0 := hδ.1
  refine (sqrt_mul_log_div_blockWeight_le hD hδ N a hN).trans ?_
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h4 : Real.sqrt (Real.log (D / δ) / (N + a)) ≤ Real.sqrt (2 * δ) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_iff₀ (by positivity)]
    have h5 := (div_le_iff₀ (by positivity : 0 < 2 * δ)).1 (h3.trans (h2.trans
      (le_add_of_nonneg_right ha)))
    linarith only [h5]
  have hs := Real.sqrt_nonneg (2 * δ)
  calc _ ≤ (Real.sqrt (2 * δ) + Real.sqrt (2 * δ)) * (2 * act) := by gcongr
    _ = _ := by ring

/-- The homogenized coefficients of the scales `l` and `l + 2` are comparable, with the factor `2`,
if `γ` and the molecular ratio at the scale `l` are small. -/
theorem exists_sigmaBar_ratio_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ₀ ϱ₀ : ℝ, 0 < γ₀ ∧ 0 < ϱ₀ ∧ ∀ (γ : ℝ) (M : ABKModel d), 0 < γ → γ ≤ γ₀ →
      IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ l : ℤ, molecularRatio M.nu γ cstar l ≤ ϱ₀ →
        (sigmaBar M (l + 2) : ℝ) ≤ 2 * sigmaBar M l := by
  obtain ⟨γ₀, ϱ₀, hγ₀, hϱ₀, h⟩ :=
    exists_shell_amplitude d hd cstar hcstar (κ := 1 / 3) (by norm_num) 2
  refine ⟨γ₀, ϱ₀, hγ₀, hϱ₀, fun γ M hγ hγ' hM hR l hl ↦ ?_⟩
  have h1 := (h γ M hγ hγ' hM hR l hl (l + 2) (by omega) (by push_cast; omega)).2
  have h2 := (h γ M hγ hγ' hM hR (l + 2)
    ((pglaw_molecular_anti M.nu hγ hcstar.1 (by omega)).trans hl) (l + 2) le_rfl
    (by push_cast; omega)).1
  have hσ₁ : (0 : ℝ) < sigmaBar M l := (Annealed.sigmaBar M l).2
  have hσ₂ : (0 : ℝ) < sigmaBar M (l + 2) := (Annealed.sigmaBar M (l + 2)).2
  set A : ℝ := cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ
  have hA : 0 < A := mul_pos (Real.rpow_pos_of_pos hcstar.1 _) (Real.sqrt_pos.2 hγ)
  rw [div_le_iff₀ hσ₁] at h1
  rw [le_div_iff₀ hσ₂] at h2
  have h3 := h2.trans h1
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 / 3 * A)
  linarith only [h3]

end QuenchedIntermittency.OrderLowerBlock
