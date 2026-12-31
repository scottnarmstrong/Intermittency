module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.growthExponent
public import LagrangianIntermittency.Frozen.Defs.pecletNumber
public import LagrangianIntermittency.Peclet.Lower.Scales
import IntermittentField.Frozen.abs_sigmaBar_sub_profile_le
import LagrangianIntermittency.Peclet.Lower.Lower
import LagrangianIntermittency.Peclet.Lower.Peclet

/-!
# Arithmetic of the scales and exponents of Theorem 3.13, Steps 1 and 4 (`sections/05:59-67,96-100`)

* `lipeu_exponent_le`: `p A_d(q)/q (1 + 2C_×/h) ≤ A_d(p)(1 + (2 + 4C_×)/h)` for `q = p h/(h-1)`;
* `lipeu_lambda_le`: `h p log 3 ≤ (4 C_reg γ)⁻¹` from `p ≤ c_G (γh)^{-1/2}` and `γh` small;
* `lipeu_scales`: the scale facts of Step 1 for `n_ν` and the cell scale `n`, for `Pe_m ≥ 4`.
-/

public section

open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

theorem lipeu_exponent_le (d : ℕ) {p h Cx : ℝ} (hp : 2 ≤ p) (hh : 2 ≤ h) (hC : 1 ≤ Cx) :
    growthExponent d (p * h / (h - 1)) / (p * h / (h - 1)) * p * (1 + 2 * Cx / h) ≤
      growthExponent d p * (1 + (2 + 4 * Cx) / h) := by
  have hh0 : 0 < h := by linarith
  have hh1 : 0 < h - 1 := by linarith
  set q := p * h / (h - 1) with hq
  have hq0 : 0 < q := by rw [hq]; positivity
  have hqle : q ≤ p * (1 + 2 / h) := by
    rw [hq, div_le_iff₀ hh1]
    have : p * (1 + 2 / h) * (h - 1) = p * (h + 2) * (h - 1) / h := by field_simp
    rw [this, le_div_iff₀ hh0]
    nlinarith
  have hD : (0 : ℝ) < 2 * ((d : ℝ) + 2) := by positivity
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hA : growthExponent d q / q = (q + d) / (2 * ((d : ℝ) + 2)) := by
    unfold growthExponent; field_simp
  rw [hA]
  unfold growthExponent
  have h1 : q + d ≤ (p + d) * (1 + 2 / h) := by nlinarith [div_nonneg hd0 hh0.le, show 0 ≤ 2 / h by positivity]
  have h2 : (1 + 2 / h) * (1 + 2 * Cx / h) ≤ 1 + (2 + 4 * Cx) / h := by
    have e : (1 + 2 / h) * (1 + 2 * Cx / h) = 1 + (2 + 2 * Cx) / h + 4 * Cx / h ^ 2 := by field_simp; ring
    have : 4 * Cx / h ^ 2 ≤ 2 * Cx / h := by
      rw [div_le_div_iff₀ (by positivity) hh0]
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Cx) hh0.le) (by linarith : (0 : ℝ) ≤ h - 2)]
    rw [e]
    have e2 : (2 + 4 * Cx) / h = (2 + 2 * Cx) / h + 2 * Cx / h := by ring
    linarith
  have h3 : (q + d) / (2 * ((d : ℝ) + 2)) * p * (1 + 2 * Cx / h) ≤
      (p + d) * (1 + 2 / h) / (2 * ((d : ℝ) + 2)) * p * (1 + 2 * Cx / h) := by gcongr
  calc _ ≤ _ := h3
    _ = (p * (p + d) / (2 * ((d : ℝ) + 2))) * ((1 + 2 / h) * (1 + 2 * Cx / h)) := by ring
    _ ≤ _ := by gcongr

/-- The `p`-th power of the oscillation bound in terms of `Pe` (`sections/05:96-98`). -/
theorem lipeu_Bpow_le {p Aq Cx h H hE E Ē x Pe γ : ℝ} (hp : 0 < p) (hAq : 0 ≤ Aq) (hCx : 0 < Cx)
    (hh : 0 < h) (hγ : 0 ≤ γ) (hhE : hE ≤ 2 * H) (hH : H ≤ γ * x * Real.log 3)
    (hE_def : E = Aq * p * (1 + 2 * Cx / h)) (hEĒ : E ≤ Ē) (hPe : (3 : ℝ) ^ (γ * (x - 1)) ≤ Pe)
    (hPe1 : 1 ≤ Pe) :
    (Cx * Real.exp (Aq * (H + Cx / h * hE))) ^ p ≤ Cx ^ p * 3 ^ (γ * Ē) * Pe ^ Ē := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hE0 : 0 ≤ E := by rw [hE_def]; positivity
  have hĒ : 0 ≤ Ē := hE0.trans hEĒ
  rw [Real.mul_rpow hCx.le (Real.exp_pos _).le, ← Real.exp_mul, mul_assoc (Cx ^ p)]
  have hCxp : 0 ≤ Cx ^ p := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hCxp
  have h1 : Aq * (H + Cx / h * hE) * p ≤ E * (γ * x * Real.log 3) := by
    have : Aq * (H + Cx / h * hE) * p ≤ Aq * (H + Cx / h * (2 * H)) * p := by
      gcongr
    refine this.trans ?_
    calc _ = E * H := by rw [hE_def]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hH hE0
  have h2 : Real.exp (E * (γ * x * Real.log 3)) = (3 : ℝ) ^ (γ * E) * ((3 : ℝ) ^ (γ * (x - 1))) ^ E := by
    rw [← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    congr 1; ring
  refine (Real.exp_le_exp.2 h1).trans ?_
  rw [h2]
  exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by gcongr))
    (((Real.rpow_le_rpow (by positivity) hPe hE0)).trans (Real.rpow_le_rpow_of_exponent_le hPe1 hEĒ))
    (by positivity) (by positivity)

theorem lipeu_lambda_le {Creg cG γ h p : ℝ} (hC : 0 < Creg) (hcG : cG ≤ 1) (hγ : 0 < γ) (hh : 0 < h)
    (hp : p ≤ cG * (γ * h) ^ (-(1 / 2 : ℝ))) (hγh : γ * h ≤ ((4 * Creg * Real.log 3)⁻¹) ^ 2) :
    h * p * Real.log 3 ≤ (4 * Creg * γ)⁻¹ := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hu : 0 < γ * h := by positivity
  have hs : Real.sqrt (γ * h) ≤ (4 * Creg * Real.log 3)⁻¹ :=
    Real.sqrt_le_iff.2 ⟨by positivity, hγh⟩
  have hs0 : 0 < Real.sqrt (γ * h) := Real.sqrt_pos.2 hu
  have hrp : (γ * h) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (γ * h))⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg hu.le]
  rw [hrp] at hp
  have hp1 : p ≤ (Real.sqrt (γ * h))⁻¹ := hp.trans (by
    calc cG * (Real.sqrt (γ * h))⁻¹ ≤ 1 * (Real.sqrt (γ * h))⁻¹ := by gcongr
      _ = _ := one_mul _)
  have hsq : Real.sqrt (γ * h) ^ 2 = γ * h := Real.sq_sqrt hu.le
  have h1 : h * p * Real.log 3 ≤ h * (Real.sqrt (γ * h))⁻¹ * Real.log 3 := by gcongr
  refine h1.trans ?_
  have h2 : 4 * Creg * Real.log 3 * Real.sqrt (γ * h) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * Creg * Real.log 3)
    rwa [mul_inv_cancel₀ (by positivity)] at this
  rw [show h * (Real.sqrt (γ * h))⁻¹ * Real.log 3 = h * Real.log 3 / Real.sqrt (γ * h) by ring,
    div_le_iff₀ hs0, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  calc h * Real.log 3 * (4 * Creg * γ) = (4 * Creg * Real.log 3) * (γ * h) := by ring
    _ = (4 * Creg * Real.log 3 * Real.sqrt (γ * h)) * Real.sqrt (γ * h) := by rw [mul_assoc _ _ (Real.sqrt (γ * h)), ← sq, hsq]
    _ ≤ 1 * Real.sqrt (γ * h) := mul_le_mul_of_nonneg_right h2 hs0.le
    _ = _ := one_mul _

theorem lipeu_scales (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γs : ℝ, 0 < γs ∧ γs ≤ 1 / 256 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γs → ∀ h : ℝ, 3 ≤ h →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, 4 ≤ pecletNumber M m →
      1 ≤ molecularRatio M.nu γ cstar (Peclet.lipec_molecularScale M.nu γ cstar) ∧
      Peclet.lipec_molecularScale M.nu γ cstar < Peclet.lipec_cellScale M.nu γ cstar h ∧
      (3 : ℝ) ^ (Peclet.lipec_cellScale M.nu γ cstar h - Peclet.lipec_molecularScale M.nu γ cstar) ≤
        h ^ (1 / (2 * γ)) ∧
      1 ≤ 2 * γ * ((m : ℝ) - Peclet.lipec_molecularScale M.nu γ cstar) ∧
      molecularRatio M.nu γ cstar (Peclet.lipec_cellScale M.nu γ cstar h + 2) ≤ 1 / h ∧
      2 / 3 * Real.sqrt h * (3 : ℝ) ^ (γ * ((m : ℝ) - Peclet.lipec_cellScale M.nu γ cstar h - 2)) ≤
        pecletNumber M m ∧
      pecletNumber M m ≤
        3 * Real.sqrt h * (3 : ℝ) ^ (γ * ((m : ℝ) - Peclet.lipec_cellScale M.nu γ cstar h - 2)) := by
  obtain ⟨γS, C₃, hγS, HS⟩ := abs_sigmaBar_sub_profile_le d hd cstar hcstar
  obtain ⟨γT, hγT, HT⟩ := Peclet.lipec_small_sqrt_mul_log C₃
  refine ⟨min (min γS γT) (1 / 256), lt_min (lt_min hγS hγT) (by norm_num), min_le_right _ _,
    fun γ hγ hγle h hh M hM hrot m hPe ↦ ?_⟩
  have hγS' : γ ≤ γS := (hγle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hγT' : γ ≤ γT := (hγle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hγ1 : γ ≤ 1 / 256 := hγle.trans (min_le_right _ _)
  have hν := M.nu_pos
  have hσpos : 0 < sigmaBar M m := by
    have := (le_div_iff₀ hν).1 hPe
    linarith
  have hσ : |sigmaBar M m - profile M.nu γ cstar m| ≤ sigmaBar M m / 2 := by
    refine (HS γ hγ hγS' M hM hrot m).trans ?_
    have := HT γ hγ hγT'
    nlinarith
  obtain ⟨-, h2, h3, h4⟩ := Peclet.lipec_peclet_bounds M m hγ hγ1 hcstar.1 hh hσ hPe
  exact ⟨(Peclet.lipec_molecularRatio_molecularScale hν hγ hcstar.1).1,
    Peclet.lipec_molecularScale_lt_cellScale hν hγ hγ1 hcstar.1 hh,
    (Peclet.lipec_zpow_sub_lt hν hγ hcstar.1 (by linarith)).le, h2,
    (Peclet.lipec_cellScale_spec hν hγ hcstar.1 (by linarith)).1, h3, h4⟩

end LagrangianIntermittency
