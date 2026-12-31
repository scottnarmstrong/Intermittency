module

public import LagrangianIntermittency.Peclet.Faces.Def
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
import LagrangianIntermittency.Peclet.Faces.LowerMain
import LagrangianIntermittency.Peclet.Faces.Near
import LagrangianIntermittency.Peclet.Faces.Far
import LagrangianIntermittency.Peclet.Lower.Growth

/-! # Proposition 3.14 (`sections/05-peclet.tex:104-126`)

The lower bound `lifaces_lower`, the upper bound `lifaces_far` for `m ≥ n + k_b + 6` and the maximum
principle `lifaces_near` for `m < n + k_b + 6`. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

theorem lifaces_main (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) (Cmol : ℝ) (hCmol : 0 ≤ Cmol) :
    ∃ c C γ₁ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 0 < γ₁ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) → ∀ i : Fin d,
      0 < lifacesE M n m p i ∧ lifacesE M n m p i < ⊤ ∧
      |Real.log (lifacesE M n m p i).toReal - growthExponent d p * γ * (m - n) * Real.log 3| ≤
        C * p + C / blockLength κ γ * growthExponent d p * γ * (m - n) := by
  obtain ⟨cl, Cl, γl, hcl, hcl1, hCl, hγl, -, Hl⟩ := lifaces_lower d hd cstar hcstar κ hκ Cmol hCmol
  obtain ⟨kb, -, cf, Cf, γf, hcf, -, -, hγf, hγf1, Hf⟩ :=
    lifaces_far d hd cstar hcstar κ hκ Cmol hCmol
  set Cn : ℝ := Real.log d + 2 * (kb + 6) with hCn
  set C := max (max Cl Cf) Cn with hC
  have hCl' : Cl ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCf' : Cf ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCn' : Cn ≤ C := le_max_right _ _
  refine ⟨min cl cf, C, min γl γf, lt_min hcl hcf, (min_le_left _ _).trans hcl1, hCl.trans hCl',
    lt_min hγl hγf, ?_⟩
  intro γ hγ hγle M hM hrot n m hnm hmol p hp hpc i
  have hγ256 : γ ≤ 1 / 256 := hγle.trans ((min_le_right _ _).trans hγf1)
  have hh4 : (4 : ℝ) ≤ blockLength κ γ := Peclet.lipec_four_le_blockLength hκ.1 hγ hγ256
  have hh0 : (0 : ℝ) < blockLength κ γ := by linarith
  have hrp : 0 ≤ (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_nonneg (mul_nonneg hγ.le hh0.le) _
  have hpl := hpc.trans (mul_le_mul_of_nonneg_right (min_le_left cl cf) hrp)
  have hpf := hpc.trans (mul_le_mul_of_nonneg_right (min_le_right cl cf) hrp)
  have hmn : (0 : ℝ) ≤ (m : ℝ) - n := by
    have : ((n : ℤ) : ℝ) ≤ m := by exact_mod_cast (show n ≤ m by omega)
    linarith
  have hp0 : 0 ≤ p := by linarith
  have hA : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  set T := growthExponent d p * γ * (m - n) * Real.log 3 with hT
  set W := growthExponent d p * γ * ((m : ℝ) - n) with hW
  have hW0 : 0 ≤ W := mul_nonneg (mul_nonneg hA hγ.le) hmn
  have hmono : ∀ C' : ℝ, C' ≤ C → C' * p + C' / blockLength κ γ * growthExponent d p * γ * (m - n) ≤
      C * p + C / blockLength κ γ * growthExponent d p * γ * (m - n) := fun C' h ↦ by
    have e : ∀ x : ℝ, x / blockLength κ γ * growthExponent d p * γ * (m - n) =
        x / blockLength κ γ * W := fun x ↦ by rw [hW]; ring
    rw [e, e]
    exact add_le_add (mul_le_mul_of_nonneg_right h hp0)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h hh0.le) hW0)
  have hlow : ENNReal.ofReal (Real.exp (T -
      (C * p + C / blockLength κ γ * growthExponent d p * γ * (m - n)))) ≤ lifacesE M n m p i := by
    refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      (Hl γ hγ (hγle.trans (min_le_left _ _)) M hM hrot n m hnm hmol p hp hpl i)
    have := hmono Cl hCl'
    linarith
  have hup : lifacesE M n m p i ≤ ENNReal.ofReal (Real.exp (T +
      (C * p + C / blockLength κ γ * growthExponent d p * γ * (m - n)))) := by
    by_cases hfar : n + kb + 6 ≤ m
    · refine (Hf γ hγ (hγle.trans (min_le_right _ _)) M hM hrot n m hfar hmol p hp hpf i).trans
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      have := hmono Cf hCf'
      linarith
    · refine (lifaces_near M hnm i hp0).trans (ENNReal.ofReal_le_ofReal ?_)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd1
      have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by linarith)
      have h3 : (0 : ℝ) < (3 : ℝ) ^ (m - n) := zpow_pos (by norm_num) _
      rw [Real.rpow_def_of_pos (mul_pos hsd h3)]
      refine Real.exp_le_exp.2 ?_
      have hlog : Real.log (Real.sqrt d * (3 : ℝ) ^ (m - n)) ≤ Cn := by
        rw [Real.log_mul hsd.ne' h3.ne', Real.log_sqrt (by linarith), Real.log_zpow]
        have hk : ((m - n : ℤ) : ℝ) ≤ kb + 6 := by
          have : m - n ≤ (kb : ℤ) + 6 := by omega
          exact_mod_cast this
        have hk0 : (0 : ℝ) ≤ ((m - n : ℤ) : ℝ) := by push_cast; exact hmn
        have hl3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
        have := mul_le_mul hk hl3 (Real.log_nonneg (by norm_num)) (by positivity)
        rw [hCn]; linarith
      have h1 := mul_le_mul_of_nonneg_right (hlog.trans hCn') hp0
      have hT0 : 0 ≤ T := mul_nonneg hW0 (Real.log_nonneg (by norm_num))
      have h2 : 0 ≤ C / blockLength κ γ * growthExponent d p * γ * (m - n) := by
        have : 0 ≤ C := zero_le_one.trans (hCl.trans hCl')
        have e : C / blockLength κ γ * growthExponent d p * γ * (m - n) =
            C / blockLength κ γ * W := by rw [hW]; ring
        rw [e]; exact mul_nonneg (div_nonneg this hh0.le) hW0
      linarith
  have htop : lifacesE M n m p i < ⊤ := hup.trans_lt ENNReal.ofReal_lt_top
  have hpos : 0 < lifacesE M n m p i :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le hlow
  refine ⟨hpos, htop, ?_⟩
  have h1 := ENNReal.toReal_mono htop.ne hlow
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
  rw [ENNReal.toReal_ofReal (Real.exp_nonneg _)] at h1 h2
  have h0 : 0 < (lifacesE M n m p i).toReal := ENNReal.toReal_pos hpos.ne' htop.ne
  have h3 := (Real.le_log_iff_exp_le h0).2 h1
  have h4 := (Real.log_le_iff_le_exp h0).2 h2
  rw [abs_le]
  constructor <;> linarith

end LagrangianIntermittency
