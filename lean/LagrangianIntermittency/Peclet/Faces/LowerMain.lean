module

public import LagrangianIntermittency.Peclet.Faces.Lower
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
import IntermittentField.Block.Remainders.Columns
import LagrangianIntermittency.Peclet.Lower.Growth
import LagrangianIntermittency.Peclet.Lower.Sphere
import LagrangianIntermittency.Similarity.ESS.Cells

/-! # The lower bound of Proposition 3.14 (`sections/05-peclet.tex:111-119`)

`E ≥ κ_{d,p} 𝒮_p(m;n)` with `κ_{d,p} ≥ d^{-p/2}` and AZ's Theorem 1.3 and Proposition 3.8(c) for
`𝒮_p(m;n)`: `E ≥ exp(A_d(p) γ (m-n) log 3 - C p - (C/h) A_d(p) γ (m-n))`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

theorem lifaces_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ)
    (hκ : 2 / 3 < κ ∧ κ < 1) (Cmol : ℝ) (hCmol : 0 ≤ Cmol) :
    ∃ c C γ₁ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 0 < γ₁ ∧ γ₁ ≤ 1 / 256 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) → ∀ i : Fin d,
      ENNReal.ofReal (Real.exp (growthExponent d p * γ * (m - n) * Real.log 3 - C * p -
        C / blockLength κ γ * growthExponent d p * γ * (m - n))) ≤ lifacesE M n m p i := by
  obtain ⟨c, C₁, γ₀, hc, hc1, hC₁, hγ₀, hγ₀1, H⟩ :=
    Peclet.lipec_structureFn_lower d hd cstar hcstar κ hκ Cmol hCmol
  have hd0 : 0 < d := by omega
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd0)
  refine ⟨c, 2 * C₁ + 1 + Real.log d, γ₀, hc, hc1, by linarith, hγ₀, hγ₀1, ?_⟩
  intro γ hγ hγle M hM hrot n m hl hmol p hp hpc i
  obtain ⟨κd, hκd, hmom⟩ := Peclet.lipec_sphere_moment d hd0 p hp
  have hk : ((d : ℝ)⁻¹) ^ (p / 2) ≤ κd := by
    have h1 := hmom (Pi.single i 1)
    rw [bkrem_vecNorm_single, Real.one_rpow, mul_one] at h1
    simp_rw [vecDot_single_left] at h1
    exact (Peclet.lipec_coord_moment_ge hd0 hp i).trans_eq h1
  have hS := H γ hγ hγle p hp hpc M hM hrot n hmol _ (bkrem_vecNorm_single i) m hl
  have hE := lifaces_ge_structureFn M (by linarith) hκd hmom i hl
  have hh4 : (4 : ℝ) ≤ blockLength κ γ := Peclet.lipec_four_le_blockLength hκ.1 hγ (hγle.trans hγ₀1)
  have hhpos : (0 : ℝ) < blockLength κ γ := by linarith
  have hpγ : p ≤ γ ^ (-(1 / 2 : ℝ)) := ESS.le_rpow_of_le_mul_rpow hc1 hγ (by linarith) hpc
  have hs : p * Real.sqrt γ ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hpγ (Real.sqrt_nonneg γ)
    rwa [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, inv_mul_cancel₀ (Real.sqrt_pos.2 hγ).ne'] at this
  have hγ1 : γ ≤ 1 := hγle.trans (hγ₀1.trans (by norm_num))
  have hsq : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.2 hγ1
  have hγp : γ * p ^ 2 ≤ 1 := by
    have := mul_self_le_mul_self (by positivity) hs
    nlinarith [Real.mul_self_sqrt hγ.le]
  have hA : growthExponent d p ≤ p ^ 2 / 4 := by
    unfold growthExponent
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d), mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
      (sub_nonneg.2 hp)]
  have hA0 : 0 ≤ growthExponent d p := by unfold growthExponent; positivity
  have hl3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
  have hl30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hk0 : (0 : ℝ) ≤ (m : ℝ) - (n + 2) := by
    have : ((n + 2 : ℤ) : ℝ) ≤ m := by exact_mod_cast hl
    push_cast at this; linarith
  set h := (blockLength κ γ : ℝ)
  set q := growthExponent d p * γ * ((m : ℝ) - (n + 2))
  set Q := growthExponent d p * γ * ((m : ℝ) - n)
  have hq0 : 0 ≤ q := by positivity
  have hqQ : Q = q + 2 * (growthExponent d p * γ) := by simp only [q, Q]; ring
  have hAγ : 2 * Real.log 3 * (growthExponent d p * γ) ≤ p := by
    have : growthExponent d p * γ ≤ p ^ 2 / 4 * γ := mul_le_mul_of_nonneg_right hA hγ.le
    nlinarith [mul_nonneg hl30 (mul_nonneg hA0 hγ.le)]
  have hCh : 0 ≤ (C₁ * Real.log 3) / h * q := by positivity
  have hCQ : (C₁ * Real.log 3) / h * q ≤ (2 * C₁ + 1 + Real.log d) / h * Q := by
    have : (C₁ * Real.log 3) / h ≤ (2 * C₁ + 1 + Real.log d) / h := by
      gcongr; nlinarith
    calc _ ≤ (2 * C₁ + 1 + Real.log d) / h * q := mul_le_mul_of_nonneg_right this hq0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [hqQ]; nlinarith [mul_nonneg hA0 hγ.le]) (by positivity)
  have hexp : Real.log 3 * growthExponent d p * γ * ((m : ℝ) - (n + 2)) = Real.log 3 * q := by
    simp only [q]; ring
  rw [hexp] at hS
  have hT : growthExponent d p * γ * (m - n) * Real.log 3 - (2 * C₁ + 1 + Real.log d) * p -
      (2 * C₁ + 1 + Real.log d) / h * growthExponent d p * γ * (m - n) ≤
      -(p / 2 * Real.log d) + (Real.log 3 * q * (1 - C₁ / h) - 2 * C₁ * p * Real.sqrt γ) := by
    have e1 : (2 * C₁ + 1 + Real.log d) / h * growthExponent d p * γ * (m - n) =
        (2 * C₁ + 1 + Real.log d) / h * Q := by simp only [Q]; ring
    have e2 : Real.log 3 * q * (C₁ / h) = (C₁ * Real.log 3) / h * q := by ring
    have e3 : growthExponent d p * γ * (m - n) * Real.log 3 = Real.log 3 * Q := by simp only [Q]; ring
    rw [e1, e3, mul_sub, mul_one, e2]
    have h5 : 2 * C₁ * p * Real.sqrt γ ≤ 2 * C₁ * p := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * C₁ * p)
      linarith
    have e4 : Real.log 3 * Q = Real.log 3 * q + 2 * Real.log 3 * (growthExponent d p * γ) := by
      rw [hqQ]; ring
    have h6 := mul_nonneg hlogd (by linarith : (0 : ℝ) ≤ p)
    linarith
  have hpow : ((d : ℝ)⁻¹) ^ (p / 2) = Real.exp (-(p / 2 * Real.log d)) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_inv]; ring_nf
  calc _ ≤ ENNReal.ofReal (Real.exp (-(p / 2 * Real.log d) + (Real.log 3 * q * (1 - C₁ / h) -
        2 * C₁ * p * Real.sqrt γ))) := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hT)
    _ = ENNReal.ofReal (((d : ℝ)⁻¹) ^ (p / 2)) * ENNReal.ofReal (Real.exp (Real.log 3 * q *
        (1 - C₁ / h) - 2 * C₁ * p * Real.sqrt γ)) := by
      rw [← ENNReal.ofReal_mul (by positivity), hpow, ← Real.exp_add]
    _ ≤ ENNReal.ofReal κd * structureFn M (Pi.single i 1) p m n hl := by
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal hk) hS
    _ ≤ _ := hE

end LagrangianIntermittency
