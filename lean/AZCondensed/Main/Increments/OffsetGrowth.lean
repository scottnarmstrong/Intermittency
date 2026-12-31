module

public import AZCondensed.Frozen.Defs.observationMoment
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.growthExponent
public import AZCondensed.Frozen.Defs.molecularRatio
public import AZCondensed.Growth.Basic.IncrementScales
import AZCondensed.Prelim.Misc.Molecular
import AZCondensed.Main.Growth.FixedP
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The growth estimate for the offset-dependent observation moment. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AZCondensed.Increments

theorem increment_blockLength_one_le {γ : ℝ} (hγ : 0 < γ) (hγmax : γ ≤ 1 / 4) :
    1 ≤ (blockLength γ : ℝ) := by
  exact_mod_cast (show 1 ≤ blockLength γ from Int.ceil_pos.2
    (mul_pos (by norm_num) (abs_pos.2 (Real.logb_neg (by norm_num) hγ (by linarith)).ne)))

theorem increment_exponent_gamma_le (d : ℕ) {p γ c : ℝ} (hp : 2 ≤ p) (hγ : 0 < γ)
    (hγmax : γ ≤ 1 / 4) (hc : c ≤ 1)
    (hpr : p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ))) :
    growthExponent d p * γ ≤ p * Real.sqrt γ := by
  have hh := increment_blockLength_one_le hγ hγmax
  have hx : 0 < γ * blockLength γ := mul_pos hγ (by linarith)
  have hpr' := hpr.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  rw [one_mul, Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, ← one_div] at hpr'
  have hsqrt := (le_div_iff₀ (Real.sqrt_pos.2 hx)).1 hpr'
  have hx' : γ ≤ γ * blockLength γ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hγ.le
  have hle : p * Real.sqrt γ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hx') (show 0 ≤ p by linarith)).trans hsqrt
  have hA : growthExponent d p ≤ p ^ 2 := by
    unfold growthExponent
    apply (div_le_iff₀ (by positivity)).2
    have hd : 0 ≤ (d : ℝ) := by positivity
    nlinarith only [mul_nonneg hd (show 0 ≤ p * (2 * p - 1) by exact mul_nonneg (by linarith) (by linarith)),
      sq_nonneg p]
  have hps : 0 ≤ p * Real.sqrt γ := by positivity
  have hs : (p * Real.sqrt γ) ^ 2 = p ^ 2 * γ := by
    rw [mul_pow, Real.sq_sqrt hγ.le]
  calc
    _ ≤ p ^ 2 * γ := mul_le_mul_of_nonneg_right hA hγ.le
    _ = (p * Real.sqrt γ) * (p * Real.sqrt γ) := by rw [← hs, pow_two]
    _ ≤ p * Real.sqrt γ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hps

/-- Theorem 9.3 (offset growth). Uniform offset moment growth, with the choice of order constant
from the induction range. -/
theorem offset_growth_of_inputs
    (inc_induction : ∀ (d : ℕ) (_hd : 2 ≤ d) (cstar : ℝ)
      (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
    ∃ C₀ : ℝ, 256 ≤ C₀ ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ lam / blockLength γ →
    ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
    ∀ obs : Observation d n,
    ∀ m : ℤ, n + 2 ≤ m → ∀ k : Fin d → ℤ,
      let S := observationMoment M n e' obs p m k
      0 < S ∧ S < ⊤ ∧
        |Real.log S.toReal - Real.log 3 * growthExponent d p * γ * (m - n - 2)| ≤
          C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * (m - n - 2))
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ lam : ℝ, 0 ≤ lam →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
    ∀ (r : ℝ) (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5)),
    M.nu ^ 2 * γ ≤ lam / blockLength γ * cstar * r ^ (2 * γ) →
    ∀ υ : {v : Vec d // v ∈ cube 0 0},
      let n : ℤ := ⌈Real.logb 3 r⌉ + 1
      let hrs := Growth.increment_scales m r hr hrm
      let S := observationMoment M n e' (some ⟨(r, υ.1), hrs.1, hrs.2.1, υ.2⟩) p m 0
      0 < S ∧ S < ⊤ ∧
      |Real.log S.toReal - growthExponent d p * γ * Real.log ((3 : ℝ) ^ m / r)| ≤
        C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ *
          Real.log ((3 : ℝ) ^ m / r) := by
  obtain ⟨C₀, hC₀, hind⟩ := inc_induction d hd cstar hcstar
  obtain ⟨hc, hc1, hi, hprange⟩ := fixed_p_growth_range C₀ hC₀
  let c := C₀ ^ (-(1 / 2 : ℝ))
  refine ⟨c, hc, hc1, fun lam hlam ↦ ?_⟩
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀max, hind⟩ := hind lam hlam
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog81 : 0 < Real.log 81 := Real.log_pos (by norm_num)
  let D := C * (1 + (Real.log 3)⁻¹) + Real.log 81
  have hDC : C ≤ D := by
    dsimp [D]
    nlinarith only [hC, hlog81, inv_pos.mpr hlog3,
      mul_nonneg (show 0 ≤ C by linarith) (inv_nonneg.mpr hlog3.le)]
  have hDC' : C * (Real.log 3)⁻¹ ≤ D := by
    dsimp [D]
    linarith only [hC, hlog81]
  refine ⟨D, γ₀, hC.trans hDC, hγ₀, hγ₀max.trans hi, ?_⟩
  intro γ hγ hγmax p hp hpmax M hM hR m e' he' r hr hrm hmol υ n hrs S
  have hγ' := hγmax.trans (hγ₀max.trans hi)
  have hh := increment_blockLength_one_le hγ hγ'
  have hhpos : 0 < (blockLength γ : ℝ) := by linarith
  have hrange := hprange γ p hγ (hγmax.trans hγ₀max) hp hpmax
  have hmol' := (Misc.molecularRatio_le_of_increment cstar lam γ M.nu hcstar.1 hlam hγ m r hr hrm hmol)
  have hS := hind γ hγ hγmax p hp hrange M hM hR n (hmol'.1.trans hmol'.2)
    e' he' (some ⟨(r, υ.1), hrs.1, hrs.2.1, υ.2⟩) m (by have := hrs.2.2.2.2; omega) 0
  refine ⟨hS.1, hS.2.1, ?_⟩
  let A := growthExponent d p * γ
  let L := Real.log ((3 : ℝ) ^ (n + 2) / r)
  let N : ℝ := (m : ℝ) - n - 2
  have hA : 0 ≤ A := by dsimp [A, growthExponent]; positivity
  have hN : 0 ≤ N := by
    have hz : n + 2 ≤ m := by have := hrs.2.2.2.2; omega
    dsimp [N]
    have hz' : (n : ℝ) + 2 ≤ m := by exact_mod_cast hz
    linarith only [hz']
  have hL : 0 ≤ L := Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 27).trans hrs.2.2.1)
  have hL' : L ≤ Real.log 81 := Real.log_le_log (by positivity) hrs.2.2.2.1.le
  have hsplit : Real.log ((3 : ℝ) ^ m / r) = Real.log 3 * N + L := by
    dsimp [N, L]
    rw [Real.log_div (by positivity : (3 : ℝ) ^ m ≠ 0) hr.ne',
      Real.log_div (by positivity : (3 : ℝ) ^ (n + 2) ≠ 0) hr.ne',
      Real.log_zpow, Real.log_zpow, Int.cast_add]
    dsimp only [n]
    push_cast
    ring
  have hA' : A ≤ p * Real.sqrt γ := increment_exponent_gamma_le d hp hγ hγ' hc1 hpmax
  have hbase : |Real.log S.toReal - A * (Real.log 3 * N)| ≤
      C * p * Real.sqrt γ + C / blockLength γ * A * N := by
    have h := hS.2.2
    change |Real.log S.toReal - Real.log 3 * growthExponent d p * γ * N| ≤
      C * p * Real.sqrt γ + C / blockLength γ * growthExponent d p * γ * N at h
    rw [show A * (Real.log 3 * N) = Real.log 3 * growthExponent d p * γ * N by dsimp [A]; ring,
      show C / (blockLength γ : ℝ) * A * N = C / blockLength γ * growthExponent d p * γ * N by dsimp [A]; ring]
    exact h
  have hterm : A * L ≤ Real.log 81 * p * Real.sqrt γ := by
    calc
      _ ≤ A * Real.log 81 := mul_le_mul_of_nonneg_left hL' hA
      _ ≤ p * Real.sqrt γ * Real.log 81 := mul_le_mul_of_nonneg_right hA' hlog81.le
      _ = _ := by ring
  have hcoef : C / blockLength γ * A * N ≤
      D / blockLength γ * A * (Real.log 3 * N + L) := by
    have hDlog : C ≤ D * Real.log 3 := by
      have := (div_le_iff₀ hlog3).1 (show C / Real.log 3 ≤ D by rwa [div_eq_mul_inv])
      exact this
    calc
      _ ≤ (D * Real.log 3) / blockLength γ * A * N :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right hDlog hhpos.le) hA) hN
      _ = D / blockLength γ * A * (Real.log 3 * N) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hL)
        (mul_nonneg (div_nonneg (by linarith) hhpos.le) hA)
  change |Real.log S.toReal - A * Real.log ((3 : ℝ) ^ m / r)| ≤ _
  rw [hsplit]
  calc
    _ = |(Real.log S.toReal - A * (Real.log 3 * N)) + -(A * L)| := by congr 1; ring
    _ ≤ |Real.log S.toReal - A * (Real.log 3 * N)| + |-(A * L)| := abs_add_le _ _
    _ ≤ C * p * Real.sqrt γ + C / blockLength γ * A * N + A * L := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg hA hL)]
      exact add_le_add_left hbase _
    _ ≤ D * p * Real.sqrt γ + D / blockLength γ * A * (Real.log 3 * N + L) := by
      have hDC81 : C + Real.log 81 ≤ D := by
        dsimp [D]
        nlinarith only [mul_nonneg (show 0 ≤ C by linarith) (inv_nonneg.mpr hlog3.le)]
      have hh := mul_le_mul_of_nonneg_right hDC81 (show 0 ≤ p * Real.sqrt γ by positivity)
      linarith only [hterm, hcoef, hh]
    _ = _ := by dsimp only [A]; ring

end AZCondensed.Increments
