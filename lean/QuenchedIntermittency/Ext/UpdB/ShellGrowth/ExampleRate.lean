module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Ext.UpdB.ShellGrowth.FieldShot
import QuenchedIntermittency.Ext.UpdB.ShellGrowth.SwapBound
import QuenchedIntermittency.Separation.Growth.Main.Moment
import QuenchedIntermittency.Separation.Main.Rate

/-! # The rate of the structure functions of the example

Section 12 of Theorem `t.bs.laplace`(b) (`sections/13-bshells.tex:124-163`). The swap lower bound and the
contribution of the central cell give, for every order `r ≥ 2`, the lower bound `a √γ r - b` for the rate of
the structure function, with `a = c K / (D log 3)` for the amplitude `K = A amp`. The loss `b` depends on the
probability of one swap, but not on `r` and `γ`. -/

public section

open MeasureTheory Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling QuenchedIntermittency.Separation
open scoped NNReal ENNReal

namespace QuenchedIntermittency.ShellGrowth

/-- The factors of the moment bound, for `X = c K √γ`, `ℓ = -log q` and `S ≤ k + 3`. -/
private theorem factors_le {d S : ℕ} {r X B q k : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hSk : (S : ℝ) ≤ k + 3) :
    (4 * √(d : ℝ)) ^ (-r) * (3 : ℝ) ^ (-(d * k)) *
        Real.exp (X * r * S - 2 * ((B - Real.log q) / 2) * (k + 3)) ≤
      (d : ℝ) ^ (-r / 2) * (3 : ℝ) ^ (-(d * k)) * (1 / 4 * Real.exp (X * S)) ^ r *
        (Real.exp (-B * (k + 3)) * q ^ S) := by
  have hd : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 : (4 * √(d : ℝ)) ^ (-r) = (1 / 4) ^ r * (d : ℝ) ^ (-r / 2) := by
    rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hd,
      one_div (4 : ℝ), Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    congr 2
    ring
  have h2 : (1 / 4 * Real.exp (X * S)) ^ r = (1 / 4) ^ r * Real.exp (X * r * S) := by
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  have h3 : Real.exp (X * r * S - 2 * ((B - Real.log q) / 2) * (k + 3)) ≤
      Real.exp (X * r * S) * (Real.exp (-B * (k + 3)) * q ^ S) := by
    have h4 : q ^ S = Real.exp (S * Real.log q) := by
      rw [Real.exp_nat_mul, Real.exp_log hq]
    rw [h4, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonpos_right hSk (Real.log_nonpos hq.le hq1)
    linarith only [this]
  rw [h1, h2]
  calc _ = (1 / 4 : ℝ) ^ r * (d : ℝ) ^ (-r / 2) * (3 : ℝ) ^ (-(d * k)) *
        Real.exp (X * r * S - 2 * ((B - Real.log q) / 2) * (k + 3)) := rfl
    _ ≤ (1 / 4 : ℝ) ^ r * (d : ℝ) ^ (-r / 2) * (3 : ℝ) ^ (-(d * k)) *
        (Real.exp (X * r * S) * (Real.exp (-B * (k + 3)) * q ^ S)) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- **The finite-depth bound of the example.** The constants `c, D, Kmin` depend only on `d` and `c*`,
and `b` only on `d, c*, A, amp, lam₂`. For small `γ` and every `r ≥ 2` and `ε > 0`, the structure
functions of order `r` of all models made of the shot noise are at least `3^((a √γ r - b - ε) N)` at
every large depth `N = k + 2`, where `a = c A amp / (D log 3)`. -/
theorem eventually_structureFn_ge (d : ℕ) [NeZero d] (hd : 2 ≤ d) {cstar : ℝ}
    (hc : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ c D Kmin : ℝ, 0 < c ∧ 0 < D ∧ 1 ≤ Kmin ∧
      ∀ (A amp : ℝ) (lam₂ : ℝ≥0), Kmin ≤ A * amp → 0 < lam₂ → lam₂ ≤ 1 →
      ∃ b : ℝ, ∀ Cmol ≥ 0, ∀ κ ∈ Set.Ioo (2 / 3 : ℝ) 1,
      ∃ γK : ℝ, 0 < γK ∧ γK ≤ 1 / 4 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γK → ∀ r : ℝ, 2 ≤ r →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ M : ABKModel d, IsShellModel M γ cstar →
        IsRotationInvariant M → ShellField.zeroShellLaw M.P = bumpLaw d A amp lam₂ →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / (blockLength κ γ : ℝ) →
      ∀ e' : Vec d, vecNorm e' = 1 →
        ENNReal.ofReal ((3 : ℝ) ^
          ((c * (A * amp) / (D * Real.log 3) * √γ * r - b - ε) * ((k : ℝ) + 2))) ≤
          IntermittentField.structureFn M e' r (n + 2 + k) n (by omega) := by
  obtain ⟨B, c, L, Ds, Kmin, -, hc₀, hL, hDs, hKmin, h⟩ := swap_lower_bound d hd hc
  refine ⟨c, Ds, Kmin, hc₀, Int.cast_pos.2 hDs, hKmin, fun A amp lam₂ hK hlam0 hlam ↦ ?_⟩
  obtain ⟨q, hq, hq1, h⟩ := h A amp lam₂ hK hlam0 hlam
  refine ⟨d + 2 * ((B - Real.log q) / 2) / Real.log 3, fun Cmol hmol κ hκ ↦ ?_⟩
  obtain ⟨γK, hγK, hγK', h⟩ := h Cmol hmol κ hκ
  refine ⟨γK, hγK, hγK', fun γ hγ hγle r hr ε hε ↦ ?_⟩
  have hX : 0 ≤ c * (A * amp) * √γ :=
    mul_nonneg (mul_nonneg hc₀.le (by linarith only [hK, hKmin])) (Real.sqrt_nonneg _)
  have hdepth : ∀ᶠ k : ℕ in atTop, L + Ds ≤ (k : ℤ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hdepth, qisep_depth_lower d (by omega) hDs (L := L) r ((B - Real.log q) / 2)
    (mul_nonneg hX (by linarith only [hr] : 0 ≤ r)) hε] with k hk hrate M hM hR hρ n hn e' he'
  have hprob := h γ hγ hγle M hM hR hρ n (n + 2 + k) (by omega) hn
  have hcell := qigrowC_structureFn_ge_centralCell hd hc hM hR (show n + 2 ≤ n + 2 + (k : ℤ) by omega)
    hr e' he' (a := 1 / 4 * Real.exp (c * (A * amp) * √γ *
      (qigrowA_count n (n + 2 + k) L Ds : ℝ))) (by positivity)
  have hrate := hrate n
  have hcount : qigrowA_count n (n + 2 + k) L Ds = ((k : ℤ) - L) / Ds := by
    unfold qigrowA_count
    congr 1
    ring
  have hS0 : 0 ≤ qigrowA_count n (n + 2 + k) L Ds :=
    hcount ▸ Int.ediv_nonneg (by omega) hDs.le
  have hSk : qigrowA_count n (n + 2 + k) L Ds ≤ k :=
    hcount ▸ (Int.ediv_le_self _ (by omega)).trans (by omega)
  obtain ⟨S, hS⟩ := Int.eq_ofNat_of_zero_le hS0
  rw [hS] at hprob hcell hrate hSk
  rw [Int.toNat_natCast, Int.cast_natCast] at hprob
  rw [Int.cast_natCast] at hcell hrate
  have hN : ((n + 2 + (k : ℤ) : ℤ) : ℝ) - n = (k : ℝ) + 2 := by push_cast; ring
  rw [hN, show (k : ℝ) + 2 + 1 = k + 3 by ring] at hprob
  rw [hN, add_sub_cancel_right] at hcell
  have hSk' : (S : ℝ) ≤ (k : ℝ) + 3 := by
    have : (S : ℝ) ≤ k := by exact_mod_cast hSk
    linarith only [this]
  refine le_trans ?_ ((mul_le_mul_right hprob _).trans hcell)
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (hrate.trans (factors_le hq hq1 hSk')))
  congr 3
  ring

end QuenchedIntermittency.ShellGrowth
