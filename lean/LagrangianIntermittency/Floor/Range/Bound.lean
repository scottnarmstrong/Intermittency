module

public import AnomalousScaling.Frozen.Defs.rotStructure
public import AnomalousScaling.Frozen.Defs.kappa
public import LagrangianIntermittency.Frozen.Defs.quenchedExponent
public import LagrangianIntermittency.Floor.Range.Cell

import LagrangianIntermittency.Floor.Exponents.Lower
import LagrangianIntermittency.Floor.Exponents.Scale
import AnomalousScaling.Frozen.Defs.normalization
import IntermittentField.Block.Remainders.Columns

/-! # The upper bound of AZ Corollary 1.4 gives a lower bound for `ζ_p` (`sections/06-floor.tex:63-70`)

If, for every `i`, `limsup_m log S^{(i)}_m(p) / ((m-n) log 3) ≤ B` for the structure functions `S^{(i)}`
of AZ at the rotation `Id`, `e = ξ` and `e' = e_i`, then for every `ε > 0` eventually
`I_{m,n}(p;ξ) ≤ K 3^{-(p-B-ε)(m-n)}` (`lirange_bound`), and a bound of this form for a sequence `A m`
gives `β ≤ liminf_m (-log A_m)/((m-n) log 3)` (`lirange_le_liminf`). -/

public section

open Filter Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace LagrangianIntermittency

variable {d : ℕ}

/-- From a bound `ε`-below `β` of the exponential type to the `liminf`. -/
theorem lirange_le_liminf (n : ℤ) (A : ℤ → ENNReal) (β : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℤ in atTop,
      A m ≤ ENNReal.ofReal (K * Real.exp (-(β - ε) * ((m - n : ℤ) : ℝ) * Real.log 3))) :
    (β : EReal) ≤ liminf (fun m : ℤ ↦ -ENNReal.log (A m) *
      ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop := by
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨r, har, hrβ⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  have hr : r < β := by exact_mod_cast hrβ
  obtain ⟨K, hK, hA⟩ := h (β - r) (by linarith)
  refine har.trans_le (lifloor_le_liminf n A (fun _ ↦ Real.log K) (β := r) ?_ ?_)
  · filter_upwards [hA] with m hm
    rw [sub_sub_cancel] at hm
    refine (ENNReal.log_le_log hm).trans (le_of_eq ?_)
    rw [ENNReal.log_ofReal_of_pos (by positivity), Real.log_mul hK.ne' (Real.exp_pos _).ne',
      Real.log_exp]
    congr 1
    ring
  · intro ε hε
    have := lifloor_error_le (Real.log K) 0 le_rfl n (fun _ ↦ 0)
      (fun δ hδ ↦ (eventually_ge_atTop 0).mono fun m hm ↦ by
        have : (0 : ℝ) ≤ m := by exact_mod_cast hm
        positivity) ε hε
    simpa using this

/-- `log S / t < B'` with `t > 0` gives `S ≤ exp (B' t)`. -/
theorem lirange_le_exp_of_div_lt {S t B' : ℝ} (ht : 0 < t)
    (h : ENNReal.log (ENNReal.ofReal S) / (t : ℝ) < (B' : EReal)) : S ≤ Real.exp (B' * t) := by
  by_cases hS : 0 < S
  · rw [ENNReal.log_ofReal_of_pos hS, ← EReal.coe_div, EReal.coe_lt_coe_iff, div_lt_iff₀ ht] at h
    exact ((Real.log_lt_iff_lt_exp hS).1 h).le
  · exact (not_lt.1 hS).trans (Real.exp_pos _).le

/-- `3^{-(m-n) p} = exp (-p (m-n) log 3)`. -/
theorem lirange_zpow_rpow (t : ℤ) (p : ℝ) :
    ((3 : ℝ) ^ (-t)) ^ p = Real.exp (-p * (t : ℝ) * Real.log 3) := by
  rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
  congr 1
  push_cast
  ring

/-- **The upper bound of AZ Corollary 1.4 at the identity rotation gives `I_{m,n}(p;ξ) ≤ K 3^{-(p-B-ε)(m-n)}`
eventually**, for every `ε > 0` (`sections/06-floor.tex:63-70`). -/
theorem lirange_bound (M : ABKModel d) {p : ℝ} (hp : 2 ≤ p) {n : ℤ} (ξ : Vec d)
    (ω : ℤ → ShellField d) {B : ℝ} (hκ : 0 < kappa d p)
    (hS : ∀ i : Fin d, limsup (fun m : ℤ ↦ ENNReal.log (ENNReal.ofReal
      (rotStructure M n ξ (Pi.single i 1) p m 1 ω)) / (Real.log 3 * (m - n) : ℝ)) atTop ≤
        (B : EReal)) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ m : ℤ in atTop, ENNReal.ofReal (cellGradientSum M p m n ξ ω) ≤
      ENNReal.ofReal (K * Real.exp (-(p - B - ε) * ((m - n : ℤ) : ℝ) * Real.log 3)) := by
  have := neZero_of_model M
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hev : ∀ᶠ m : ℤ in atTop, ∀ i : Fin d, ENNReal.log (ENNReal.ofReal
      (rotStructure M n ξ (Pi.single i 1) p m 1 ω)) / (Real.log 3 * (m - n) : ℝ) <
        ((B + ε : ℝ) : EReal) :=
    Filter.eventually_all.2 fun i ↦ Filter.eventually_lt_of_limsup_lt
      ((hS i).trans_lt (EReal.coe_lt_coe_iff.2 (by linarith)))
  refine ⟨(d : ℝ) ^ (p / 2 - 1) * (d * kappa d p), by positivity, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (n + 2)] with m hm hnm
  have ht : (0 : ℝ) < ((m - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < m - n)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ENNReal.ofReal_le_ofReal ((lirange_gradSum_le M hp hnm ξ ω).trans ?_)
  have hSi : ∀ i : Fin d, cellMoment M n ξ (Pi.single i 1) p m 1 ω ≤
      kappa d p * Real.exp ((B + ε) * (Real.log 3 * ((m : ℝ) - n))) := fun i ↦ by
    have h1 : rotStructure M n ξ (Pi.single i 1) p m 1 ω ≤
        Real.exp ((B + ε) * (Real.log 3 * ((m : ℝ) - n))) :=
      lirange_le_exp_of_div_lt (by push_cast at ht; positivity) (hm i)
    have h2 : cellMoment M n ξ (Pi.single i 1) p m 1 ω =
        kappa d p * rotStructure M n ξ (Pi.single i 1) p m 1 ω := by
      simp only [rotStructure, normalization, bkrem_vecNorm_single, Real.one_rpow, mul_one]
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 hκ.le
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hSi i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [lirange_zpow_rpow]
  calc _ ≤ Real.exp (-p * ((m - n : ℤ) : ℝ) * Real.log 3) * ((d : ℝ) ^ (p / 2 - 1) *
        (d * kappa d p * Real.exp ((B + ε) * (Real.log 3 * ((m : ℝ) - n))))) := by
        gcongr
        rwa [mul_assoc]
    _ = _ := by
        have : Real.exp (-(p - B - ε) * ((m - n : ℤ) : ℝ) * Real.log 3) =
            Real.exp (-p * ((m - n : ℤ) : ℝ) * Real.log 3) *
              Real.exp ((B + ε) * (Real.log 3 * ((m : ℝ) - n))) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring
        rw [this]
        ring

end LagrangianIntermittency
