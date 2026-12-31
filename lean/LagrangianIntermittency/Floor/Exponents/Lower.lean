module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Lower bounds for exponents defined by a `liminf` of `-log` (`sections/06-floor.tex:51-61`, `72-82`)

`lifloor_le_liminf`: if `log A_m ≤ -β(m-n) log 3 + E_m` eventually, with `E_m ≤ ε (m-n)` eventually for
every `ε > 0`, then `β ≤ liminf_m (-log A_m) ((m-n) log 3)⁻¹` in `EReal`. `lifloor_le_of_forall`
is the passage `δ ↓ δ_*`. -/

public section

open Filter

namespace LagrangianIntermittency

/-- The lower bound for a `liminf` of `-log A_m / ((m-n) log 3)` from an upper bound on `log A_m`. -/
theorem lifloor_le_liminf (n : ℤ) (A : ℤ → ENNReal) (E : ℤ → ℝ) {β : ℝ}
    (hA : ∀ᶠ m : ℤ in atTop, ENNReal.log (A m) ≤ ((-β * ((m - n : ℤ) : ℝ) * Real.log 3 + E m : ℝ) : EReal))
    (hE : ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℤ in atTop, E m ≤ ε * ((m - n : ℤ) : ℝ)) :
    (β : EReal) ≤ liminf (fun m : ℤ ↦ -ENNReal.log (A m) *
      ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨r, har, hrβ⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  have hrβ' : r < β := by exact_mod_cast hrβ
  refine har.trans_le (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [hA, hE ((β - r) * Real.log 3) (by positivity),
    eventually_gt_atTop n] with m h1 h2 h3
  have ht : (0 : ℝ) < ((m - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < m - n)
  have h4 : ((β * ((m - n : ℤ) : ℝ) * Real.log 3 - E m : ℝ) : EReal) ≤ -ENNReal.log (A m) := by
    have := EReal.neg_le_neg_iff.2 h1
    rw [← EReal.coe_neg] at this
    convert this using 2
    ring
  have hc : (0 : ℝ) ≤ (((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h4 (EReal.coe_nonneg.2 hc))
  rw [← EReal.coe_mul]
  refine EReal.coe_le_coe_iff.2 ?_
  rw [le_mul_inv_iff₀ (by positivity)]
  nlinarith

/-- `δ ↓ δ_*`: a bound `(1-δ) q ≤ z` for every `δ ∈ (δ_*, 1)` gives `(1-δ_*) q ≤ z`. -/
theorem lifloor_le_of_forall {z : EReal} {q δs : ℝ} (hq : 0 < q) (hδ : δs < 1)
    (h : ∀ δ : ℝ, δs < δ → δ < 1 → (((1 - δ) * q : ℝ) : EReal) ≤ z) :
    (((1 - δs) * q : ℝ) : EReal) ≤ z := by
  refine le_of_forall_lt fun a ha ↦ ?_
  obtain ⟨r, har, hrβ⟩ := EReal.lt_iff_exists_real_btwn.1 ha
  have hr : r < (1 - δs) * q := by exact_mod_cast hrβ
  have hlt : δs < min 1 (1 - r / q) := lt_min hδ (by
    have : r / q < 1 - δs := by rw [div_lt_iff₀ hq]; exact hr
    linarith)
  obtain ⟨δ, hδ1, hδ2⟩ := exists_between hlt
  have hδ3 := hδ2.trans_le (min_le_left _ _)
  have hδ4 := hδ2.trans_le (min_le_right _ _)
  refine har.trans_le ((EReal.coe_le_coe_iff.2 ?_).trans (h δ hδ1 hδ3))
  have : r / q < 1 - δ := by linarith
  rw [div_lt_iff₀ hq] at this
  exact this.le

/-- `log` of a quantity bounded by `K 3^a 3^b`, as a real number. -/
theorem lifloor_log_le {A : ENNReal} {K a b : ℝ} (hK : 0 < K)
    (hA : A ≤ ENNReal.ofReal (K * (3 : ℝ) ^ a * (3 : ℝ) ^ b)) :
    ENNReal.log A ≤ ((Real.log K + a * Real.log 3 + b * Real.log 3 : ℝ) : EReal) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hB : 0 < K * (3 : ℝ) ^ a * (3 : ℝ) ^ b := by positivity
  refine (ENNReal.log_le_log hA).trans (le_of_eq ?_)
  rw [ENNReal.log_ofReal_of_pos hB, Real.log_mul (by positivity) (by positivity),
    Real.log_mul hK.ne' (by positivity), Real.log_rpow h3, Real.log_rpow h3]

end LagrangianIntermittency
