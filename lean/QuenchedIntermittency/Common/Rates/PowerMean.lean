module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import Mathlib.Analysis.MeanInequalitiesPow

/-! # Monotonicity of power means over a cell average (`06-zero.tex`, Step 2)

`r ↦ (⨍ f^r)^{1/r}` is nondecreasing for `f ≥ 0` (Jensen for the uniform average over the finite index set of
`AnomalousScaling.cellAvg`); in the form used to compare a rate at `r` with the rate at `p ≥ r`:
`(⨍ f^r)^{p/r} ≤ ⨍ f^p`.  No finiteness is assumed: on an empty or infinite index set `cellAvg` is `0`. -/

public section

open AnomalousScaling

namespace QuenchedIntermittency.Common

/-- Jensen for `cellAvg`: `(⨍ f^r)^{p/r} ≤ ⨍ f^p` for `f ≥ 0` and `0 < r ≤ p`. -/
theorem qicommon_cellAvg_rpow_le {d : ℕ} (s : Set (Fin d → ℤ)) (f : s → ℝ) (hf : ∀ y, 0 ≤ f y)
    {r p : ℝ} (hr : 0 < r) (hrp : r ≤ p) :
    (cellAvg s fun y ↦ f y ^ r) ^ (p / r) ≤ cellAvg s fun y ↦ f y ^ p := by
  have hp : 0 < p / r := div_pos (hr.trans_le hrp) hr
  by_cases h0 : Nat.card s = 0
  · simp [cellAvg, h0, hp.ne']
  · have hfin : Finite s := (Nat.card_pos_iff.1 (Nat.pos_of_ne_zero h0)).2
    have := Fintype.ofFinite s
    have hn : (0 : ℝ) < Fintype.card s := by
      rw [← Nat.card_eq_fintype_card]; exact_mod_cast Nat.pos_of_ne_zero h0
    have key := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ (fun _ ↦ (Fintype.card s : ℝ)⁻¹)
      (fun y ↦ f y ^ r) (fun _ _ ↦ inv_nonneg.2 hn.le)
      (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hn.ne')
      (fun y _ ↦ Real.rpow_nonneg (hf y) _) ((one_le_div hr).2 hrp)
    have e : ∀ y, (f y ^ r) ^ (p / r) = f y ^ p := fun y ↦ by
      rw [← Real.rpow_mul (hf y)]; congr 1; field_simp
    simp only [e, ← div_eq_inv_mul, ← Finset.sum_div] at key
    unfold cellAvg
    rwa [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]


end QuenchedIntermittency.Common
