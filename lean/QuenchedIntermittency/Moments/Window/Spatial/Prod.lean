module

public import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Proposition 5.4(b), Step 1: the product over the windows

The elementary `ℝ≥0∞` inequality behind `(e.mom.det)`: if each `A_β ≤ K F_β S^{p/2}` with `S = ∑_α R_α`, then the product
over the `r ≤ 2` windows is at most `C^p ∏ F_β ∑_α R_α^{rp/2}`.
-/

public section

open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- `∏_β A_β ≤ (2 k²)^p ∏_β F_β ∑_α R_α^{rp/2}` from `A_β ≤ k^p F_β (∑_α R_α)^{p/2}`, for `r = |ι| ≤ 2`, `p ≥ 1`, `k ≥ 1`. -/
theorem qiwinB2_prod_le_of_one_le {ι : Type*} [Fintype ι] [Nonempty ι] (hι : Fintype.card ι ≤ 2) {p : ℝ} (hp : 1 ≤ p)
    {k : ℝ} (hk : 1 ≤ k) {A F R : ι → ℝ≥0∞}
    (h : ∀ β, A β ≤ ENNReal.ofReal (k ^ p) * F β * (∑ α, R α) ^ (p / 2)) :
    ∏ β, A β ≤ ENNReal.ofReal ((2 * k ^ 2) ^ p) * (∏ β, F β) *
      ∑ α, R α ^ ((Fintype.card ι : ℝ) * p / 2) := by
  set r : ℕ := Fintype.card ι with hr
  have hr2' : (r : ℝ) ≤ 2 := by exact_mod_cast hι
  let q := (r : ℝ) * p / 2
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hqp : q ≤ p := by dsimp [q]; nlinarith only [mul_nonneg (sub_nonneg.mpr hr2') (zero_le_one.trans hp)]
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image Finset.univ R Finset.univ_nonempty
  have hsum : ∑ α, R α ≤ 2 * R i := by
    calc
      _ ≤ ∑ _α : ι, R i := Finset.sum_le_sum hmax
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        exact mul_le_mul' (by exact_mod_cast hι) le_rfl
  have hpow : (∑ α, R α) ^ q ≤ ENNReal.ofReal (2 ^ p) * ∑ α, R α ^ q := by
    refine (ENNReal.rpow_le_rpow hsum hq).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq, ← ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (zero_le_one.trans hp), ENNReal.ofReal_ofNat]
    exact mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) hqp)
      (Finset.single_le_sum (f := fun α ↦ R α ^ q) (fun _ _ ↦ zero_le) hi)
  calc ∏ β, A β ≤ ∏ β, (ENNReal.ofReal (k ^ p) * F β * (∑ α, R α) ^ (p / 2)) :=
        Finset.prod_le_prod fun β _ ↦ h β
    _ = ENNReal.ofReal (k ^ p) ^ r * (∏ β, F β) * ((∑ α, R α) ^ (p / 2)) ^ r := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
          Finset.card_univ]
    _ = ENNReal.ofReal (k ^ p) ^ r * (∏ β, F β) * (∑ α, R α) ^ ((r : ℝ) * p / 2) := by
        rw [← ENNReal.rpow_natCast ((∑ α, R α) ^ (p / 2)) r, ← ENNReal.rpow_mul]
        congr 2
        ring
    _ ≤ ENNReal.ofReal (k ^ p) ^ r * (∏ β, F β) *
          (ENNReal.ofReal (2 ^ p) * ∑ α, R α ^ ((r : ℝ) * p / 2)) := by gcongr
    _ ≤ ENNReal.ofReal ((2 * k ^ 2) ^ p) * (∏ β, F β) * ∑ α, R α ^ ((r : ℝ) * p / 2) := by
        have hk' : ENNReal.ofReal (k ^ p) ^ r ≤ ENNReal.ofReal ((k ^ 2) ^ p) := by
          rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow_of_exponent_le hk (show p * r ≤ 2 * p by
            nlinarith)).trans_eq ?_)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
          congr 1
        calc _ ≤ ENNReal.ofReal ((k ^ 2) ^ p) * (∏ β, F β) *
              (ENNReal.ofReal (2 ^ p) * ∑ α, R α ^ ((r : ℝ) * p / 2)) := by gcongr
          _ = ENNReal.ofReal ((k ^ 2) ^ p) * ENNReal.ofReal (2 ^ p) * (∏ β, F β) *
              ∑ α, R α ^ ((r : ℝ) * p / 2) := by ring
          _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow (by positivity) (by norm_num), mul_comm (k ^ 2)]

/-- `∏_β A_β ≤ (2 k²)^p ∏_β F_β ∑_α R_α^{rp/2}` from `A_β ≤ k^p F_β (∑_α R_α)^{p/2}`, for `r = |ι| ≤ 2`, `p ≥ 2`, `k ≥ 1`. -/
theorem qiwinB2_prod_le {ι : Type*} [Fintype ι] [Nonempty ι] (hι : Fintype.card ι ≤ 2) {p : ℝ} (hp : 2 ≤ p)
    {k : ℝ} (hk : 1 ≤ k) {A F R : ι → ℝ≥0∞}
    (h : ∀ β, A β ≤ ENNReal.ofReal (k ^ p) * F β * (∑ α, R α) ^ (p / 2)) :
    ∏ β, A β ≤ ENNReal.ofReal ((2 * k ^ 2) ^ p) * (∏ β, F β) *
      ∑ α, R α ^ ((Fintype.card ι : ℝ) * p / 2) :=
  qiwinB2_prod_le_of_one_le hι (one_le_two.trans hp) hk h

end QuenchedIntermittency.Moments
