module

public import QuenchedIntermittency.Separation.Background.Errors.Defs
import IntermittentField.Dissipation.Moments.Osc.Weights
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval

/-!
# The local lemma weights for Lemma 10.1

The factors from scales below `n` contribute a bounded cost even when the lower
cutoff tends to minus infinity. The scales from `n` through `m + D_*` contribute
a cost linear in `m - n + 1`.
-/

public section

open scoped BigOperators

namespace QuenchedIntermittency.Separation

noncomputable section

/-- The weight `w_i = 3^{-s(n-i)_+/2}` from the proof of Lemma 10.1. -/
@[expose] def qibWeight (n i : ℤ) : ℝ :=
  (3 : ℝ) ^ (-(qibS * max ((n : ℝ) - i) 0 / 2))

/-- The asymmetric local lemma uses `w_i / 8`, with `0 < w_i ≤ 1`. -/
theorem qibWeight_bounds (n i : ℤ) : 0 < qibWeight n i ∧ qibWeight n i ≤ 1 := by
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, ?_⟩
  apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
  exact neg_nonpos.mpr (div_nonneg (mul_nonneg (by norm_num [qibS]) (le_max_right _ _)) (by norm_num))

private theorem qibWeight_sum_le {lo n m D : ℤ} (hnm : n ≤ m) (hD : 0 ≤ D) :
    (∑ i ∈ Finset.Icc lo (m + D), qibWeight n i) ≤
      ((D : ℝ) + 1 + (1 - Real.exp (-(Real.log 3 * qibS / 2)))⁻¹) * ((m : ℝ) - n + 1) := by
  let a := Real.log 3 * qibS / 2
  have ha : 0 < a := div_pos (mul_pos (Real.log_pos (by norm_num)) (by norm_num [qibS])) (by norm_num)
  let K := (1 - Real.exp (-a))⁻¹
  have hK : 0 ≤ K := inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le)))
  let I := Finset.Icc lo (m + D)
  let J := I.filter fun i ↦ ¬ n ≤ i
  have ht (i : ℤ) (hi : i ∈ J) : qibWeight n i = Real.exp (-a * ((n - i : ℤ) : ℝ)) := by
    have hni : (i : ℝ) ≤ n := by exact_mod_cast (not_le.mp (Finset.mem_filter.mp hi).2).le
    rw [qibWeight, max_eq_left (sub_nonneg.mpr hni), Real.rpow_def_of_pos (by norm_num)]
    push_cast
    dsimp [a]
    congr 1
    ring
  have htail : (∑ i ∈ J, qibWeight n i) ≤ K := by
    let f : ℤ → ℤ := fun i ↦ n - i
    have hsub : J.image f ⊆ Finset.Icc 0 (n - lo) := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hiI, hin⟩ := Finset.mem_filter.mp hi
      have hlo := (Finset.mem_Icc.mp hiI).1
      exact Finset.mem_Icc.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩
    rw [Finset.sum_congr rfl ht]
    change (∑ i ∈ J, Real.exp (-a * (f i : ℝ))) ≤ K
    have hinj : Set.InjOn f J := fun x _ y _ h ↦ by dsimp [f] at h; omega
    rw [← Finset.sum_image (f := fun j : ℤ ↦ Real.exp (-a * (j : ℝ))) (g := f) hinj]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ (Real.exp_pos _).le)).trans
      (by simpa only [sub_zero] using IntermittentField.osc_sum_decay_le ha 0 (n - lo))
  have hhead : (∑ i ∈ I.filter (fun i ↦ n ≤ i), qibWeight n i) ≤ (m : ℝ) + D - n + 1 := by
    have hsub : I.filter (fun i ↦ n ≤ i) ⊆ Finset.Icc n (m + D) := by
      intro i hi
      obtain ⟨hiI, hni⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_Icc.mpr ⟨hni, (Finset.mem_Icc.mp hiI).2⟩
    calc
      _ ≤ ∑ i ∈ Finset.Icc n (m + D), qibWeight n i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ ↦ (qibWeight_bounds n i).1.le)
      _ ≤ ∑ _i ∈ Finset.Icc n (m + D), (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ (qibWeight_bounds n i).2
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hc : ((Finset.Icc n (m + D)).card : ℝ) = (m : ℝ) + D + 1 - n := by
          exact_mod_cast (Int.card_Icc_of_le (a := n) (b := m + D) (by omega))
        linarith only [hc]
  change (∑ i ∈ I, qibWeight n i) ≤ ((D : ℝ) + 1 + K) * ((m : ℝ) - n + 1)
  rw [← Finset.sum_filter_add_sum_filter_not I (fun i ↦ n ≤ i)]
  have hs := add_le_add hhead htail
  have hD' : (0 : ℝ) ≤ D := by exact_mod_cast hD
  have hmn : (0 : ℝ) ≤ (m : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast hnm)
  nlinarith only [hs, mul_nonneg (add_nonneg hD' hK) hmn]

/-- Every finite truncation of the local lemma product has the same exponential lower bound. -/
theorem qibackB_weightProduct (D : ℤ) (hD : 0 ≤ D) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ lo n m : ℤ, n ≤ m →
      Real.exp (-B * ((m : ℝ) - n + 1)) ≤
        ∏ i ∈ Finset.Icc lo (m + D), (1 - qibWeight n i / 8) := by
  let K := (1 - Real.exp (-(Real.log 3 * qibS / 2)))⁻¹
  have hK : 0 ≤ K := by
    exact inv_nonneg.mpr (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
      have hlog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)
      exact neg_nonpos.mpr (div_nonneg (mul_nonneg hlog (by norm_num [qibS])) (by norm_num)))))
  have hD' : (0 : ℝ) ≤ D := by exact_mod_cast hD
  refine ⟨(D : ℝ) + 1 + K, by linarith only [hK, hD'], fun lo n m hnm ↦ ?_⟩
  calc
    _ ≤ Real.exp (-(∑ i ∈ Finset.Icc lo (m + D), qibWeight n i)) :=
      Real.exp_le_exp.mpr (by linarith only [qibWeight_sum_le (lo := lo) hnm hD])
    _ = ∏ i ∈ Finset.Icc lo (m + D), Real.exp (-qibWeight n i) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun i _ ↦ (Real.exp_pos (-qibWeight n i)).le)
      intro i _
      obtain ⟨hw, hw1⟩ := qibWeight_bounds n i
      have hx : 0 < 1 - qibWeight n i / 8 := by linarith only [hw1]
      apply (Real.le_log_iff_exp_le hx).mp
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hx)
      rw [le_sub_iff_add_le', ← le_sub_iff_add_le, inv_eq_one_div, div_le_iff₀ hx]
      nlinarith only [hw, hw1, mul_nonneg hw.le (sub_nonneg.mpr hw1)]

end

end QuenchedIntermittency.Separation
