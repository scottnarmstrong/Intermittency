module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Backward chain weights

A row can charge a bad scale at any of the four offsets 0, 2, k, k + 2.
Cumulative charges bound the weights in the downward induction.
-/

public section

open scoped BigOperators

namespace IntermittentField

open Classical in
private theorem chainPath_count_le (bad : ℤ → Prop) {j J i s H : ℤ}
    (hi : i ≤ J + 1) (hs : 0 ≤ s) (hsH : s ≤ H) :
    ((Finset.Ico j i).filter (fun l ↦ bad (l + s))).card ≤
      ((Finset.Icc j (J + H)).filter bad).card := by
  let shift : ℤ ↪ ℤ := ⟨(· + s), fun _ _ h ↦ add_right_cancel h⟩
  rw [← Finset.card_map shift]
  apply Finset.card_le_card
  intro l hl
  obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hl
  obtain ⟨hb, hbad⟩ := Finset.mem_filter.mp hb
  obtain ⟨hjb, hbi⟩ := Finset.mem_Ico.mp hb
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨by change j ≤ b + s; omega, by change b + s ≤ J + H; omega⟩, hbad⟩

open Classical in
private theorem chainPath_count_step (bad : ℤ → Prop) {j i t s : ℤ} (hji : j ≤ i) (hit : i < t) :
    ((Finset.Ico j i).filter (fun l ↦ bad (l + s))).card +
      (if bad (i + s) then 1 else 0) ≤
    ((Finset.Ico j t).filter (fun l ↦ bad (l + s))).card := by
  have hsub : (Finset.Ico j i).filter (fun l ↦ bad (l + s)) ⊆
      (Finset.Ico j t).filter (fun l ↦ bad (l + s)) := by
    intro l hl
    obtain ⟨hl, hbad⟩ := Finset.mem_filter.mp hl
    obtain ⟨hjl, hli⟩ := Finset.mem_Ico.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hjl, hli.trans hit⟩, hbad⟩
  split_ifs with hbad
  · rw [← Finset.card_insert_of_notMem
      (s := (Finset.Ico j i).filter (fun l ↦ bad (l + s))) (a := i) (by simp)]
    exact Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hji, hit⟩, hbad⟩, hsub⟩)
  · simpa only [add_zero] using Finset.card_le_card hsub

open Classical in
/-- Iterate a nonnegative recursion with jumps of at most k + 2, charging rows
that touch a bad scale at one of the four offsets. -/
theorem chainPath_iterate {k j J : ℤ} (hk : 0 ≤ k) (hj : j ≤ J) (bad : ℤ → Prop)
    {K T : ℝ} (hK : 1 ≤ K) (hT : 0 ≤ T) (Z f : ℤ → ℝ) (hZ : ∀ i, 0 ≤ Z i)
    (hf : ∀ i, 0 ≤ f i) (htop : ∀ i, J < i → i ≤ J + (k + 2) → Z i ≤ T)
    (hstep : ∀ i, j ≤ i → i ≤ J → ∃ t, i + 2 ≤ t ∧ t ≤ i + (k + 2) ∧
      Z i ≤ f i + (if bad i ∨ bad (i + 2) ∨ bad (i + k) ∨ bad (i + (k + 2))
        then K else 1 / 4) * Z t) :
    let H : ℤ := k + 2
    let N (i : ℤ) := ((Finset.Icc j (i + H)).filter bad).card
    Z j ≤ ∑ i ∈ Finset.Icc j J, (4 : ℝ) ^ (-((i - j : ℤ) : ℝ) / (H : ℝ)) *
      (4 * K) ^ (4 * N i) * f i +
      (4 : ℝ) ^ (-((J + 1 - j : ℤ) : ℝ) / (H : ℝ)) * (4 * K) ^ (4 * N J) * T := by
  intro H N
  let b (s i : ℤ) := ((Finset.Ico j i).filter (fun l ↦ bad (l + s))).card
  let B (i : ℤ) := b 0 i + b 2 i + b k i + b H i
  let D (i : ℤ) : ℝ := -((i - j : ℤ) : ℝ) / (H : ℝ)
  let W (i : ℤ) : ℝ := (4 : ℝ) ^ D i * (4 * K) ^ B i
  let A (i : ℤ) : ℝ := if bad i ∨ bad (i + 2) ∨ bad (i + k) ∨ bad (i + H)
    then K else 1 / 4
  have hH' : 0 ≤ H := by dsimp [H]; omega
  have hH : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by dsimp [H]; omega)
  have hbase : 1 ≤ 4 * K := by linarith only [hK]
  have hW (i : ℤ) : 0 ≤ W i :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) (pow_nonneg (zero_le_one.trans hbase) _)
  have hcoef (i t : ℤ) (hji : j ≤ i) (hit : i < t) (ht : t ≤ i + H) :
      W i * A i ≤ W t := by
    have hexp : D i - 1 ≤ D t := by
      have ht' : (t : ℝ) ≤ i + H := by exact_mod_cast ht
      dsimp [D]
      push_cast
      rw [div_sub_one (ne_of_gt hH), div_le_div_iff_of_pos_right hH]
      linarith only [ht']
    have hdecay : (4 : ℝ) ^ D i * (1 / 4) ≤ 4 ^ D t := by
      calc
        _ = 4 ^ (D i - 1) := by
          rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 4), Real.rpow_one]
          simp only [div_eq_mul_inv, one_mul]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hb (s : ℤ) : b s i + (if bad (i + s) then 1 else 0) ≤ b s t :=
      chainPath_count_step bad hji hit
    have hmono (s : ℤ) : b s i ≤ b s t := (Nat.le_add_right ..).trans (hb s)
    have hstrict (s : ℤ) (hs : bad (i + s)) : b s i + 1 ≤ b s t := by
      simpa only [ite_eq_left hs] using hb s
    by_cases hbad : bad i ∨ bad (i + 2) ∨ bad (i + k) ∨ bad (i + H)
    · have hB : B i + 1 ≤ B t := by
        have h₀ := hmono 0
        have h₂ := hmono 2
        have hk' := hmono k
        have hH'' := hmono H
        dsimp only [B]
        rcases hbad with h | h | h | h
        · have hs := hstrict 0 (by simpa only [add_zero] using h)
          omega
        · have hs := hstrict 2 h
          omega
        · have hs := hstrict k h
          omega
        · have hs := hstrict H h
          omega
      have hp := pow_le_pow_right₀ hbase hB
      simp only [A, ite_eq_left hbad, W]
      calc
        _ = ((4 : ℝ) ^ D i * (1 / 4)) * (4 * K) ^ (B i + 1) := by rw [pow_succ]; ring
        _ ≤ _ := mul_le_mul hdecay hp (pow_nonneg (zero_le_one.trans hbase) _)
          (Real.rpow_nonneg (by norm_num) _)
    · have hB : B i ≤ B t := add_le_add (add_le_add (add_le_add (hmono 0) (hmono 2))
        (hmono k)) (hmono H)
      simp only [A, ite_eq_right hbad, W]
      rw [mul_right_comm]
      exact mul_le_mul hdecay (pow_le_pow_right₀ hbase hB)
        (pow_nonneg (zero_le_one.trans hbase) _) (Real.rpow_nonneg (by norm_num) _)
  have hnonneg (i : ℤ) : 0 ≤ W i * f i := mul_nonneg (hW i) (hf i)
  have hbound (a : ℕ) (i : ℤ) (ha : (J + 1 - i).toNat = a) (hji : j ≤ i) (hi : i ≤ J + H) :
      W (min i (J + 1)) * Z i ≤
        (∑ l ∈ Finset.Icc i J, W l * f l) + W (J + 1) * T := by
    induction a using Nat.strong_induction_on generalizing i with
    | h a ih =>
      by_cases hitop : J < i
      · rw [min_eq_right (by omega : J + 1 ≤ i), Finset.Icc_eq_empty (not_le.mpr hitop),
          Finset.sum_empty, zero_add]
        exact mul_le_mul_of_nonneg_left (htop i hitop hi) (hW _)
      · have hiJ : i ≤ J := le_of_not_gt hitop
        obtain ⟨t, hlt, htu, hrec⟩ := hstep i hji hiJ
        have htJ : t ≤ J + H := by omega
        have ht := ih (J + 1 - t).toNat (by omega) t rfl (by omega) htJ
        have hcoeff := hcoef i (min t (J + 1)) hji (by omega) (by omega)
        have hsum : (∑ l ∈ Finset.Icc t J, W l * f l) ≤
            ∑ l ∈ (Finset.Icc i J).erase i, W l * f l := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) (fun l _ _ ↦ hnonneg l)
          have hmem := Finset.mem_Icc.mp hl
          exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hmem.2⟩⟩
        rw [min_eq_left (show i ≤ J + 1 by omega)]
        calc
          _ ≤ W i * (f i + A i * Z t) := mul_le_mul_of_nonneg_left hrec (hW i)
          _ = W i * f i + (W i * A i) * Z t := by ring
          _ ≤ W i * f i + (∑ l ∈ (Finset.Icc i J).erase i, W l * f l) + W (J + 1) * T := by
            have hh := (mul_le_mul_of_nonneg_right hcoeff (hZ t)).trans ht
            linarith only [hh, hsum]
          _ = _ := by
            rw [add_comm (W i * f i), Finset.sum_erase_add _ _ (Finset.mem_Icc.mpr ⟨le_rfl, hiJ⟩)]
  have hWj : W j = 1 := by simp [W, D, B, b]
  have hweight (i l : ℤ) (hil : i ≤ l + 1) : B i ≤ 4 * N l := by
    have hcount (s : ℤ) (hs : 0 ≤ s) (hsH : s ≤ H) : b s i ≤ N l :=
      chainPath_count_le bad hil hs hsH
    have h1 := hcount 0 le_rfl hH'
    have h2 := hcount 2 (by omega) (show 2 ≤ H by dsimp [H]; omega)
    have h3 := hcount k hk (show k ≤ H by dsimp [H]; omega)
    have h4 := hcount H hH' le_rfl
    dsimp only [B]
    omega
  have hh := hbound _ j rfl le_rfl (by omega)
  rw [min_eq_left (show j ≤ J + 1 by omega), hWj, one_mul] at hh
  refine hh.trans (add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) ?_)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (hweight i i (by omega)))
        (Real.rpow_nonneg (by norm_num) _)) (hf i)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (hweight (J + 1) J le_rfl))
        (Real.rpow_nonneg (by norm_num) _)) hT

end IntermittentField
