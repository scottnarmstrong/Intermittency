module

public import LagrangianIntermittency.Ext.Floor.Neighbour.SineBasis
import Mathlib.Tactic.GCongr

/-! # The finite low-frequency sum in the one-shell estimate -/

public section

open Homogenization SpontaneousStochasticity.Cellpair

namespace QuenchedIntermittency

variable {d : ℕ}

/-- Positive multi-indices whose coordinates do not exceed the cutoff. -/
@[expose] noncomputable def qordFrequencyBox (N : ℕ) : Finset (CellpairSineIndex d) := by
  classical
  exact Finset.univ.image (fun i : Fin d → Fin N ↦
    (⟨fun a ↦ (i a).val + 1, fun _ ↦ Nat.succ_pos _⟩ : CellpairSineIndex d))

theorem qord_mem_frequencyBox {N : ℕ} {i : CellpairSineIndex d} :
    i ∈ qordFrequencyBox N ↔ ∀ a, i.val a ≤ N := by
  classical
  unfold qordFrequencyBox
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, _, rfl⟩ a
    exact (j a).isLt
  · intro h
    let j (a : Fin d) : Fin N := ⟨i.val a - 1, by have := i.prop a; have := h a; omega⟩
    refine ⟨j, Finset.mem_univ _, Subtype.ext (funext fun a ↦ ?_)⟩
    change i.val a - 1 + 1 = i.val a
    have := i.prop a
    omega

private theorem frequencyBox_card_le (N : ℕ) :
    (qordFrequencyBox (d := d) N).card ≤ N ^ d := by
  classical
  unfold qordFrequencyBox
  exact Finset.card_image_le.trans (by simp)

private noncomputable def freqSq (i : CellpairSineIndex d) : ℝ :=
  ∑ a, (i.val a : ℝ) ^ 2

private theorem frequencyBox_increment (m : ℕ) (hd : 2 ≤ d) :
    (∑ i ∈ qordFrequencyBox (d := d) (3 ^ (m + 1)), (freqSq i)⁻¹) ≤
      (∑ i ∈ qordFrequencyBox (d := d) (3 ^ m), (freqSq i)⁻¹) +
        (3 : ℝ) ^ d * ((3 : ℝ) ^ m) ^ (d - 2) := by
  classical
  let s := qordFrequencyBox (d := d) (3 ^ m)
  let t := qordFrequencyBox (d := d) (3 ^ (m + 1))
  have hst : s ⊆ t := fun i hi ↦ qord_mem_frequencyBox.2 fun a ↦
    ((qord_mem_frequencyBox.1 hi) a).trans (by rw [pow_succ]; omega)
  change (∑ i ∈ t, (freqSq i)⁻¹) ≤ (∑ i ∈ s, (freqSq i)⁻¹) + _
  rw [← Finset.sum_sdiff hst]
  rw [add_comm (∑ i ∈ t \ s, (freqSq i)⁻¹)]
  apply add_le_add_right
  have hp : (0 : ℝ) < 3 ^ m := by positivity
  calc
    _ ≤ ∑ _ ∈ t \ s, (((3 : ℝ) ^ m) ^ 2)⁻¹ := by
      apply Finset.sum_le_sum
      intro i hi
      have hn := (Finset.mem_sdiff.1 hi).2
      have ⟨a, ha⟩ : ∃ a : Fin d, 3 ^ m < i.val a := by
        simpa only [s, qord_mem_frequencyBox, not_forall, not_le] using hn
      have ha' : (3 : ℝ) ^ m ≤ (i.val a : ℝ) := by exact_mod_cast ha.le
      apply inv_anti₀ (sq_pos_of_pos hp)
      exact (pow_le_pow_left₀ hp.le ha' 2).trans
        (Finset.single_le_sum (f := fun a ↦ (i.val a : ℝ) ^ 2)
          (fun a _ ↦ sq_nonneg _) (Finset.mem_univ a))
    _ ≤ ((3 : ℝ) ^ (m + 1)) ^ d * (((3 : ℝ) ^ m) ^ 2)⁻¹ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 (sq_nonneg _))
      exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans (frequencyBox_card_le (d := d) (3 ^ (m + 1)))
    _ = _ := by
      rw [pow_succ' (3 : ℝ) m, mul_pow, mul_assoc]
      rw [show ((3 : ℝ) ^ m) ^ d = ((3 : ℝ) ^ m) ^ (d - 2) * ((3 : ℝ) ^ m) ^ 2 by
        rw [← pow_add]; congr 1; omega, mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hp.ne'), mul_one]

/-- At cutoff `3^m`, the sum of the reciprocal squared frequencies is at most
a dimension-dependent constant times `(m + 1) * (3^m)^(d - 2)`. -/
theorem qordFrequencySum (hd : 2 ≤ d) (m : ℕ) :
    (∑ i ∈ qordFrequencyBox (d := d) (3 ^ m),
      (∑ a, (i.val a : ℝ) ^ 2)⁻¹) ≤
      (3 : ℝ) ^ d * ((m : ℝ) + 1) * ((3 : ℝ) ^ m) ^ (d - 2) := by
  change (∑ i ∈ qordFrequencyBox (d := d) (3 ^ m), (freqSq i)⁻¹) ≤ _
  induction m with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_add, mul_one, one_pow]
    have hd' : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 (by omega)
    let a : Fin d := hd'.some
    calc
      _ ≤ ∑ _ ∈ qordFrequencyBox (d := d) 1, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← inv_one (G := ℝ)]
        apply inv_anti₀ zero_lt_one
        have h : (1 : ℝ) ≤ (i.val a : ℝ) := by exact_mod_cast i.prop a
        exact (by nlinarith only [h, sq_nonneg ((i.val a : ℝ) - 1)] :
          (1 : ℝ) ≤ (i.val a : ℝ) ^ 2).trans
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (i.val j : ℝ)) (Finset.mem_univ a))
      _ ≤ (1 : ℝ) := by
        simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one, one_pow] using
          frequencyBox_card_le (d := d) 1
      _ ≤ _ := one_le_pow₀ (by norm_num)
  | succ m ih =>
    refine (frequencyBox_increment m hd).trans ((add_le_add_left ih _).trans ?_)
    rw [Nat.cast_succ, show (3 : ℝ) ^ d * ((m : ℝ) + 1) * ((3 : ℝ) ^ m) ^ (d - 2) +
      (3 : ℝ) ^ d * ((3 : ℝ) ^ m) ^ (d - 2) =
      3 ^ d * ((m : ℝ) + 1 + 1) * ((3 : ℝ) ^ m) ^ (d - 2) by ring]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (by positivity)
    exact pow_le_pow_right₀ (show (1 : ℝ) ≤ 3 by norm_num) (Nat.le_succ m)

end QuenchedIntermittency
