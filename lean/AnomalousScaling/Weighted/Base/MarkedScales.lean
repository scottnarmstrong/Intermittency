module

public import AnomalousScaling.Weighted.BaseEvent.MinScale

/-!
# Exceptional scales at the bottom of the tree

AZ Lemma `l.wt.base`, Step 4 (08:367). On a chain topped by the window,
mark the exceptional local events, the rows above the depth cut, the
bottom rows needed for the iteration step, and the top row.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support

namespace AnomalousScaling.Weighted

variable {d : ℕ}

/-- The exceptional rows of a bottom-window chain and their cardinality budget. -/
theorem exists_baseMarkedScales (M : ABKModel d) {l i₀ : ℤ} (hi₀ : i₀ < l)
    {δ : ℝ} (hδ : 0 ≤ δ) {η : Cutoff.CutoffSample d} {Z : ℕ}
    (hZ : BaseScalesGood M l δ η Z) {v : Fin d → ℤ}
    (hv : v ∈ latticeCubeSet d (i₀ - 1) l) (depth k : ℕ) :
    ∃ B : Finset ℤ, B ⊆ Finset.Icc i₀ l ∧
      (B.card : ℝ) ≤ δ * ((l : ℝ) - i₀ + 1) + depth + k + Z + 1 ∧
      ∀ i ∈ Finset.Icc i₀ l, i ∉ B →
        i₀ + (k : ℤ) ≤ i ∧ i < l ∧ i ≤ l - (depth : ℤ) ∧
          η ∈ baseLocalGood M l δ i (triadicLatticePoint (i₀ - 1) v) := by
  classical
  let I := Finset.Icc i₀ l
  have hq : (I.card : ℝ) = (l : ℝ) - i₀ + 1 := by
    rw [Int.card_Icc, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring
  have hq₀ : 0 ≤ (l : ℝ) - i₀ + 1 := hq ▸ Nat.cast_nonneg I.card
  by_cases hshort : l - (Z : ℤ) < i₀
  · refine ⟨I, Finset.Subset.rfl, ?_, fun i hi hiB ↦ (hiB hi).elim⟩
    have hz : l - i₀ + 1 ≤ (Z : ℤ) := by omega
    have hz' : (l : ℝ) - i₀ + 1 ≤ Z := by exact_mod_cast hz
    rw [hq]
    linarith only [hz', mul_nonneg hδ hq₀, Nat.cast_nonneg (α := ℝ) depth,
      Nat.cast_nonneg (α := ℝ) k]
  have hiZ : i₀ ≤ l - (Z : ℤ) := le_of_not_gt hshort
  let localBad := I.filter fun i ↦ η ∉ baseLocalGood M l δ i (triadicLatticePoint (i₀ - 1) v)
  let above := Finset.Ioc (l - (depth : ℤ)) l
  let below := Finset.Ico i₀ (i₀ + (k : ℤ))
  let B := I ∩ (localBad ∪ above ∪ below ∪ {l})
  refine ⟨B, Finset.inter_subset_left, ?_, ?_⟩
  · have hlocal : (localBad.card : ℝ) ≤ δ * ((l : ℝ) - i₀ + 1) := by
      have h := hZ.2 i₀ hiZ v hv
      have e : (localBad.card : ℝ) =
          ∑ i ∈ I, (baseLocalGood M l δ i (triadicLatticePoint (i₀ - 1) v))ᶜ.indicator
            (fun _ ↦ (1 : ℝ)) η := by
        unfold localBad
        rw [← Finset.sum_boole]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [Set.indicator, Set.mem_compl_iff]
      exact e.trans_le h
    have habove : above.card = depth := by
      rw [Int.card_Ioc]
      have : l - (l - (depth : ℤ)) = depth := by omega
      rw [this, Int.toNat_natCast]
    have hbelow : below.card = k := by
      rw [Int.card_Ico]
      have : i₀ + (k : ℤ) - i₀ = k := by omega
      rw [this, Int.toNat_natCast]
    have hcard : B.card ≤ localBad.card + depth + k + 1 := by
      have hsub : B ⊆ localBad ∪ above ∪ below ∪ {l} := Finset.inter_subset_right
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
      have h2 := Finset.card_union_le (localBad ∪ above) below
      have h3 := Finset.card_union_le localBad above
      simp only [Finset.card_singleton] at h1
      omega
    have hcard' : (B.card : ℝ) ≤ localBad.card + depth + k + 1 := by exact_mod_cast hcard
    linarith only [hcard', hlocal, Nat.cast_nonneg (α := ℝ) Z]
  · intro i hi hB
    have hm : i ∉ localBad ∪ above ∪ below ∪ {l} :=
      fun h ↦ hB (Finset.mem_inter.2 ⟨hi, h⟩)
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hm
    have hi' := Finset.mem_Icc.1 hi
    have hbelow : ¬ (i₀ ≤ i ∧ i < i₀ + (k : ℤ)) :=
      fun h ↦ hm.1.2 (Finset.mem_Ico.2 h)
    have habove : ¬ (l - (depth : ℤ) < i ∧ i ≤ l) :=
      fun h ↦ hm.1.1.2 (Finset.mem_Ioc.2 h)
    exact ⟨by omega, lt_of_le_of_ne hi'.2 hm.2, by omega,
      not_not.mp fun h ↦ hm.1.1.1 (Finset.mem_filter.2 ⟨hi, h⟩)⟩

end AnomalousScaling.Weighted
