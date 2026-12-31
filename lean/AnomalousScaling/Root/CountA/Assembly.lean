module

public import AnomalousScaling.Prelim.Defs.Paths
import Mathlib.Tactic.Linarith

/-!
# Assembly of the count transfer

The combinatorial step of `l.root.count`(a), `sections/07-root.tex:397–405`.
The count is taken over all starting scales, with a common finite set of marked scales.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal

namespace AnomalousScaling.Root

private theorem countA_card_split (p : ℤ → Prop) [DecidablePred p]
    (l c u : ℤ) :
    ((Finset.Icc l u).filter p).card ≤ ((Finset.Icc l c).filter p).card +
      ((Finset.Icc (c + 1) u).filter p).card := by
  calc
    _ ≤ (((Finset.Icc l c).filter p) ∪ ((Finset.Icc (c + 1) u).filter p)).card :=
      Finset.card_le_card fun i hi ↦ by
        obtain ⟨hi, hp⟩ := Finset.mem_filter.1 hi
        have ⟨hl, hu⟩ := Finset.mem_Icc.1 hi
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Icc]
        by_cases hic : i ≤ c
        · exact Or.inl ⟨⟨hl, hic⟩, hp⟩
        · exact Or.inr ⟨⟨by omega, hu⟩, hp⟩
    _ ≤ _ := Finset.card_union_le ..

/-- Split the parent excess into the count outside the child's region, a band budget,
and the child excess after deducting the allowance for the full band. The lower
transfer may fail at a finite set of scales shared by all paths. -/
theorem badScaleCount_le_of_band_and_transfer {d : ℕ} [NeZero d] (ν : ℝ)
    (σbar : ℤ → ℝ) (T : Finset ℤ) (R : Mat d) (ω : ℤ → ShellField d)
    {l₀ l₁ c₀ : ℤ} (hscale : l₁ ≤ l₀) {Z₀ Z₁ : Set (Vec d)}
    {δ K : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) (ε₀ ε₁ : ℤ → ℝ) (J : Finset ℤ)
    (hband : ∀ z ∈ Z₀, letI := Classical.decPred (fun i ↦ ε₀ i < pathError ν σbar T R ω z i c₀)
      (((Finset.Icc (l₁ + 1) l₀).filter
        (fun i ↦ ε₀ i < pathError ν σbar T R ω z i c₀)).card : ℝ) ≤ K)
    (htransfer : ∀ z ∈ Z₀ ∩ Z₁, ∀ i ≤ l₁, ε₀ i < pathError ν σbar T R ω z i c₀ →
      ε₁ i < pathError ν σbar T R ω z i l₀ ∨ i ∈ J) :
    badScaleCount ν σbar T R ω l₀ c₀ Z₀ δ ε₀ ≤
      ENNReal.ofReal (K + J.card) +
        badScaleCount ν σbar T R ω l₁ c₀ (Z₀ \ Z₁) δ ε₀ +
        (badScaleCount ν σbar T R ω l₁ l₀ Z₁ δ ε₁ -
          ENNReal.ofReal (δ * ((l₀ : ℝ) - l₁))) := by
  classical
  let X := badScaleCount ν σbar T R ω l₁ l₀ Z₁ δ ε₁
  let F := badScaleCount ν σbar T R ω l₁ c₀ (Z₀ \ Z₁) δ ε₀
  let D := ENNReal.ofReal (δ * ((l₀ : ℝ) - l₁))
  change badScaleCount ν σbar T R ω l₀ c₀ Z₀ δ ε₀ ≤
    ENNReal.ofReal (K + J.card) + F + (X - D)
  by_cases hX : X = ∞
  · rw [hX, ENNReal.top_sub (by simp [D]), add_top]
    exact le_top
  by_cases hF : F = ∞
  · rw [hF, add_top, top_add]
    exact le_top
  have hd : 0 ≤ δ * ((l₀ : ℝ) - l₁) :=
    mul_nonneg hδ (sub_nonneg.2 (by exact_mod_cast hscale))
  have hKJ : 0 ≤ K + J.card := add_nonneg hK (Nat.cast_nonneg _)
  rw [← ENNReal.ofReal_toReal hF, ← ENNReal.ofReal_toReal hX,
    ← ENNReal.ofReal_sub _ hd, ← ENNReal.ofReal_add hKJ ENNReal.toReal_nonneg]
  have hmax : ENNReal.ofReal (max (X.toReal - δ * ((l₀ : ℝ) - l₁)) 0) =
      ENNReal.ofReal (X.toReal - δ * ((l₀ : ℝ) - l₁)) := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
  rw [← hmax, ← ENNReal.ofReal_add (add_nonneg hKJ ENNReal.toReal_nonneg) (le_max_right _ 0)]
  unfold badScaleCount
  refine iSup_le fun l ↦ iSup_le fun hl ↦ iSup_le fun n ↦ iSup_le fun hz ↦ ?_
  let z : Vec d := (3 : ℝ) ^ (l - 1) • fun i ↦ (n i : ℝ)
  let p : ℤ → Prop := fun i ↦ ε₀ i < pathError ν σbar T R ω z i c₀
  let r : ℤ → Prop := fun i ↦ ε₁ i < pathError ν σbar T R ω z i l₀
  have hband' : (((Finset.Icc (l₁ + 1) l₀).filter p).card : ℝ) ≤ K := hband z hz
  have hsplit : (((Finset.Icc l l₀).filter p).card : ℝ) ≤
      (((Finset.Icc l l₁).filter p).card : ℝ) + (((Finset.Icc (l₁ + 1) l₀).filter p).card : ℝ) := by
    exact_mod_cast countA_card_split p l l₁ l₀
  apply ENNReal.ofReal_le_ofReal
  change (((Finset.Icc l l₀).filter p).card : ℝ) - δ * ((l₀ : ℝ) - l + 1) ≤
    K + J.card + F.toReal + max (X.toReal - δ * ((l₀ : ℝ) - l₁)) 0
  by_cases hlow : l ≤ l₁
  · have hallow : δ * ((l₀ : ℝ) - l + 1) =
        δ * ((l₁ : ℝ) - l + 1) + δ * ((l₀ : ℝ) - l₁) := by ring
    rw [hallow]
    by_cases hnear : z ∈ Z₁
    · have hsub : (Finset.Icc l l₁).filter p ⊆ ((Finset.Icc l l₁).filter r) ∪ J := by
        intro i hi
        obtain ⟨hi, hp⟩ := Finset.mem_filter.1 hi
        rcases htransfer z ⟨hz, hnear⟩ i (Finset.mem_Icc.1 hi).2 hp with hr | hJ
        · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hi, hr⟩)
        · exact Finset.mem_union_right _ hJ
      have hcards : (((Finset.Icc l l₁).filter p).card : ℝ) ≤
          (((Finset.Icc l l₁).filter r).card : ℝ) + J.card := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le ..)
      have hchild : (((Finset.Icc l l₁).filter r).card : ℝ) - δ * ((l₁ : ℝ) - l + 1)
          ≤ X.toReal := by
        apply (ENNReal.ofReal_le_iff_le_toReal hX).1
        unfold X badScaleCount
        exact le_iSup_of_le l
          (le_iSup_of_le hlow (le_iSup_of_le n (le_iSup_of_le hnear le_rfl)))
      linarith only [hsplit, hband', hcards, hchild, ENNReal.toReal_nonneg (a := F),
        le_max_left (X.toReal - δ * ((l₀ : ℝ) - l₁)) 0]
    · have hfar : (((Finset.Icc l l₁).filter p).card : ℝ) - δ * ((l₁ : ℝ) - l + 1)
          ≤ F.toReal := by
        apply (ENNReal.ofReal_le_iff_le_toReal hF).1
        unfold F badScaleCount
        have hmem : z ∈ Z₀ \ Z₁ := ⟨hz, hnear⟩
        exact le_iSup_of_le l
          (le_iSup_of_le hlow (le_iSup_of_le n (le_iSup_of_le hmem le_rfl)))
      linarith only [hsplit, hband', hfar, hd, Nat.cast_nonneg (α := ℝ) J.card,
        le_max_right (X.toReal - δ * ((l₀ : ℝ) - l₁)) 0]
  · have hempty : Finset.Icc l l₁ = ∅ := Finset.Icc_eq_empty hlow
    rw [hempty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_add] at hsplit
    have hlen : 0 ≤ (l₀ : ℝ) - l + 1 := by
      have hle : (l : ℝ) ≤ l₀ := by exact_mod_cast hl
      linarith only [hle]
    linarith only [hsplit, hband', mul_nonneg hδ hlen, Nat.cast_nonneg (α := ℝ) J.card,
      ENNReal.toReal_nonneg (a := F), le_max_right (X.toReal - δ * ((l₀ : ℝ) - l₁)) 0]

end AnomalousScaling.Root
