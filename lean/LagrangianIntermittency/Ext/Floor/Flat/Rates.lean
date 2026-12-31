module

public import Mathlib.Data.Set.Card
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

/-! # Counting the surviving scales in Proposition 9.1

The two quarter-count events leave at least half the separated scales
available for contraction. The shared calibration converts their number
into depth in both the probability and oscillation bounds. -/

public section

namespace LagrangianIntermittency

/-- Two sets each occupying less than a quarter of the scales leave at least
half the scales outside their union. -/
theorem floorFlat_exists_good_scales {Ω : Type*} (I : Finset ℤ)
    (badN badX : ℤ → Set Ω) (ω : Ω)
    (hN : ({k | k ∈ I ∧ ω ∈ badN k}.ncard : ℝ) < (I.card : ℝ) / 4)
    (hX : ({k | k ∈ I ∧ ω ∈ badX k}.ncard : ℝ) < (I.card : ℝ) / 4) :
    ∃ G : Finset ℤ, G ⊆ I ∧ (∀ k ∈ G, ω ∉ badN k ∧ ω ∉ badX k) ∧
      (I.card : ℝ) ≤ 2 * G.card := by
  classical
  let BN := I.filter fun k ↦ ω ∈ badN k
  let BX := I.filter fun k ↦ ω ∈ badX k
  let G := I.filter fun k ↦ ω ∉ badN k ∧ ω ∉ badX k
  have hn : (BN.card : ℝ) < (I.card : ℝ) / 4 := by
    simpa only [BN, ← Set.ncard_coe_finset, Finset.coe_filter] using hN
  have hx : (BX.card : ℝ) < (I.card : ℝ) / 4 := by
    simpa only [BX, ← Set.ncard_coe_finset, Finset.coe_filter] using hX
  have hbad : I.filter (fun k ↦ ¬(ω ∉ badN k ∧ ω ∉ badX k)) = BN ∪ BX := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_union, BN, BX]
    tauto
  have hsum : G.card + (BN ∪ BX).card = I.card := by
    rw [← hbad]
    exact Finset.card_filter_add_card_filter_not _
  have hsum' : (G.card : ℝ) + ((BN ∪ BX).card : ℝ) = I.card := by exact_mod_cast hsum
  have hle : ((BN ∪ BX).card : ℝ) ≤ BN.card + BX.card := by
    exact_mod_cast Finset.card_union_le BN BX
  exact ⟨G, Finset.filter_subset _ _, fun k hk ↦ (Finset.mem_filter.mp hk).2,
    by linarith only [hsum', hle, hn, hx]⟩

/-- Contraction by (1-t) iterated at least (cN) times is bounded by the
exponential in Proposition 9.1. -/
theorem floorFlat_decay_le {t A : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) {s : ℕ} (hA : A ≤ s) :
    (1 - t) ^ s ≤ Real.exp (-(A * t)) := by
  have h := Real.add_one_le_exp (-t)
  calc
    _ ≤ Real.exp (-t) ^ s := pow_le_pow_left₀ (sub_nonneg.mpr ht1) (by linarith only [h]) _
    _ = Real.exp (-(s * t)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hA ht))

end LagrangianIntermittency
