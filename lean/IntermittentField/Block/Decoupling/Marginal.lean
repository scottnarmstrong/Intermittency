module

public import IntermittentField.Block.Decoupling.Reindex
public import IntermittentField.Frozen.Defs.Design_HasMarginalConstant
public import AnomalousScaling.Frozen.Defs.cellAvg
import AnomalousScaling.Prelim.Pullback.Measurable

/-! # The marginal of a design on the cells of a slot

If a design has marginal constant `K` (`e.blocks.marginal`, `04:62`), a nonnegative function of the
slot-`j` cell, averaged over the ambient cells of a pair and the tuples of the design, is at most
`K` times its average over the cells of the pair at scale `n_j` (`03:90`).
-/

public section

open Homogenization AnomalousScaling AnomalousScaling.Proof
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The law of the slot `j` of a design is at most `K` times the uniform law of the cells. -/
theorem dc_fiber_le {r : ℕ} (D : Design d r) {K : ℝ} (hK : D.HasMarginalConstant K) (j : Fin r)
    [Fintype ((j : Fin r) → cellIndex d (D.slot j) D.ambient)]
    [Fintype (cellIndex d (D.slot j) D.ambient)]
    (h : cellIndex d (D.slot j) D.ambient → ℝ) (h0 : ∀ c, 0 ≤ h c) :
    ∑ Tq, (D.law Tq).toReal * h (Tq j) ≤
      K / Nat.card (cellIndex d (D.slot j) D.ambient) * ∑ c, h c := by
  classical
  have hsa := D.slot_le j
  have hC : (Nat.card (cellIndex d (D.slot j) D.ambient) : ℝ) =
      (3 : ℝ) ^ (((d : ℤ) * (D.ambient - D.slot j))) := by
    rw [nat_card_cellIndex hsa]
    have : ((d : ℤ) * (D.ambient - D.slot j)) = ((d * (D.ambient - D.slot j).toNat : ℕ) : ℤ) := by
      push_cast
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hsa)]
    rw [this, zpow_natCast]
    push_cast
    rfl
  rw [← Finset.sum_fiberwise Finset.univ (fun Tq ↦ Tq j)
    (fun Tq ↦ (D.law Tq).toReal * h (Tq j)), Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  have hfib : ∑ Tq ∈ Finset.univ.filter (fun Tq ↦ Tq j = c), (D.law Tq).toReal * h (Tq j) =
      (∑ Tq ∈ Finset.univ.filter (fun Tq ↦ Tq j = c), (D.law Tq).toReal) * h c := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun Tq hTq ↦ by rw [(Finset.mem_filter.1 hTq).2]
  rw [hfib]
  have hmeas : (∑ Tq ∈ Finset.univ.filter (fun Tq ↦ Tq j = c), (D.law Tq).toReal) ≤
      K * (3 : ℝ) ^ (-((d : ℤ) * (D.ambient - D.slot j))) := by
    rw [← ENNReal.toReal_sum (fun Tq _ ↦ D.law.apply_ne_top Tq)]
    have h1 := hK.2 j c
    rw [PMF.toOuterMeasure_apply, tsum_fintype] at h1
    have h2 : (∑ Tq, ({T | T j = c} : Set _).indicator D.law Tq) =
        ∑ Tq ∈ Finset.univ.filter (fun Tq ↦ Tq j = c), D.law Tq := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun Tq _ ↦ by simp [Set.indicator]
    rw [h2] at h1
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (by linarith [hK.1]) (by positivity)))
  rw [hC]
  have : K * (3 : ℝ) ^ (-((d : ℤ) * (D.ambient - D.slot j))) =
      K / (3 : ℝ) ^ (((d : ℤ) * (D.ambient - D.slot j))) := by
    rw [zpow_neg, div_eq_mul_inv]
  rw [this] at hmeas
  exact mul_le_mul_of_nonneg_right hmeas (h0 c)

/-- The marginal estimate on the cells of a pair: `⨍_x E_π g(cell_j(x, Q⃗)) ≤ K ⨍_y g(y)`. -/
theorem dc_marginal {r : ℕ} (D : Design d r) {K : ℝ} (hK : D.HasMarginalConstant K) (j : Fin r)
    {L' : ℤ} (ha : D.ambient + 2 ≤ L') (i : (Fin d → ℤ) × (Fin d → ℤ))
    [Fintype (pairCells d D.ambient L' i)]
    [Fintype ((j : Fin r) → cellIndex d (D.slot j) D.ambient)]
    (g : pairCells d (D.slot j) L' (dcScale (D.slot j) D.ambient i.1,
      dcScale (D.slot j) D.ambient i.2) → ℝ) (hg : ∀ y, 0 ≤ g y) :
    (Fintype.card (pairCells d D.ambient L' i) : ℝ)⁻¹ *
        ∑ x, ∑ Tq, (D.law Tq).toReal * g (dcCellEquiv (D.slot_le j) ha i (x, Tq j)) ≤
      K * cellAvg _ g := by
  classical
  let : Fintype (cellIndex d (D.slot j) D.ambient) :=
    (finite_cellIndex d (D.slot j) D.ambient).fintype
  let : Fintype (pairCells d (D.slot j) L' (dcScale (D.slot j) D.ambient i.1,
      dcScale (D.slot j) D.ambient i.2)) := @Fintype.ofFinite _ (finite_pairCells _)
  have hK0 : 0 ≤ K := by linarith [hK.1]
  have hx (x : pairCells d D.ambient L' i) :
      ∑ Tq, (D.law Tq).toReal * g (dcCellEquiv (D.slot_le j) ha i (x, Tq j)) ≤
        K / Nat.card (cellIndex d (D.slot j) D.ambient) *
          ∑ c, g (dcCellEquiv (D.slot_le j) ha i (x, c)) :=
    dc_fiber_le D hK j (fun c ↦ g (dcCellEquiv (D.slot_le j) ha i (x, c))) fun c ↦ hg _
  have hcard : (Nat.card (pairCells d (D.slot j) L' (dcScale (D.slot j) D.ambient i.1,
      dcScale (D.slot j) D.ambient i.2)) : ℝ) = Fintype.card (pairCells d D.ambient L' i) *
        Nat.card (cellIndex d (D.slot j) D.ambient) := by
    rw [← Nat.card_congr (dcCellEquiv (D.slot_le j) ha i), Nat.card_prod,
      Nat.card_eq_fintype_card (α := pairCells d D.ambient L' i)]
    push_cast
    rfl
  have hsum : ∑ y, g y = ∑ x, ∑ c, g (dcCellEquiv (D.slot_le j) ha i (x, c)) := by
    rw [← (dcCellEquiv (D.slot_le j) ha i).sum_comp, Fintype.sum_prod_type]
  calc _ ≤ (Fintype.card (pairCells d D.ambient L' i) : ℝ)⁻¹ *
        ∑ x, K / Nat.card (cellIndex d (D.slot j) D.ambient) *
          ∑ c, g (dcCellEquiv (D.slot_le j) ha i (x, c)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hx x) (by positivity)
    _ = K * cellAvg _ g := by
        rw [cellAvg, finsum_eq_sum_of_fintype, hcard, hsum, ← Finset.mul_sum]
        simp only [div_eq_mul_inv, mul_inv]
        ring

end IntermittentField
