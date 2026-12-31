module

public import IntermittentField.Block.Decoupling.Marginal
public import AnomalousScaling.Frozen.Defs.cellAvg

/-! # The marginal bound on the cells of a whole cube

An ambient cell `x` of `□_{a-2}` and a cell `c` of scale `n_j` in it are a cell `3^{n_*-n_j} x + c` of scale
`n_j` of `□_{a-2}` (`pglawCellEquiv`). With the marginal constant `K` of a design, the mean over `x` and
the tuples of a nonnegative function of the cell `x + Q_j` is at most `K` times its mean over the cells
of scale `n_j` of `□_{a-2}` (`pglaw_marginal`; `04:29`). -/

public section

open Homogenization AnomalousScaling AnomalousScaling.Proof

namespace IntermittentField

variable {d r : ℕ}

/-- The cell `3^{n_*-n_j} x + c` of scale `n_j` of `□_{a-2}`. -/
@[expose] noncomputable def pglawCellEquiv (D : Design d r) (j : Fin r) {a : ℤ} (ha : D.ambient + 2 ≤ a) :
    cellIndex d D.ambient (a - 2) × cellIndex d (D.slot j) D.ambient ≃ cellIndex d (D.slot j) (a - 2) :=
  ((osc_coarseEquiv (D.slot_le j)).prodCongr (Equiv.refl _)).trans
    (blockCellEquiv (D.slot_le j) (by omega : D.ambient ≤ a - 2))

theorem pglawCellEquiv_latticePt (D : Design d r) (j : Fin r) {a : ℤ} (ha : D.ambient + 2 ≤ a)
    (xc : cellIndex d D.ambient (a - 2) × cellIndex d (D.slot j) D.ambient) :
    latticePt (D.slot j) ((pglawCellEquiv D j ha xc : cellIndex d (D.slot j) (a - 2)) : Fin d → ℤ) =
      latticePt D.ambient (xc.1 : Fin d → ℤ) + latticePt (D.slot j) (xc.2 : Fin d → ℤ) := by
  simp only [pglawCellEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, blockCellEquiv_apply_val,
    Prod.map, osc_coarseEquiv_apply_val, Equiv.refl_apply]
  rw [latticePt_add, osc_latticePt_scale (D.slot_le j)]

/-- **The marginal bound on `□_{a-2}`**: `⨍_x E_π g(x + Q_j) ≤ K ⨍_y g(y)`. -/
theorem pglaw_marginal (D : Design d r) {K : ℝ} (hK : D.HasMarginalConstant K) (j : Fin r) {a : ℤ}
    (ha : D.ambient + 2 ≤ a) (g : cellIndex d (D.slot j) (a - 2) → ℝ) (hg : ∀ y, 0 ≤ g y) :
    (Nat.card (cellIndex d D.ambient (a - 2)) : ℝ)⁻¹ * ∑ x, ∑ T, (D.law T).toReal *
        g (pglawCellEquiv D j ha (x, T j)) ≤ K * cellAvg _ g := by
  have hK0 : 0 ≤ K := by linarith [hK.1]
  have hx (x : cellIndex d D.ambient (a - 2)) :
      ∑ T, (D.law T).toReal * g (pglawCellEquiv D j ha (x, T j)) ≤
        K / Nat.card (cellIndex d (D.slot j) D.ambient) *
          ∑ c, g (pglawCellEquiv D j ha (x, c)) :=
    dc_fiber_le D hK j (fun c ↦ g (pglawCellEquiv D j ha (x, c))) fun c ↦ hg _
  have hcard : (Nat.card (cellIndex d (D.slot j) (a - 2)) : ℝ) =
      Nat.card (cellIndex d D.ambient (a - 2)) * Nat.card (cellIndex d (D.slot j) D.ambient) := by
    rw [← Nat.card_congr (pglawCellEquiv D j ha), Nat.card_prod]
    push_cast
    rfl
  have hsum : ∑ y, g y = ∑ x, ∑ c, g (pglawCellEquiv D j ha (x, c)) := by
    rw [← (pglawCellEquiv D j ha).sum_comp, Fintype.sum_prod_type]
  calc _ ≤ (Nat.card (cellIndex d D.ambient (a - 2)) : ℝ)⁻¹ *
        ∑ x, K / Nat.card (cellIndex d (D.slot j) D.ambient) *
          ∑ c, g (pglawCellEquiv D j ha (x, c)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ hx x) (by positivity)
    _ = K * cellAvg _ g := by
        rw [cellAvg, finsum_eq_sum_of_fintype, hcard, hsum, ← Finset.mul_sum]
        simp only [div_eq_mul_inv, mul_inv]
        ring

end IntermittentField
