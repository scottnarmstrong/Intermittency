module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.TwoLevel.Window.Objects
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidSolution
public import QuenchedIntermittency.Ext.UpdB.OrderSecond.Grid
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Weighted.BaseEvent.Locality
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Inviscid.Cells.Bound
import IntermittentField.Inviscid.Limit.Dict
import LagrangianIntermittency.Peclet.Upper.Unit
import QuenchedIntermittency.Ext.UpdB.Extended.InviscidMax
import QuenchedIntermittency.Ext.UpdB.OrderSecond.CellMoments
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Level
import QuenchedIntermittency.Ext.UpdB.OrderSecond.Limit

/-!
# The truncated spatial averages

`sections/12-order.tex`, Step 8.3. The cut-off is `χ(x) = max(0, min(1, 2 - x))`. For the depth `N ≥ 4 L₀` the cell
`Q` has the weight `𝖶_Q = χ(|𝔹_Q ξ| / T_∞) ∏_{k ≤ K} χ(M(W_{w_k(Q)}; u) / T_k)`, with `T_k = M₀ 3 ^ (a (k + 1) L₀)`
and `T_∞ = M₀ 3 ^ (a N)`; in the paper `a = α₁ √γ`. For `N < 4 L₀` the weight is `1`.

* `inviscidTruncatedAvg`, `viscousTruncatedAvg`: the truncated averages at `ν = 0` and at `ν > 0`.
* `inviscidTruncatedAvg_le`, `inviscidTruncatedAvg_le_pow`: the bounds by the average and by `(2 T_∞) ^ p`.
* `order_tendsto_truncatedAvg`: almost sure convergence as `ν ↓ 0`.
* `measurable_viscousTruncatedAvg_sigmaLE`, `measurable_inviscidTruncatedAvg_sigmaLE`: measurability with
  respect to `ℱ_{≤ 0}` of the closed unit cube.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted IntermittentField LagrangianIntermittency
open scoped ENNReal

namespace QuenchedIntermittency

/-- The cut-off `χ(x) = max(0, min(1, 2 - x))`: it is `1` for `x ≤ 1` and `0` for `x ≥ 2`. -/
@[expose] def orderCutoff (x : ℝ) : ℝ := max 0 (min 1 (2 - x))

theorem orderCutoff_nonneg (x : ℝ) : 0 ≤ orderCutoff x := le_max_left ..

theorem orderCutoff_le_one (x : ℝ) : orderCutoff x ≤ 1 := max_le zero_le_one (min_le_left ..)

theorem continuous_orderCutoff : Continuous orderCutoff := by
  unfold orderCutoff
  fun_prop

theorem orderCutoff_eq_one {x : ℝ} (hx : x ≤ 1) : orderCutoff x = 1 := by
  unfold orderCutoff
  rw [min_eq_left (by linarith only [hx]), max_eq_right zero_le_one]

theorem orderCutoff_eq_zero {x : ℝ} (hx : 2 ≤ x) : orderCutoff x = 0 :=
  max_eq_left ((min_le_right ..).trans (by linarith only [hx]))

/-- On the support of the cut-off, `x ≤ 2 T`, so `x ^ p ≤ (2 T) ^ (p - t) x ^ t`. -/
theorem orderCutoff_mul_rpow_le {T p t x : ℝ} (hT : 0 < T) (ht : 0 ≤ t) (htp : t ≤ p) (hx : 0 ≤ x) :
    orderCutoff (x / T) * x ^ p ≤ (2 * T) ^ (p - t) * x ^ t := by
  rcases le_or_gt (2 * T) x with h | h
  · rw [orderCutoff_eq_zero ((le_div_iff₀ hT).2 h), zero_mul]
    positivity
  · refine (mul_le_of_le_one_left (by positivity) (orderCutoff_le_one _)).trans ?_
    calc x ^ p = x ^ (p - t) * x ^ t := by
          rw [← Real.rpow_add_of_nonneg hx (sub_nonneg.2 htp) ht, sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx h.le (sub_nonneg.2 htp)) (by positivity)

/-- The discarded part: `(1 - χ(x / T)) x ^ p ≤ T ^ (-ϑ) x ^ (p + ϑ)`. -/
theorem one_sub_orderCutoff_mul_rpow_le {T p ϑ x : ℝ} (hT : 0 < T) (hϑ : 0 ≤ ϑ) (hx : 0 ≤ x) :
    (1 - orderCutoff (x / T)) * x ^ p ≤ T ^ (-ϑ) * x ^ (p + ϑ) := by
  rcases le_or_gt x T with h | h
  · rw [orderCutoff_eq_one ((div_le_one hT).2 h), sub_self, zero_mul]
    positivity
  · have hx₀ : 0 < x := hT.trans h
    refine (mul_le_of_le_one_left (by positivity) (sub_le_self _ (orderCutoff_nonneg _))).trans ?_
    have h₁ : 1 ≤ T ^ (-ϑ) * x ^ ϑ := by
      rw [Real.rpow_neg hT.le, ← div_eq_inv_mul, ← Real.div_rpow hx hT.le]
      exact Real.one_le_rpow ((one_le_div hT).2 h.le) hϑ
    rw [Real.rpow_add hx₀, mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) h₁

variable {d : ℕ}

/-- The truncation level `T(s) = M₀ 3 ^ (a s)`. In the paper `T_k = T((k + 1) L₀)`, `T_∞ = T(N)` and
`a = α₁ √γ`. -/
@[expose] noncomputable def orderTruncationLevel (M₀ a s : ℝ) : ℝ := M₀ * (3 : ℝ) ^ (a * s)

theorem orderTruncationLevel_pos {M₀ : ℝ} (hM₀ : 0 < M₀) (a s : ℝ) : 0 < orderTruncationLevel M₀ a s := by
  unfold orderTruncationLevel
  positivity

/-- The oscillation `M(W_{w_k(Q)}; u)` on the window of scale `-s`, `s = (k + 1) L₀`, whose centre lies in
`3 ^ (-s - 2) ℤ^d` and whose inner cube contains the cell `Q` of scale `-N` with the index `y`. -/
@[expose] noncomputable def orderWindowOscillation (N : ℤ) (s : ℕ) (u : Vec d → ℝ) (y : Fin d → ℤ) : ℝ :=
  cubeOscillation (cube (latticePt (-(s : ℤ) - 2) (orderAncestor (-(s : ℤ) - 2 - -N).toNat y)) (-(s : ℤ)))
    (-(s : ℤ)) u

/-- The weight `𝖶_Q = χ(|B ξ| / T_∞) ∏_{k ≤ K} χ(M(W_{w_k(Q)}; u) / T_k)` of the cell `Q` with the index `y`
and the matrix `B`, where `K + 1 = orderLevels L₀ N`. -/
@[expose] noncomputable def orderTruncationWeight (L₀ : ℕ) (M₀ a : ℝ) (N : ℤ) (ξ : Vec d) (B : Mat d)
    (u : Vec d → ℝ) (y : Fin d → ℤ) : ℝ :=
  orderCutoff (vecNorm (matVecMul B ξ) / orderTruncationLevel M₀ a N) *
    ∏ k ∈ Finset.range (orderLevels L₀ N), orderCutoff
      (orderWindowOscillation N ((k + 1) * L₀) u y / orderTruncationLevel M₀ a ((k + 1) * L₀ : ℕ))

/-- The average over the cells `Q ⊆ □_{-2}` of scale `-N` of `𝖶_Q |B_Q ξ| ^ p` for `N ≥ 4 L₀`, and of `|B_Q ξ| ^ p`
for `N < 4 L₀`. -/
@[expose] noncomputable def orderTruncatedCellAvg (L₀ : ℕ) (M₀ a p : ℝ) (N : ℤ) (ξ : Vec d)
    (B : (Fin d → ℤ) → Mat d) (u : Vec d → ℝ) : ℝ :=
  cellAvg (cellIndex d (-N) (-2)) fun y ↦
    (if 4 * (L₀ : ℤ) ≤ N then orderTruncationWeight L₀ M₀ a N ξ (B y) u y else 1) *
      vecNorm (matVecMul (B y) ξ) ^ p

/-- The truncated average `𝖷̃⁰_N` at `ν = 0`, over the cells of `□_{-2}`, for the solution on the unit cube. -/
@[expose] noncomputable def inviscidTruncatedAvg [NeZero d] (L₀ : ℕ) (M₀ a p : ℝ) (N : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) : ℝ :=
  orderTruncatedCellAvg L₀ M₀ a p N ξ (fun y ↦ inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)
    (inviscidSolution 0 ξ ω)

/-- The truncated average `𝖷̃^ν_N` at a positive viscosity `ν`, over the cells of `□_{-2}`, for the solution on
the unit cube. -/
@[expose] noncomputable def viscousTruncatedAvg [NeZero d] {ν : ℝ} (hν : 0 < ν) (L₀ : ℕ) (M₀ a p : ℝ) (N : ℤ)
    (ξ : Vec d) (ω : ℤ → ShellField d) : ℝ :=
  orderTruncatedCellAvg L₀ M₀ a p N ξ (fun y ↦ cubeMatrix hν 0 0 (cube (latticePt (-N) y) (-N)) ω)
    (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν 0 ω)
      (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) ξ 0)

section Weight

variable (L₀ : ℕ) (M₀ a : ℝ) (N : ℤ) (ξ : Vec d) (B : Mat d) (u : Vec d → ℝ) (y : Fin d → ℤ)

theorem orderTruncationWeight_nonneg : 0 ≤ orderTruncationWeight L₀ M₀ a N ξ B u y :=
  mul_nonneg (orderCutoff_nonneg _) (Finset.prod_nonneg fun _ _ ↦ orderCutoff_nonneg _)

theorem orderTruncationWeight_le_terminal : orderTruncationWeight L₀ M₀ a N ξ B u y ≤
    orderCutoff (vecNorm (matVecMul B ξ) / orderTruncationLevel M₀ a N) :=
  mul_le_of_le_one_right (orderCutoff_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ ↦ orderCutoff_nonneg _) fun _ _ ↦ orderCutoff_le_one _)

theorem orderTruncationWeight_le_one : orderTruncationWeight L₀ M₀ a N ξ B u y ≤ 1 :=
  (orderTruncationWeight_le_terminal ..).trans (orderCutoff_le_one _)

theorem orderTruncationWeight_le_level {k : ℕ} (hk : k < orderLevels L₀ N) :
    orderTruncationWeight L₀ M₀ a N ξ B u y ≤ orderCutoff
      (orderWindowOscillation N ((k + 1) * L₀) u y / orderTruncationLevel M₀ a ((k + 1) * L₀ : ℕ)) := by
  refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ orderCutoff_nonneg _)
    (orderCutoff_le_one _)).trans ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.2 hk)]
  exact mul_le_of_le_one_right (orderCutoff_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ ↦ orderCutoff_nonneg _) fun _ _ ↦ orderCutoff_le_one _)

/-- The discarded weight is at most the sum of the discarded weights of the levels and of the cell. -/
theorem one_le_orderTruncationWeight_add : 1 ≤ orderTruncationWeight L₀ M₀ a N ξ B u y +
    ((1 - orderCutoff (vecNorm (matVecMul B ξ) / orderTruncationLevel M₀ a N)) +
      ∑ k ∈ Finset.range (orderLevels L₀ N), (1 - orderCutoff
        (orderWindowOscillation N ((k + 1) * L₀) u y / orderTruncationLevel M₀ a ((k + 1) * L₀ : ℕ)))) := by
  have h (s : Finset ℕ) (f : ℕ → ℝ) (h₀ : ∀ k, 0 ≤ f k) (h₁ : ∀ k, f k ≤ 1) :
      1 ≤ ∏ k ∈ s, f k + ∑ k ∈ s, (1 - f k) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
      rw [Finset.prod_insert hk, Finset.sum_insert hk]
      have h₂ := mul_nonneg (sub_nonneg.2 (h₁ k)) (sub_nonneg.2
        (Finset.prod_le_one₀ (s := s) (fun i _ ↦ h₀ i) fun i _ ↦ h₁ i))
      linarith only [ih, h₂]
  have h₁ := h (Finset.range (orderLevels L₀ N)) (fun k ↦ orderCutoff
    (orderWindowOscillation N ((k + 1) * L₀) u y / orderTruncationLevel M₀ a ((k + 1) * L₀ : ℕ)))
    (fun _ ↦ orderCutoff_nonneg _) fun _ ↦ orderCutoff_le_one _
  have h₂ := mul_nonneg (sub_nonneg.2 (orderCutoff_le_one
    (vecNorm (matVecMul B ξ) / orderTruncationLevel M₀ a N))) (sub_nonneg.2
      (Finset.prod_le_one₀ (s := Finset.range (orderLevels L₀ N)) (f := fun k ↦ orderCutoff
        (orderWindowOscillation N ((k + 1) * L₀) u y / orderTruncationLevel M₀ a ((k + 1) * L₀ : ℕ)))
        (fun _ _ ↦ orderCutoff_nonneg _) fun _ _ ↦ orderCutoff_le_one _))
  unfold orderTruncationWeight
  linarith only [h₁, h₂]

end Weight

section Bounds

variable (L₀ : ℕ) (M₀ a p : ℝ) {N : ℤ} (ξ : Vec d) (B : (Fin d → ℤ) → Mat d) (u : Vec d → ℝ)

private theorem weight_mem (y : Fin d → ℤ) : 0 ≤ (if 4 * (L₀ : ℤ) ≤ N then
    orderTruncationWeight L₀ M₀ a N ξ (B y) u y else 1) ∧ (if 4 * (L₀ : ℤ) ≤ N then
    orderTruncationWeight L₀ M₀ a N ξ (B y) u y else 1) ≤ 1 := by
  split_ifs
  exacts [⟨orderTruncationWeight_nonneg .., orderTruncationWeight_le_one ..⟩, ⟨zero_le_one, le_rfl⟩]

theorem orderTruncatedCellAvg_nonneg : 0 ≤ orderTruncatedCellAvg L₀ M₀ a p N ξ B u :=
  div_nonneg (finsum_nonneg fun y ↦ mul_nonneg (weight_mem L₀ M₀ a ξ B u y.1).1
    (Real.rpow_nonneg (vecNorm_nonneg _) p)) (Nat.cast_nonneg _)

theorem orderTruncatedCellAvg_le : orderTruncatedCellAvg L₀ M₀ a p N ξ B u ≤
    cellAvg (cellIndex d (-N) (-2)) fun y ↦ vecNorm (matVecMul (B y) ξ) ^ p := by
  have := (finite_cellIndex d (-N) (-2)).fintype
  unfold orderTruncatedCellAvg cellAvg
  simp only [finsum_eq_sum_of_fintype]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ ↦ mul_le_of_le_one_left
    (Real.rpow_nonneg (vecNorm_nonneg _) p) (weight_mem L₀ M₀ a ξ B u y.1).2) (Nat.cast_nonneg _)

theorem orderTruncatedCellAvg_le_pow (hM₀ : 0 < M₀) (hp : 0 ≤ p) (hN : 4 * (L₀ : ℤ) ≤ N) :
    orderTruncatedCellAvg L₀ M₀ a p N ξ B u ≤ (2 * orderTruncationLevel M₀ a N) ^ p := by
  have hT := orderTruncationLevel_pos hM₀ a N
  refine ivcells_cellAvg_le (by positivity) fun y ↦ ?_
  rw [ite_eq_left hN]
  have h := orderCutoff_mul_rpow_le hT le_rfl hp (vecNorm_nonneg (matVecMul (B y) ξ))
  rw [sub_zero, Real.rpow_zero, mul_one] at h
  exact (mul_le_mul_of_nonneg_right (orderTruncationWeight_le_terminal ..)
    (Real.rpow_nonneg (vecNorm_nonneg _) p)).trans h

end Bounds

variable [NeZero d]

theorem inviscidTruncatedAvg_nonneg (L₀ : ℕ) (M₀ a p : ℝ) (N : ℤ) (ξ : Vec d) (ω : ℤ → ShellField d) :
    0 ≤ inviscidTruncatedAvg L₀ M₀ a p N ξ ω := orderTruncatedCellAvg_nonneg ..

/-- The truncated average is at most the spatial average. -/
theorem inviscidTruncatedAvg_le (L₀ : ℕ) (M₀ a p : ℝ) {N : ℤ} (hN : -N + 2 ≤ 0) (ξ : Vec d)
    (ω : ℤ → ShellField d) : inviscidTruncatedAvg L₀ M₀ a p N ξ ω ≤ inviscidSpatialAvg p 0 (-N) hN ξ ω :=
  orderTruncatedCellAvg_le ..

/-- The truncated average is at most `(2 T_∞) ^ p`. -/
theorem inviscidTruncatedAvg_le_pow {L₀ : ℕ} {M₀ : ℝ} (hM₀ : 0 < M₀) (a : ℝ) {p : ℝ} (hp : 0 ≤ p) {N : ℤ}
    (hN : 4 * (L₀ : ℤ) ≤ N) (ξ : Vec d) (ω : ℤ → ShellField d) :
    inviscidTruncatedAvg L₀ M₀ a p N ξ ω ≤ (2 * orderTruncationLevel M₀ a N) ^ p :=
  orderTruncatedCellAvg_le_pow _ _ _ _ _ _ _ hM₀ hp hN

/-- For `N < 4 L₀` the truncated average is the spatial average. -/
theorem inviscidTruncatedAvg_eq {L₀ : ℕ} (M₀ a p : ℝ) {N : ℤ} (hN : -N + 2 ≤ 0) (hNL : N < 4 * (L₀ : ℤ))
    (ξ : Vec d) (ω : ℤ → ShellField d) :
    inviscidTruncatedAvg L₀ M₀ a p N ξ ω = inviscidSpatialAvg p 0 (-N) hN ξ ω := by
  unfold inviscidTruncatedAvg orderTruncatedCellAvg inviscidSpatialAvg
  simp only [ite_eq_right hNL.not_ge, one_mul]
  rfl

/-- For `N ≥ 4 L₀` the truncated average is the normalized sum over the cells. -/
theorem order_truncatedAvg_eq {L₀ : ℕ} {N : ℤ} (hN : 4 * (L₀ : ℤ) ≤ N) [Fintype (cellIndex d (-N) (-2))]
    (M₀ a p : ℝ) (ξ : Vec d) (ω : ℤ → ShellField d) : ENNReal.ofReal (inviscidTruncatedAvg L₀ M₀ a p N ξ ω) =
      (Fintype.card (cellIndex d (-N) (-2)) : ℝ≥0∞)⁻¹ * ∑ y : cellIndex d (-N) (-2), ENNReal.ofReal
        (orderTruncationWeight L₀ M₀ a N ξ (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω)
          (inviscidSolution 0 ξ ω) y.1 *
            vecNorm (matVecMul (inviscidCellMatrix 0 (latticePt (-N) y.1) (-N) ω) ξ) ^ p) := by
  have : Nonempty (cellIndex d (-N) (-2)) := ⟨⟨0, crvar2_zero_mem _ _⟩⟩
  unfold inviscidTruncatedAvg orderTruncatedCellAvg
  simp only [ite_eq_left hN]
  exact lipeu_ofReal_cellAvg (s := cellIndex d (-N) (-2)) (fun y ↦
    mul_nonneg (orderTruncationWeight_nonneg ..) (Real.rpow_nonneg (vecNorm_nonneg _) p))

theorem viscousTruncatedAvg_nonneg {ν : ℝ} (hν : 0 < ν) (L₀ : ℕ) (M₀ a p : ℝ) (N : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) : 0 ≤ viscousTruncatedAvg hν L₀ M₀ a p N ξ ω := orderTruncatedCellAvg_nonneg ..

/-- At a positive viscosity the truncated average is at most the spatial average. -/
theorem viscousTruncatedAvg_le {ν : ℝ} (hν : 0 < ν) (L₀ : ℕ) (M₀ a p : ℝ) (N : ℤ) (ξ : Vec d)
    (ω : ℤ → ShellField d) : viscousTruncatedAvg hν L₀ M₀ a p N ξ ω ≤ cellAvg (cellIndex d (-N) (-2)) fun y ↦
      vecNorm (matVecMul (cubeMatrix hν 0 0 (cube (latticePt (-N) y) (-N)) ω) ξ) ^ p :=
  orderTruncatedCellAvg_le ..

/-- At a positive viscosity the truncated average is at most `(2 T_∞) ^ p`. -/
theorem viscousTruncatedAvg_le_pow {ν : ℝ} (hν : 0 < ν) {L₀ : ℕ} {M₀ : ℝ} (hM₀ : 0 < M₀) (a : ℝ) {p : ℝ}
    (hp : 0 ≤ p) {N : ℤ} (hN : 4 * (L₀ : ℤ) ≤ N) (ξ : Vec d) (ω : ℤ → ShellField d) :
    viscousTruncatedAvg hν L₀ M₀ a p N ξ ω ≤ (2 * orderTruncationLevel M₀ a N) ^ p :=
  orderTruncatedCellAvg_le_pow _ _ _ _ _ _ _ hM₀ hp hN

omit [NeZero d] in
/-- The window `w_k(Q)` in terms of the grouping of the cells by the inner cubes. -/
theorem orderWindowOscillation_eq {N : ℤ} {s : ℕ} (h₁ : -N ≤ -(s : ℤ) - 2) (h₂ : -(s : ℤ) - 2 ≤ -2)
    (u : Vec d → ℝ) (y : cellIndex d (-N) (-2)) : orderWindowOscillation N s u y.1 =
      cubeOscillation (cube (latticePt (-(s : ℤ) - 2) ((crvar2Equiv h₁ h₂).symm y).1.1) (-(s : ℤ)))
        (-(s : ℤ)) u := by
  have h := orderAncestor_crvar2Equiv h₁ h₂ ((crvar2Equiv h₁ h₂).symm y).1 ((crvar2Equiv h₁ h₂).symm y).2
  rw [Prod.mk.eta, Equiv.apply_symm_apply] at h
  unfold orderWindowOscillation
  rw [h]

omit [NeZero d] in
/-- The windows of the levels, `10 ≤ s ≤ N - 2`, are contained in `□_0`. -/
theorem orderWindow_subset {N : ℤ} {s : ℕ} (hs : 10 ≤ s) (hsN : (s : ℤ) + 2 ≤ N) (y : cellIndex d (-N) (-2)) :
    cube (latticePt (-(s : ℤ) - 2) (orderAncestor (-(s : ℤ) - 2 - -N).toNat y.1)) (-(s : ℤ)) ⊆ cube 0 0 := by
  have h := orderAncestor_crvar2Equiv (show -N ≤ -(s : ℤ) - 2 by omega) (show -(s : ℤ) - 2 ≤ -2 by omega)
    ((crvar2Equiv (by omega) (by omega)).symm y).1 ((crvar2Equiv (by omega) (by omega)).symm y).2
  rw [Prod.mk.eta, Equiv.apply_symm_apply] at h
  rw [h]
  exact order_level_window (jd := 0) (by omega) _

/-- **Almost sure convergence.** As `ν ↓ 0` the truncated averages converge to the one at `ν = 0`. -/
theorem order_tendsto_truncatedAvg (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (L₀ : ℕ), 10 ≤ L₀ → ∀ (M₀ a p : ℝ), 0 ≤ p → ∀ N : ℤ, 2 ≤ N → ∀ ξ : Vec d, ∀ᵐ ω ∂M.P.toMeasure,
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦ viscousTruncatedAvg ν.2 L₀ M₀ a p N ξ ω)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 (inviscidTruncatedAvg L₀ M₀ a p N ξ ω)) := by
  obtain ⟨γ₁, hγ₁, HO⟩ := order_ae_tendsto_oscillation d hd cstar hcstar.1
  obtain ⟨γ₂, hγ₂, HT⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨min γ₁ γ₂, by positivity, fun γ hγ hle M hM hrot L₀ hL₀ M₀ a p hp N hN ξ ↦ ?_⟩
  have := (finite_cellIndex d (-N) (-2)).fintype
  filter_upwards [HO γ hγ (hle.trans (min_le_left ..)) M hM hrot,
    (ae_all_iff (ι := cellIndex d (-N) (-2))).2 fun y ↦ (HT γ hγ (hle.trans (min_le_right ..)) M hM hrot 0 (-N)
      y.1 (order_cell_subset hN y)).1] with ω hω hω'
  unfold viscousTruncatedAvg inviscidTruncatedAvg orderTruncatedCellAvg cellAvg
  simp only [finsum_eq_sum_of_fintype]
  refine (tendsto_finsetSum _ fun y _ ↦ ?_).div_const _
  have hB := ((order_continuous_cellNorm ξ).tendsto _).comp (hω' y)
  refine Tendsto.mul ?_ (hB.rpow_const (Or.inr hp))
  split_ifs with hNL
  · refine ((continuous_orderCutoff.tendsto _).comp (hB.div_const _)).mul (tendsto_finsetProd _ fun k hk ↦ ?_)
    refine (continuous_orderCutoff.tendsto _).comp (Tendsto.div_const (hω ξ _ _ (orderWindow_subset ?_ ?_ y)) _)
    · exact hL₀.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
    · have h := (orderLevels_bounds (by omega) hNL).2.1 k (Finset.mem_range.1 hk)
      unfold orderLevelScale at h
      push_cast
      omega
  · exact tendsto_const_nhds

/-- The oscillations at a positive viscosity depend on the shells of index at most `0` on the closed cube. -/
private theorem measurable_oscillation_sigmaLE (M : ABKModel d) {ν : ℝ} (hν : 0 < ν) {c : Vec d} {l : ℤ}
    (hc : cube c l ⊆ cube 0 0) (ξ : Vec d) :
    Measurable[sigmaLE M 0 (closure (cube 0 0))] fun ω ↦ cubeOscillation (cube c l) l
      (TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0) (coeffField ν 0 ω)
        (coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) ξ 0) := by
  let _ : MeasurableSpace (ℤ → ShellField d) := sigmaLE M 0 (closure (cube 0 0))
  have hs := stronglyMeasurable_solutionZeroTrace (Ω := ℤ → ShellField d) hν (cube_isDomain (0 : Vec d) 0)
    (fun ω ↦ (continuous_coeffField ν 0 ω).matrix_elem) (fun ω ↦ coeffField_add_swap ν 0 ω)
    (fun x hx i j ↦ measurable_coeffField_entry_sigmaLE M ν 0 hx i j)
    (fun ω ↦ coeffField_isUniformlyElliptic hν 0 ω (cube_isDomain 0 0).2.1) ξ 0
  exact (((exosc_continuous_oscillation (V := cube 0 0) (measurableSet_cube c l) (cube_isDomain c l).2.1
    (ENNReal.toReal_pos (volume_cube_pos c l).ne' (volume_cube_lt_top c l).ne) hc ξ l).comp
      (DivergenceFormProcess.Form.ZeroTraceSobolev.toL2 (U := cube (0 : Vec d) 0)).continuous).comp_stronglyMeasurable
        hs).measurable

/-- At a positive viscosity the truncated average is measurable with respect to `ℱ_{≤ 0}` of the closed
unit cube. -/
theorem measurable_viscousTruncatedAvg_sigmaLE (M : ABKModel d) {ν : ℝ} (hν : 0 < ν) {L₀ : ℕ} (hL₀ : 10 ≤ L₀)
    (M₀ a p : ℝ) {N : ℤ} (hN : 2 ≤ N) (ξ : Vec d) :
    Measurable[sigmaLE M 0 (closure (cube 0 0))] fun ω ↦ viscousTruncatedAvg hν L₀ M₀ a p N ξ ω := by
  let _ : MeasurableSpace (ℤ → ShellField d) := sigmaLE M 0 (closure (cube 0 0))
  have := (finite_cellIndex d (-N) (-2)).fintype
  have hB (y : cellIndex d (-N) (-2)) : Measurable fun ω : ℤ → ShellField d ↦
      vecNorm (matVecMul (cubeMatrix hν 0 0 (cube (latticePt (-N) y.1) (-N)) ω) ξ) := by
    have hl : -N + 2 ≤ 0 := by omega
    have hz : latticePt (-N) (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero _
    have hy : y.1 - 0 ∈ cellIndex d (-N) (0 - 2) := by
      rw [sub_zero]
      exact y.2
    refine (order_continuous_cellNorm ξ).measurable.comp (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun j ↦ ?_)
    have h := measurable_cellMatrix_sigmaLE M hν hl hy i j
    have hz' : ((3 : ℝ) ^ (-N) • fun i : Fin d ↦ (((0 : Fin d → ℤ) i : ℤ) : ℝ)) = 0 := hz
    rw [hz'] at h
    have he (ω : ℤ → ShellField d) : cubeMatrix hν 0 0 (cube (latticePt (-N) y.1) (-N)) ω =
        cellMatrix hν hl hy ω := by
      simpa only [hz] using cubeMatrix_eq_cellMatrix hν hl hy ω
    simp only [he]
    exact h
  unfold viscousTruncatedAvg orderTruncatedCellAvg cellAvg
  simp only [finsum_eq_sum_of_fintype]
  refine (Finset.measurable_fun_sum _ fun y _ ↦ Measurable.mul ?_ ((hB y).pow_const p)).div_const _
  split_ifs with hNL
  · refine (continuous_orderCutoff.measurable.comp ((hB y).div_const _)).mul
      (Finset.measurable_fun_prod _ fun k hk ↦ ?_)
    refine continuous_orderCutoff.measurable.comp (Measurable.div_const
      (measurable_oscillation_sigmaLE M hν (orderWindow_subset ?_ ?_ y) ξ) _)
    · exact hL₀.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))
    · have h := (orderLevels_bounds (by omega) hNL).2.1 k (Finset.mem_range.1 hk)
      unfold orderLevelScale at h
      push_cast
      omega
  · exact measurable_const

/-- **The measurable version at `ν = 0`.** The truncated average is measurable with respect to the
completed `σ`-algebra `ℱ_{≤ 0}` of the closed unit cube. -/
theorem measurable_inviscidTruncatedAvg_sigmaLE (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (L₀ : ℕ), 10 ≤ L₀ → ∀ (M₀ a p : ℝ), 0 ≤ p → ∀ N : ℤ, 2 ≤ N → ∀ ξ : Vec d,
        Measurable[sigmaLE M 0 (closure (cube 0 0))] fun ω ↦ inviscidTruncatedAvg L₀ M₀ a p N ξ ω := by
  obtain ⟨γA, hγA, H⟩ := order_tendsto_truncatedAvg d hd cstar hcstar
  refine ⟨γA, hγA, fun γ hγ hle M hM hrot L₀ hL₀ M₀ a p hp N hN ξ s hs ↦ ?_⟩
  obtain ⟨ν, hν⟩ := order_exists_seq_viscosity
  have hlim : (fun ω ↦ inviscidTruncatedAvg L₀ M₀ a p N ξ ω) =ᵐ[M.P.toMeasure]
      fun ω ↦ limsup (fun j ↦ viscousTruncatedAvg (ν j).2 L₀ M₀ a p N ξ ω) atTop := by
    filter_upwards [H γ hγ hle M hM hrot L₀ hL₀ M₀ a p hp N hN ξ] with ω hω
    exact (hω.comp hν).limsup_eq.symm
  have hm : Measurable[sigmaLE M 0 (closure (cube 0 0))]
      fun ω ↦ limsup (fun j ↦ viscousTruncatedAvg (ν j).2 L₀ M₀ a p N ξ ω) atTop := by
    let _ : MeasurableSpace (ℤ → ShellField d) := sigmaLE M 0 (closure (cube 0 0))
    exact Measurable.limsup fun j ↦ measurable_viscousTruncatedAvg_sigmaLE M (ν j).2 hL₀ M₀ a p hN ξ
  refine measurableSet_sigmaLE_of_ae_eq M (hm hs) ?_
  filter_upwards [hlim] with ω hω
  exact congrArg (· ∈ s) hω

end QuenchedIntermittency
