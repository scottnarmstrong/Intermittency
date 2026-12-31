module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Block.Decoupling.Reindex
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Corollaries.LLN.Samp
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Split.Start.Geom
import IntermittentField.Variance.Main.Cells
import IntermittentField.Zero.Dissipation.ProdClose
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.WeightedRecursion.Averages

/-! # The leaves with many cells in outer layers (Lemma 5.6, (i))

Source: `sections/05-dimension.tex:238`. For decreasing scales `s_0 ≥ s_1 ≥ ⋯` the ancestor of a
uniform leaf at the scale `s_{j+1}` is uniform in its ancestor at the scale `s_j`. It lies in the
outer layer of cells of scale `o_j` with probability at most `2d 3^{-(s_j - o_j)}`. The average over
the leaves is computed level by level, which replaces the independence of the ternary digits. -/

public section

open Homogenization AnomalousScaling IntermittentField

namespace ScalarMultifractal.ExceptionalLeaves

variable {d : ℕ}

/-- The average over the cells of `c + □_l`, cell by cell of an intermediate scale `k`. -/
private theorem avg_leaves_eq {n k l : ℤ} (hnk : n ≤ k) (hkl : k ≤ l) (F : Vec d → ℝ)
    (u : Fin d → ℤ) : (cellAvg (cellIndex d n l) fun y ↦ F (latticePt l u + latticePt n y)) =
      cellAvg (cellIndex d k l) fun w ↦ cellAvg (cellIndex d n k) fun y ↦
        F (latticePt k ((fun i ↦ (3 : ℤ) ^ (l - k).toNat * u i) + w.1) + latticePt n y) := by
  simp only [WeightedRecursion.cellAvg_nested hnk hkl F, Cells.latticePt_add_latticePt hkl]

private theorem cellOf_leaf {n k : ℤ} (v : Fin d → ℤ) {y : Fin d → ℤ}
    (hy : y ∈ cellIndex d n k) : cellOf k (latticePt k v + latticePt n y) = v :=
  cellOf_eq_of_mem (TwoLevel.two_window_grid_centre_mem_iff.2 hy)

/-- If every level multiplies the average by at most `a`, `n` levels multiply it by at most `a^n`. -/
private theorem avg_prod_le {m : ℤ} {θ a : ℝ} (hθ : 0 ≤ θ) (ha : 0 ≤ a) (n : ℕ) :
    ∀ (s : ℕ → ℤ) (B : ℕ → (Fin d → ℤ) → Prop) [∀ j v, Decidable (B j v)],
    (∀ j < n, s (j + 1) ≤ s j) → m ≤ s n →
    (∀ j < n, ∀ u : Fin d → ℤ, (cellAvg (cellIndex d (s (j + 1)) (s j)) fun w ↦
      if B j ((fun i ↦ (3 : ℤ) ^ (s j - s (j + 1)).toNat * u i) + w.1) then θ else 1) ≤ a) →
    ∀ u : Fin d → ℤ, (cellAvg (cellIndex d m (s 0)) fun y ↦ ∏ j ∈ Finset.range n,
      if B j (cellOf (s (j + 1)) (latticePt (s 0) u + latticePt m y)) then θ else 1) ≤ a ^ n := by
  induction n with
  | zero =>
    intro s B _ _ hm _ u
    simp only [Finset.range_zero, Finset.prod_empty, pow_zero]
    exact IntermittentField.zdiss_cellAvg_const_le (finite_cellIndex d m (s 0)) zero_le_one
  | succ n ih =>
    intro s B _ hs hm hB u
    have hms : m ≤ s 1 := by
      have (k : ℕ) (hk : k ≤ n) : m ≤ s (n + 1 - k) := by
        induction k with
        | zero => exact hm
        | succ k ihk =>
          have h := hs (n + 1 - (k + 1)) (by lia)
          rw [show n + 1 - (k + 1) + 1 = n + 1 - k by lia] at h
          exact (ihk (by lia)).trans h
      simpa using this n le_rfl
    have h01 := hs 0 n.succ_pos
    rw [avg_leaves_eq hms h01 fun x ↦ ∏ j ∈ Finset.range (n + 1),
      if B j (cellOf (s (j + 1)) x) then θ else 1]
    refine (dpair_cellAvg_mono (finite_cellIndex d _ _) (g := fun w ↦ a ^ n *
      if B 0 ((fun i ↦ (3 : ℤ) ^ (s 0 - s 1).toNat * u i) + w.1) then θ else 1) fun w ↦ ?_).trans ?_
    · set v := (fun i ↦ (3 : ℤ) ^ (s 0 - s 1).toNat * u i) + w.1
      have he : (cellAvg (cellIndex d m (s 1)) fun y ↦ ∏ j ∈ Finset.range (n + 1),
          if B j (cellOf (s (j + 1)) (latticePt (s 1) v + latticePt m y)) then θ else 1) =
          cellAvg (cellIndex d m (s 1)) fun y ↦ (if B 0 v then θ else 1) * ∏ j ∈ Finset.range n,
            if B (j + 1) (cellOf (s (j + 1 + 1)) (latticePt (s 1) v + latticePt m y)) then θ
              else 1 := by
        congr 1
        funext y
        rw [Finset.prod_range_succ', mul_comm, zero_add, cellOf_leaf v y.2]
      rw [he, dpair_cellAvg_const_mul (finite_cellIndex d _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right (ih (fun j ↦ s (j + 1)) (fun j ↦ B (j + 1))
        (fun j hj ↦ hs (j + 1) (by lia)) hm (fun j hj ↦ hB (j + 1) (by lia)) v)
        (ite_nonneg hθ zero_le_one)
    · rw [dpair_cellAvg_const_mul (finite_cellIndex d _ _), pow_succ]
      exact mul_le_mul_of_nonneg_left (hB 0 n.succ_pos u) (by positivity)

/-! ### The outer layer -/

/-- A cell `c + 3^o w + □_o`, `|w_i| ≤ (3^k - 3)/2`, has its enlargement in `c + □_{o+k}`. -/
private theorem interior_of_abs_le {o e : ℤ} (c : Vec d) {w : Fin d → ℤ} {h : ℕ}
    (hh : (3 : ℝ) ^ (e - o) = 2 * h + 3) (hw : ∀ i, |w i| ≤ h) :
    cube (c + latticePt o w) (o + 1) ⊆ cube c e := by
  have h3 : (0 : ℝ) < 3 ^ o := by positivity
  have he : (3 : ℝ) ^ e = 3 ^ o * (2 * h + 3) := by
    rw [← hh, ← zpow_add₀ three_ne_zero, add_sub_cancel]
  intro y hy
  rw [mem_cube_iff_norm_sub_lt] at hy ⊢
  have hn : ‖latticePt o w‖ ≤ 3 ^ o * h := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    change ‖(3 : ℝ) ^ o * (w i : ℝ)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg h3.le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hw i) h3.le
  have ht := norm_add_le (y - (c + latticePt o w)) (latticePt o w)
  rw [show y - (c + latticePt o w) + latticePt o w = y - c by abel] at ht
  rw [zpow_add_one₀ three_ne_zero] at hy
  rw [he]
  linarith only [ht, hn, hy]

/-- The fraction of the cells in the outer layer is at most `2d 3^{-k}`. -/
private theorem card_outer_le [NeZero d] {o e : ℤ} (hoe : o ≤ e) (c : Vec d)
    [DecidablePred fun w : Fin d → ℤ ↦ ¬ cube (c + latticePt o w) (o + 1) ⊆ cube c e] :
    (((finite_cellIndex d o e).toFinset.filter fun w ↦
      ¬ cube (c + latticePt o w) (o + 1) ⊆ cube c e).card : ℝ) ≤
      2 * d * (3 : ℝ) ^ (-(e - o)) * (finite_cellIndex d o e).toFinset.card := by
  set T := (finite_cellIndex d o e).toFinset with hT
  have hcard : T.card = (3 ^ (e - o).toNat) ^ d := by
    rw [hT, ← Set.ncard_eq_toFinset_card _ (finite_cellIndex d o e),
      TwoLevel.ncard_cellIndex_eq_pow hoe, mul_comm, pow_mul]
  have hz : (3 : ℝ) ^ (e - o) = ((3 ^ (e - o).toNat : ℕ) : ℝ) := by
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hoe)]
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.2 (NeZero.pos d)
  rcases Nat.eq_zero_or_pos (e - o).toNat with h0 | h0
  · rw [zpow_neg, hz, h0, pow_zero, Nat.cast_one, inv_one, mul_one]
    exact (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith only [hd1]))
  obtain ⟨h, hh⟩ : ∃ h : ℕ, 3 ^ (e - o).toNat = 2 * h + 3 := by
    obtain ⟨b, hb⟩ : Odd (3 ^ (e - o).toNat) := Odd.pow (by decide)
    have : 3 ^ 1 ≤ 3 ^ (e - o).toNat := Nat.pow_le_pow_right (by norm_num) h0
    exact ⟨b - 1, by lia⟩
  rw [hh] at hz hcard
  push_cast at hz
  let G : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-(h : ℤ)) h
  have hG : G.card = (2 * h + 1) ^ d := by
    rw [Fintype.card_piFinset_const, Int.card_Icc]
    congr 1
    lia
  have hin (w : Fin d → ℤ) (hw : w ∈ G) : cube (c + latticePt o w) (o + 1) ⊆ cube c e :=
    interior_of_abs_le c hz fun i ↦ abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 hw i))
  have hle : (T.filter fun w ↦ ¬ cube (c + latticePt o w) (o + 1) ⊆ cube c e).card + G.card ≤
      T.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun w hw hw' ↦
      absurd (hin w hw') (Finset.mem_filter.1 hw).2)]
    refine Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) fun w hw ↦ ?_)
    rw [hT, Set.Finite.mem_toFinset, ← TwoLevel.two_window_grid_centre_mem_iff (z := c)]
    refine hin w hw (mem_cube_iff_norm_sub_lt.2 ?_)
    change ‖c + latticePt o w - (c + latticePt o w)‖ < _
    rw [sub_self, norm_zero]
    positivity
  have hle' : ((T.filter fun w ↦ ¬ cube (c + latticePt o w) (o + 1) ⊆ cube c e).card : ℝ) +
      (2 * h + 1) ^ d ≤ (2 * h + 3) ^ d := by
    rw [hG, hcard] at hle
    exact_mod_cast hle
  have hN : (0 : ℝ) < 2 * h + 3 := by positivity
  have hB := one_add_mul_le_pow (a := -(2 / (2 * (h : ℝ) + 3))) (by
    have : 2 / (2 * (h : ℝ) + 3) ≤ 2 := div_le_self zero_le_two (by linarith [h.cast_nonneg (α := ℝ)])
    linarith only [this]) d
  have hB' := mul_le_mul_of_nonneg_left hB (pow_nonneg hN.le d)
  rw [← mul_pow, show (2 * (h : ℝ) + 3) * (1 + -(2 / (2 * h + 3))) = 2 * h + 1 by
    field_simp; ring] at hB'
  rw [zpow_neg, hz, hcard]
  push_cast
  have : 2 * (d : ℝ) * (2 * (h : ℝ) + 3)⁻¹ * (2 * h + 3) ^ d =
      (2 * h + 3) ^ d - (2 * h + 3) ^ d * (1 + d * -(2 / (2 * h + 3))) := by
    rw [div_eq_mul_inv]
    ring
  rw [this]
  linarith only [hle', hB']

/-! ### The fraction of leaves -/

open Classical in
/-- **Lemma 5.6, (i).** Let `s_0 ≥ ⋯ ≥ s_n ≥ m` and `s_{j+1} ≤ o_j ≤ s_j - D`. Among the cells of
scale `m` of `3^{s_0} u + □_{s_0}`, with centres `x`, the fraction of those for which at least `r` of
the enlarged cells `x_I + □_{o_j + 1}`, `I ∋ x` of scale `o_j`, `j < n`, are not contained in the
cell of scale `s_j` which contains `x` is at most `2^n (2d 3^{-D})^r`. -/
theorem cellAvg_outer_layers_le [NeZero d] {n D : ℕ} {m : ℤ} {s o : ℕ → ℤ}
    (hso : ∀ j < n, s (j + 1) ≤ o j) (hos : ∀ j < n, o j ≤ s j - D) (hm : m ≤ s n)
    (u : Fin d → ℤ) (r : ℕ) :
    (cellAvg (cellIndex d m (s 0)) fun y ↦
      if r ≤ ((Finset.range n).filter fun j ↦
        ¬ cube (latticePt (o j) (cellOf (o j) (latticePt (s 0) u + latticePt m y))) (o j + 1) ⊆
          cube (latticePt (s j) (cellOf (s j) (latticePt (s 0) u + latticePt m y))) (s j)).card
      then (1 : ℝ) else 0) ≤ 2 ^ n * (2 * d * (3 : ℝ) ^ (-(D : ℤ))) ^ r := by
  set p : ℝ := 2 * d * (3 : ℝ) ^ (-(D : ℤ)) with hp
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  have hp0 : 0 < p := by positivity
  have hS := finite_cellIndex d m (s 0)
  rcases le_or_gt 1 p with hp1 | hp1
  · refine (dpair_cellAvg_mono hS (g := fun _ ↦ 1) fun y ↦ ite_le_one le_rfl zero_le_one).trans ?_
    exact (IntermittentField.zdiss_cellAvg_const_le hS zero_le_one).trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (one_le_pow₀ hp1))
  have hs (j : ℕ) (hj : j < n) : s (j + 1) ≤ s j := by linarith [hso j hj, hos j hj]
  let B (j : ℕ) (v : Fin d → ℤ) : Prop :=
    ¬ cube (latticePt (o j) (cellOf (o j) (latticePt (s (j + 1)) v))) (o j + 1) ⊆
      cube (latticePt (s j) (cellOf (s j) (latticePt (s (j + 1)) v))) (s j)
  have hlevel (j : ℕ) (hj : j < n) (u : Fin d → ℤ) :
      (cellAvg (cellIndex d (s (j + 1)) (s j)) fun w ↦
        if B j ((fun i ↦ (3 : ℤ) ^ (s j - s (j + 1)).toNat * u i) + w.1) then p⁻¹ else 1) ≤ 2 := by
    have hoj : o j ≤ s j := by linarith [hos j hj]
    simp only [B, ← Cells.latticePt_add_latticePt (hs j hj)]
    rw [avg_leaves_eq (hso j hj) hoj fun x ↦ if ¬ cube (latticePt (o j) (cellOf (o j) x)) (o j + 1) ⊆
      cube (latticePt (s j) (cellOf (s j) x)) (s j) then p⁻¹ else 1]
    have hO := finite_cellIndex d (o j) (s j)
    refine (dpair_cellAvg_mono hO (g := fun w ↦ if ¬ cube (latticePt (s j) u + latticePt (o j) w.1)
      (o j + 1) ⊆ cube (latticePt (s j) u) (s j) then p⁻¹ else 1) fun w ↦ ?_).trans ?_
    · have hv := Cells.latticePt_add_latticePt hoj u w.1
      set v := (fun i ↦ (3 : ℤ) ^ (s j - o j).toNat * u i) + w.1
      refine (dpair_cellAvg_mono (finite_cellIndex d _ _) (g := fun _ ↦
        if ¬ cube (latticePt (s j) u + latticePt (o j) w.1) (o j + 1) ⊆ cube (latticePt (s j) u) (s j)
          then p⁻¹ else 1) fun y ↦ ?_).trans
        (IntermittentField.zdiss_cellAvg_const_le (finite_cellIndex d _ _) (ite_nonneg (by positivity) zero_le_one))
      rw [← gnsplit_cellOf_cellOf hoj (latticePt (o j) v + _), cellOf_leaf v y.2, ← hv,
        cellOf_leaf u w.2]
    · rw [Corollaries.LLN.cellAvg_eq_sum hO fun w ↦ if ¬ cube (latticePt (s j) u + latticePt (o j) w)
        (o j + 1) ⊆ cube (latticePt (s j) u) (s j) then p⁻¹ else 1]
      refine div_le_of_le_mul₀ (Nat.cast_nonneg _) zero_le_two ?_
      have hc := card_outer_le hoj (latticePt (s j) u)
      have hle : 2 * d * (3 : ℝ) ^ (-(s j - o j)) ≤ p :=
        mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by linarith [hos j hj]))
          (by positivity)
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
        two_mul]
      refine add_le_add ?_ (Nat.cast_le.2 (Finset.card_filter_le _ _))
      rw [← div_eq_mul_inv, div_le_iff₀ hp0, mul_comm _ p]
      exact hc.trans (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _))
  have hmain := avg_prod_le (inv_nonneg.2 hp0.le) zero_le_two n s B hs hm hlevel u
  rw [mul_comm]
  refine (dpair_cellAvg_mono hS (g := fun y ↦ p ^ r * ∏ j ∈ Finset.range n,
    if B j (cellOf (s (j + 1)) (latticePt (s 0) u + latticePt m y)) then p⁻¹ else 1)
    fun y ↦ ?_).trans ?_
  · have hB (j : ℕ) (hj : j ∈ Finset.range n) :
        B j (cellOf (s (j + 1)) (latticePt (s 0) u + latticePt m y)) ↔
          ¬ cube (latticePt (o j) (cellOf (o j) (latticePt (s 0) u + latticePt m y))) (o j + 1) ⊆
            cube (latticePt (s j) (cellOf (s j) (latticePt (s 0) u + latticePt m y))) (s j) := by
      have hj := Finset.mem_range.1 hj
      simp only [B, gnsplit_cellOf_cellOf (hso j hj), gnsplit_cellOf_cellOf (hs j hj)]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Finset.filter_congr hB]
    split_ifs with h
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ ((one_le_inv₀ hp0).2 hp1.le) h) (by positivity))
      rw [← mul_pow, mul_inv_cancel₀ hp0.ne', one_pow]
    · positivity
  · rw [dpair_cellAvg_const_mul hS]
    exact mul_le_mul_of_nonneg_left hmain (by positivity)

end ScalarMultifractal.ExceptionalLeaves
