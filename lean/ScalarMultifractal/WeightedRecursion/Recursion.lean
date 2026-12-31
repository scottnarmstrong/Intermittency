module

public import ScalarMultifractal.WeightedRecursion.Defs
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.ChainA.Cubes
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import IntermittentField.Corollaries.DissPair.Lin
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Genealogy.Descent.Startup
import IntermittentField.Variance.Main.Cells
import QuenchedIntermittency.Lower.Bad.NestedGeometry
import ScalarMultifractal.Cells.Cover
import ScalarMultifractal.WeightedRecursion.Averages

/-! # The recursion over the blocks for one shift (Lemma 5.4)

Source: `sections/05-dimension.tex:196-209`. Let `y_Q = ⨍_Q f` for a function `f ≥ 0` on the root
cell `I₀`, fix the shift `ι`, and let `G j v` be a property of the cells `I'` of scale `l'_j` which
implies the condition (i) and the contraction `⨍_{Q ⊆ I'} y_Q^q ≤ ρ' y_{V'}^q`, where `V'` is the
cube of scale `l_j` with the centre of `I'`. Then the average over the leaves `P` of
`ρ^{-g(P)} y_P^q`, `ρ = 3^d ρ'`, is at most `2^{K-2} y_{I₀}^q`: the averages `W_j` of the weights
`ρ^{-g(I)} y_I^q` over the cells of scale `l_j` satisfy `W_{j+1} ≤ 2 W_j`. -/

public section

open MeasureTheory Homogenization AnomalousScaling IntermittentField

namespace ScalarMultifractal.WeightedRecursion

variable {d : ℕ}

open Classical in
/-- `g_j(x)`: the number of the indices `1 ≤ i < j` with `G i` for the ancestor of scale `l'_i`. -/
private noncomputable def count (G : ℕ → (Fin d → ℤ) → Prop) (n0 : ℤ) (b Mb ι j : ℕ)
    (x : Vec d) : ℕ :=
  {i ∈ Finset.Ico 1 j | G i (cellOf (innerScale n0 b Mb ι i) x)}.card

/-- The weight `ρ^{-g_j(I)} y_I^q` of the cell `I` of scale `l_j` with centre `x`. -/
private noncomputable def weight (G : ℕ → (Fin d → ℤ) → Prop) (n0 : ℤ) (b Mb ι : ℕ) (f : Vec d → ℝ)
    (ρ q : ℝ) (j : ℕ) (x : Vec d) : ℝ :=
  ρ⁻¹ ^ count G n0 b Mb ι j x * volumeAverage (cube x (outerScale n0 Mb ι j)) f ^ q

open Classical in
private theorem count_congr (G : ℕ → (Fin d → ℤ) → Prop) {n0 : ℤ} {b Mb ι j : ℕ} {x x' : Vec d}
    (h : ∀ i ∈ Finset.Ico 1 j,
      cellOf (innerScale n0 b Mb ι i) x = cellOf (innerScale n0 b Mb ι i) x') :
    count G n0 b Mb ι j x = count G n0 b Mb ι j x' :=
  congrArg Finset.card (Finset.filter_congr fun i hi ↦ by rw [h i hi])

open Classical in
private theorem count_succ (G : ℕ → (Fin d → ℤ) → Prop) (n0 : ℤ) (b Mb ι : ℕ) {j : ℕ} (hj : 1 ≤ j)
    (x : Vec d) : count G n0 b Mb ι (j + 1) x =
      count G n0 b Mb ι j x + if G j (cellOf (innerScale n0 b Mb ι j) x) then 1 else 0 := by
  rw [count, count, ← Finset.insert_Ico_right_eq_Ico_add_one hj, Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- The points of a cell of scale `l_j` have the same ancestors `Q'_i`, `i < j`. -/
private theorem count_eq_of_mem (G : ℕ → (Fin d → ℤ) → Prop) {n0 n : ℤ} {b Mb ι j : ℕ}
    (hn : ∀ i < j, n ≤ innerScale n0 b Mb ι i) {v : Fin d → ℤ} {x : Vec d}
    (hx : x ∈ cube (latticePt n v) n) :
    count G n0 b Mb ι j x = count G n0 b Mb ι j (latticePt n v) :=
  count_congr G fun i hi ↦ cellOf_eq_of_mem_cell (hn i (Finset.mem_Ico.1 hi).2) hx

/-- **Condition (i) in the root cell.** If the cell `I'` of scale `l'_j` and index `v` lies in the
root cell and satisfies (i), then so does the cube `x_I + □_{l_j + 1}` around its ancestor `I`. -/
theorem IsInterior.subset_root {n0 : ℤ} {z : Fin d → ℤ} {b Mb ι j : ℕ} {v : Fin d → ℤ}
    (h : IsInterior n0 z b Mb ι j v)
    (hv : latticePt (innerScale n0 b Mb ι j) v ∈ cube (latticePt (-n0) z) (-n0)) :
    cube (latticePt (outerScale n0 Mb ι j)
      (cellOf (outerScale n0 Mb ι j) (latticePt (innerScale n0 b Mb ι j) v)))
      (outerScale n0 Mb ι j + 1) ⊆ cube (latticePt (-n0) z) (-n0) := by
  have hmid : innerScale n0 b Mb ι j ≤ outerScale n0 Mb ι j := by rw [innerScale]; lia
  have hroot : innerScale n0 b Mb ι (j - 1) ≤ -n0 := by
    have := outerScale_le n0 Mb ι (j - 1)
    rw [innerScale]; lia
  have hmem := h (TwoLevel.chainA_cube_subset _ (by lia) (QuenchedIntermittency.qilowB_lattice_mem_ancestor hmid v))
  rw [IsInterior] at h
  rw [enclosingCell] at h hmem
  split_ifs at h hmem
  · exact h
  · exact h.trans (Cells.cube_subset_of_mem hroot hv hmem)

/-- The leaves of one cell `I'` of scale `l'_j` in the cell `I` of scale `l_j` with index `w`: the
average of the new weights over the cells of `I'` is at most the average of the weights of the
neighbours of `I` in the root cell plus the weight of `I'`. -/
private theorem average_weight_le {n0 : ℤ} {z : Fin d → ℤ} {b Mdep ι : ℕ}
    {G : ℕ → (Fin d → ℤ) → Prop} {f : Vec d → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hint : IntegrableOn f (cube (latticePt (-n0) z) (-n0))) {q ρ' : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hρ' : 0 < ρ') {j : ℕ} (hj : 1 ≤ j)
    (hG : ∀ v, latticePt (innerScale n0 b (Mdep + b + 2) ι j) v ∈ cube (latticePt (-n0) z) (-n0) →
      G j v → IsInterior n0 z b (Mdep + b + 2) ι j v ∧
      (cellAvg (cellIndex d (outerScale n0 (Mdep + b + 2) ι (j + 1))
          (innerScale n0 b (Mdep + b + 2) ι j)) fun y ↦
        volumeAverage (cube (latticePt (innerScale n0 b (Mdep + b + 2) ι j) v +
          latticePt (outerScale n0 (Mdep + b + 2) ι (j + 1)) y)
          (outerScale n0 (Mdep + b + 2) ι (j + 1))) f ^ q) ≤
      ρ' * volumeAverage (cube (latticePt (innerScale n0 b (Mdep + b + 2) ι j) v)
        (outerScale n0 (Mdep + b + 2) ι j)) f ^ q)
    {w u : Fin d → ℤ}
    (hw : cube (latticePt (outerScale n0 (Mdep + b + 2) ι j) w) (outerScale n0 (Mdep + b + 2) ι j) ⊆
      cube (latticePt (-n0) z) (-n0))
    (hu : latticePt (innerScale n0 b (Mdep + b + 2) ι j) u ∈
      cube (latticePt (outerScale n0 (Mdep + b + 2) ι j) w) (outerScale n0 (Mdep + b + 2) ι j)) :
    (cellAvg (cellIndex d (outerScale n0 (Mdep + b + 2) ι (j + 1))
        (innerScale n0 b (Mdep + b + 2) ι j)) fun y ↦
      weight G n0 b (Mdep + b + 2) ι f (3 ^ d * ρ') q (j + 1)
        (latticePt (innerScale n0 b (Mdep + b + 2) ι j) u +
          latticePt (outerScale n0 (Mdep + b + 2) ι (j + 1)) y)) ≤
      (cellAvg (cellIndex d (outerScale n0 (Mdep + b + 2) ι j)
          (outerScale n0 (Mdep + b + 2) ι j + 1)) fun s ↦
        (cube (latticePt (-n0) z) (-n0)).indicator
          (weight G n0 b (Mdep + b + 2) ι f (3 ^ d * ρ') q j)
          (latticePt (outerScale n0 (Mdep + b + 2) ι j) w +
            latticePt (outerScale n0 (Mdep + b + 2) ι j) s)) +
      (3 ^ d * ρ')⁻¹ ^ count G n0 b (Mdep + b + 2) ι j (latticePt (outerScale n0 (Mdep + b + 2) ι j) w) *
        volumeAverage (cube (latticePt (innerScale n0 b (Mdep + b + 2) ι j) u)
          (innerScale n0 b (Mdep + b + 2) ι j)) f ^ q := by
  classical
  have hinner {i : ℕ} (hi : i < j) := outerScale_le_innerScale n0 b Mdep ι hi
  have hlow : outerScale n0 (Mdep + b + 2) ι (j + 1) ≤ innerScale n0 b (Mdep + b + 2) ι j :=
    outerScale_le_innerScale n0 b Mdep ι j.lt_succ_self
  have hmid : innerScale n0 b (Mdep + b + 2) ι j ≤ outerScale n0 (Mdep + b + 2) ι j := by
    rw [innerScale]; lia
  have hanti {i i' : ℕ} (hi : i ≤ i') : innerScale n0 b (Mdep + b + 2) ι i' ≤
      innerScale n0 b (Mdep + b + 2) ι i := by
    have := outerScale_anti n0 (Mdep + b + 2) ι hi
    rw [innerScale, innerScale]; lia
  have hint1 := IsInterior.eq_1 n0 z b (Mdep + b + 2) ι j u
  rw [enclosingCell] at hint1
  have hsubr := fun h : IsInterior n0 z b (Mdep + b + 2) ι j u ↦ h.subset_root (hw hu)
  rw [cellOf_eq_of_mem hu] at hsubr
  revert hG
  simp only [weight]
  generalize outerScale n0 (Mdep + b + 2) ι (j + 1) = m at *
  generalize hl : outerScale n0 (Mdep + b + 2) ι j = l at *
  intro hG
  set r := innerScale n0 b (Mdep + b + 2) ι j with hr
  set c := latticePt (-n0) z with hc
  set x := latticePt l w with hx
  set x' := latticePt r u with hx'
  have hρ : 0 < 3 ^ d * ρ' := by positivity
  have hind : 0 ≤ cellAvg (cellIndex d l (l + 1)) fun s ↦ (cube c (-n0)).indicator
      (weight G n0 b (Mdep + b + 2) ι f (3 ^ d * ρ') q j) (x + latticePt l s) := by
    refine dpair_cellAvg_nonneg (finite_cellIndex d l (l + 1)) fun s ↦ Set.indicator_nonneg
      (fun y _ ↦ ?_) _
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (compare_average_nonneg hf) q)
  -- the count on the cells of `I'`
  have hcount (y : cellIndex d m r) : count G n0 b (Mdep + b + 2) ι (j + 1) (x' + latticePt m y) =
      count G n0 b (Mdep + b + 2) ι j x + if G j u then 1 else 0 := by
    have hy : x' + latticePt m y ∈ cube x' r := TwoLevel.two_window_grid_centre_mem_iff.2 y.2
    rw [count_succ G n0 b _ ι hj, ← hr, cellOf_eq_of_mem hy,
      count_eq_of_mem G (fun i hi ↦ hanti hi.le) hy, count_eq_of_mem G (fun i hi ↦ hinner hi) hu]
  simp only [hcount]
  -- the weight of the neighbours of `I`
  by_cases hgood : G j u
  · obtain ⟨hint2', hG⟩ := hG u (hw hu) hgood
    have hint2 := hint2'
    rw [hint1, cellOf_eq_of_mem hu] at hint2
    have hxmem : x ∈ cube x (l + 1) := by
      rw [mem_cube_iff_norm_sub_lt, sub_self, norm_zero]; positivity
    have hsub : cube x (l + 1) ⊆ cube c (-n0) := hsubr hint2'
    have hanc (s : cellIndex d l (l + 1)) : count G n0 b (Mdep + b + 2) ι j (x + latticePt l s) =
        count G n0 b (Mdep + b + 2) ι j x := by
      have hs := hint2 (TwoLevel.two_window_grid_centre_mem_iff.2 s.2)
      have hx0 := hint2 hxmem
      split_ifs at hs hx0 with h1
      · subst h1
        simp [count]
      · have hle (i : ℕ) (hi : i < j) := hanti (Nat.le_sub_one_of_lt hi)
        exact (count_eq_of_mem G hle hs).trans (count_eq_of_mem G hle hx0).symm
    have hN := volumeAverage_rpow_le_neighbours hq hf (cube_subset_cube_succ hu)
      (hint.mono_set hsub)
    have hsum : (3 ^ d * ρ')⁻¹ ^ count G n0 b (Mdep + b + 2) ι j x *
        cellAvg (cellIndex d l (l + 1)) (fun s ↦ volumeAverage (cube (x + latticePt l s) l) f ^ q) =
        cellAvg (cellIndex d l (l + 1)) fun s ↦ (cube c (-n0)).indicator
          (weight G n0 b (Mdep + b + 2) ι f (3 ^ d * ρ') q j) (x + latticePt l s) := by
      rw [← dpair_cellAvg_const_mul (finite_cellIndex d l (l + 1))]
      refine congrArg _ (funext fun s ↦ ?_)
      have hs : x + latticePt l s ∈ cube x (l + 1) :=
        TwoLevel.two_window_grid_centre_mem_iff.2 s.2
      refine Eq.trans ?_ (Set.indicator_of_mem (hsub hs) _).symm
      rw [weight, hl, hanc s]
    rw [ite_eq_left hgood, dpair_cellAvg_const_mul (finite_cellIndex d m r), ← hsum]
    refine le_add_of_le_of_nonneg ?_
      (mul_nonneg (by positivity) (Real.rpow_nonneg (compare_average_nonneg hf) q))
    rw [pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_mul_le_iff₀ hρ]
    refine (hG.trans (mul_le_mul_of_nonneg_left hN hρ'.le)).trans_eq (by ring)
  · rw [ite_eq_right hgood, add_zero, dpair_cellAvg_const_mul (finite_cellIndex d m r)]
    refine le_add_of_nonneg_of_le hind (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact cellAvg_volumeAverage_rpow_le hlow hq hf x'
      (hint.mono_set ((Cells.cube_subset_of_mem hmid hu (Cells.latticePt_mem_cube r u)).trans hw))

/-- The average `W_j` of the weights over the cells of scale `l_j` of the root cell satisfies
`W_{j+1} ≤ 2 W_j`. -/
private theorem average_weight_succ_le {n0 : ℤ} {z : Fin d → ℤ} {b Mdep ι : ℕ}
    {G : ℕ → (Fin d → ℤ) → Prop} {f : Vec d → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hint : IntegrableOn f (cube (latticePt (-n0) z) (-n0))) {q ρ' : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hρ' : 0 < ρ') {j : ℕ} (hj : 1 ≤ j)
    (hG : ∀ v, latticePt (innerScale n0 b (Mdep + b + 2) ι j) v ∈ cube (latticePt (-n0) z) (-n0) →
      G j v → IsInterior n0 z b (Mdep + b + 2) ι j v ∧
      (cellAvg (cellIndex d (outerScale n0 (Mdep + b + 2) ι (j + 1))
          (innerScale n0 b (Mdep + b + 2) ι j)) fun y ↦
        volumeAverage (cube (latticePt (innerScale n0 b (Mdep + b + 2) ι j) v +
          latticePt (outerScale n0 (Mdep + b + 2) ι (j + 1)) y)
          (outerScale n0 (Mdep + b + 2) ι (j + 1))) f ^ q) ≤
      ρ' * volumeAverage (cube (latticePt (innerScale n0 b (Mdep + b + 2) ι j) v)
        (outerScale n0 (Mdep + b + 2) ι j)) f ^ q) :
    (cellAvg (cellIndex d (outerScale n0 (Mdep + b + 2) ι (j + 1)) (-n0)) fun y ↦
      weight G n0 b (Mdep + b + 2) ι f (3 ^ d * ρ') q (j + 1)
        (latticePt (-n0) z + latticePt (outerScale n0 (Mdep + b + 2) ι (j + 1)) y)) ≤
      2 * cellAvg (cellIndex d (outerScale n0 (Mdep + b + 2) ι j) (-n0)) fun y ↦
        weight G n0 b (Mdep + b + 2) ι f (3 ^ d * ρ') q j
          (latticePt (-n0) z + latticePt (outerScale n0 (Mdep + b + 2) ι j) y) := by
  have hlow : outerScale n0 (Mdep + b + 2) ι (j + 1) ≤ innerScale n0 b (Mdep + b + 2) ι j :=
    outerScale_le_innerScale n0 b Mdep ι j.lt_succ_self
  have hmid : innerScale n0 b (Mdep + b + 2) ι j ≤ outerScale n0 (Mdep + b + 2) ι j := by
    rw [innerScale]; lia
  have htop := outerScale_le n0 (Mdep + b + 2) ι j
  have hρ : 0 < 3 ^ d * ρ' := by positivity
  have hw0 (x : Vec d) : 0 ≤ weight G n0 b (Mdep + b + 2) ι f (3 ^ d * ρ') q j x :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (compare_average_nonneg hf) q)
  rw [cellAvg_nested (hlow.trans hmid) htop, two_mul]
  refine le_trans ?_ (add_le_add_left (cellAvg_neighbours_le
    (m := outerScale n0 (Mdep + b + 2) ι j + 1) (latticePt (-n0) z) hw0) _)
  rw [← gndesc_cellAvg_add (finite_cellIndex d _ _)]
  refine dpair_cellAvg_mono (finite_cellIndex d _ _) fun i ↦ ?_
  -- the cell `I` with centre `x`
  obtain ⟨w, hw⟩ : ∃ w, latticePt (outerScale n0 (Mdep + b + 2) ι j) w =
      latticePt (-n0) z + latticePt (outerScale n0 (Mdep + b + 2) ι j) i :=
    ⟨_, latticePt_cellOf_centre htop z i⟩
  have hsub : cube (latticePt (outerScale n0 (Mdep + b + 2) ι j) w)
      (outerScale n0 (Mdep + b + 2) ι j) ⊆ cube (latticePt (-n0) z) (-n0) := by
    rw [hw]
    exact (cube_cellPartition htop (latticePt (-n0) z)).2.1 i.1 i.2
  rw [← hw, cellAvg_nested hlow hmid]
  have hS : 0 ≤ cellAvg (cellIndex d (outerScale n0 (Mdep + b + 2) ι j)
      (outerScale n0 (Mdep + b + 2) ι j + 1)) fun s ↦ (cube (latticePt (-n0) z) (-n0)).indicator
        (weight G n0 b (Mdep + b + 2) ι f (3 ^ d * ρ') q j)
        (latticePt (outerScale n0 (Mdep + b + 2) ι j) w +
          latticePt (outerScale n0 (Mdep + b + 2) ι j) s) :=
    dpair_cellAvg_nonneg (finite_cellIndex d _ _) fun s ↦ Set.indicator_nonneg (fun y _ ↦ hw0 y) _
  have hv (v : cellIndex d (innerScale n0 b (Mdep + b + 2) ι j)
      (outerScale n0 (Mdep + b + 2) ι j)) := by
    have hu := TwoLevel.two_window_grid_centre_mem_iff
      (z := latticePt (outerScale n0 (Mdep + b + 2) ι j) w).2 v.2
    change latticePt _ w + latticePt (innerScale n0 b (Mdep + b + 2) ι j) v.1 ∈ _ at hu
    rw [← latticePt_cellOf_centre hmid w v.1] at hu
    have h := average_weight_le hf hint hq hρ' hj hG hsub hu
    rw [latticePt_cellOf_centre hmid w v.1] at h
    exact h
  refine (dpair_cellAvg_mono (finite_cellIndex d _ _) hv).trans
    ((gndesc_cellAvg_add (finite_cellIndex d _ _) _ _).le.trans (add_le_add
      ((le_abs_self _).trans (crvar2_abs_cellAvg_le (finite_cellIndex d _ _) hS
        fun _ ↦ (abs_of_nonneg hS).le)) ?_))
  rw [dpair_cellAvg_const_mul (finite_cellIndex d _ _)]
  exact mul_le_mul_of_nonneg_left
    (cellAvg_volumeAverage_rpow_le hmid hq hf _ (hint.mono_set hsub)) (by positivity)

/-- The iteration of `W_{j+1} ≤ 2 W_j` from `W_1 ≤ y_{I₀}^q`. -/
private theorem average_weight_iterate {n0 : ℤ} {z : Fin d → ℤ} {b Mdep ι K : ℕ}
    {G : ℕ → (Fin d → ℤ) → Prop} {f : Vec d → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hint : IntegrableOn f (cube (latticePt (-n0) z) (-n0))) {q ρ' : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hρ' : 0 < ρ')
    (hG : ∀ j ∈ Finset.Icc 1 (K - 2), ∀ v,
      latticePt (innerScale n0 b (Mdep + b + 2) ι j) v ∈ cube (latticePt (-n0) z) (-n0) →
      G j v → IsInterior n0 z b (Mdep + b + 2) ι j v ∧
      (cellAvg (cellIndex d (outerScale n0 (Mdep + b + 2) ι (j + 1))
          (innerScale n0 b (Mdep + b + 2) ι j)) fun y ↦
        volumeAverage (cube (latticePt (innerScale n0 b (Mdep + b + 2) ι j) v +
          latticePt (outerScale n0 (Mdep + b + 2) ι (j + 1)) y)
          (outerScale n0 (Mdep + b + 2) ι (j + 1))) f ^ q) ≤
      ρ' * volumeAverage (cube (latticePt (innerScale n0 b (Mdep + b + 2) ι j) v)
        (outerScale n0 (Mdep + b + 2) ι j)) f ^ q) (j : ℕ) (hj : 1 ≤ j) :
    j ≤ K - 1 → (cellAvg (cellIndex d (outerScale n0 (Mdep + b + 2) ι j) (-n0)) fun y ↦
      weight G n0 b (Mdep + b + 2) ι f (3 ^ d * ρ') q j
        (latticePt (-n0) z + latticePt (outerScale n0 (Mdep + b + 2) ι j) y)) ≤
      2 ^ (j - 1) * volumeAverage (cube (latticePt (-n0) z) (-n0)) f ^ q := by
  induction j, hj using Nat.le_induction with
  | base =>
    intro _
    simp only [weight, count, Finset.Ico_self, Finset.filter_empty, Finset.card_empty, pow_zero,
      one_mul, Nat.sub_self]
    exact cellAvg_volumeAverage_rpow_le (outerScale_le _ _ _ _) hq hf _ hint
  | succ j hj ih =>
    intro hjK
    refine (average_weight_succ_le hf hint hq hρ' hj
      (hG j (Finset.mem_Icc.2 ⟨hj, by lia⟩))).trans ?_
    refine (mul_le_mul_of_nonneg_left (ih (by lia)) zero_le_two).trans_eq ?_
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hj, Nat.add_sub_cancel]

/-- From the cells of scale `l_j` to those of a smaller scale `n`: the average of the powers with
the weights of their ancestors of scale `l_j` is at most `W_j`. -/
private theorem average_count_le {n0 : ℤ} {z : Fin d → ℤ} {b Mdep ι : ℕ}
    {G : ℕ → (Fin d → ℤ) → Prop} {f : Vec d → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hint : IntegrableOn f (cube (latticePt (-n0) z) (-n0))) {q ρ' : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hρ' : 0 < ρ') {n : ℤ} {j : ℕ}
    (hn : n ≤ outerScale n0 (Mdep + b + 2) ι j) :
    (cellAvg (cellIndex d n (-n0)) fun y ↦
      (3 ^ d * ρ')⁻¹ ^ count G n0 b (Mdep + b + 2) ι j (latticePt (-n0) z + latticePt n y) *
        volumeAverage (cube (latticePt (-n0) z + latticePt n y) n) f ^ q) ≤
      cellAvg (cellIndex d (outerScale n0 (Mdep + b + 2) ι j) (-n0)) fun y ↦
        weight G n0 b (Mdep + b + 2) ι f (3 ^ d * ρ') q j
          (latticePt (-n0) z + latticePt (outerScale n0 (Mdep + b + 2) ι j) y) := by
  have hρ : 0 < 3 ^ d * ρ' := by positivity
  have htop := outerScale_le n0 (Mdep + b + 2) ι j
  rw [cellAvg_nested hn htop fun x ↦ (3 ^ d * ρ')⁻¹ ^ count G n0 b (Mdep + b + 2) ι j x *
    volumeAverage (cube x n) f ^ q]
  refine dpair_cellAvg_mono (finite_cellIndex d _ _) fun i ↦ ?_
  have hcount (y : cellIndex d n (outerScale n0 (Mdep + b + 2) ι j)) :
      count G n0 b (Mdep + b + 2) ι j (latticePt (-n0) z +
        latticePt (outerScale n0 (Mdep + b + 2) ι j) i + latticePt n y) =
      count G n0 b (Mdep + b + 2) ι j
        (latticePt (-n0) z + latticePt (outerScale n0 (Mdep + b + 2) ι j) i) := by
    rw [← latticePt_cellOf_centre htop z i]
    exact count_eq_of_mem G (fun i hi ↦ outerScale_le_innerScale n0 b Mdep ι hi)
      (TwoLevel.two_window_grid_centre_mem_iff.2 y.2)
  simp only [hcount]
  rw [dpair_cellAvg_const_mul (finite_cellIndex d _ _)]
  refine mul_le_mul_of_nonneg_left
    (cellAvg_volumeAverage_rpow_le hn hq hf _ (hint.mono_set ?_)) (by positivity)
  exact (cube_cellPartition htop (latticePt (-n0) z)).2.1 i.1 i.2

open Classical in
/-- **The weighted recursion for one shift.** Let `f ≥ 0` be integrable on the root cell `I₀`, and
suppose that every cell `I'` of scale `l'_j` of `I₀`, `1 ≤ j ≤ K - 2`, with the property `G j`
satisfies the condition (i) and `⨍_{Q ⊆ I'} y_Q^q ≤ ρ' y_{V'}^q`, where `y_Q = ⨍_Q f` and `V'` is
the cube of scale `l_j` with the centre of `I'`. Then the average over the cells `P` of `I₀` of a
scale `n ≤ l_{K-1}` of `ρ^{-g(P)} y_P^q`, `ρ = 3^d ρ'`, is at most `2^{K-2} y_{I₀}^q`. -/
theorem average_leaves_le {n0 : ℤ} {z : Fin d → ℤ} {b Mdep ι K : ℕ}
    {G : ℕ → (Fin d → ℤ) → Prop} {f : Vec d → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hint : IntegrableOn f (cube (latticePt (-n0) z) (-n0))) {q ρ' : ℝ}
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hρ' : 0 < ρ') (hK : 2 ≤ K)
    (hG : ∀ j ∈ Finset.Icc 1 (K - 2), ∀ v,
      latticePt (innerScale n0 b (Mdep + b + 2) ι j) v ∈ cube (latticePt (-n0) z) (-n0) →
      G j v → IsInterior n0 z b (Mdep + b + 2) ι j v ∧
      (cellAvg (cellIndex d (outerScale n0 (Mdep + b + 2) ι (j + 1))
          (innerScale n0 b (Mdep + b + 2) ι j)) fun y ↦
        volumeAverage (cube (latticePt (innerScale n0 b (Mdep + b + 2) ι j) v +
          latticePt (outerScale n0 (Mdep + b + 2) ι (j + 1)) y)
          (outerScale n0 (Mdep + b + 2) ι (j + 1))) f ^ q) ≤
      ρ' * volumeAverage (cube (latticePt (innerScale n0 b (Mdep + b + 2) ι j) v)
        (outerScale n0 (Mdep + b + 2) ι j)) f ^ q)
    {n : ℤ} (hn : n ≤ outerScale n0 (Mdep + b + 2) ι (K - 1)) :
    (cellAvg (cellIndex d n (-n0)) fun y ↦
      (3 ^ d * ρ')⁻¹ ^ {j ∈ Finset.Icc 1 (K - 2) | G j (cellOf (innerScale n0 b (Mdep + b + 2) ι j)
          (latticePt (-n0) z + latticePt n y))}.card *
        volumeAverage (cube (latticePt (-n0) z + latticePt n y) n) f ^ q) ≤
      2 ^ (K - 2) * volumeAverage (cube (latticePt (-n0) z) (-n0)) f ^ q := by
  have hlast := average_weight_iterate hf hint hq hρ' hG (K - 1) (by lia) le_rfl
  rw [show K - 1 - 1 = K - 2 by lia] at hlast
  refine le_trans ?_ hlast
  -- from the scale `l_{K-1}` to the leaves
  have hIcc : Finset.Icc 1 (K - 2) = Finset.Ico 1 (K - 1) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; lia
  rw [hIcc]
  exact average_count_le hf hint hq hρ' hn

end ScalarMultifractal.WeightedRecursion
