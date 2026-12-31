module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
public import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Defs.Box

/-! # Boxes of the pair set `A(P)` (Corollary 3.9(b), `06:142`)

For a cube `P = x + □_n` and `n' ≤ n`, the children are the cubes `Q_a = x + 3^{n'} a + □_{n'}`,
`a ∈ cellIndex d n' n`. A box `Q_a × Q_{a'}` lies in `A(P)` when `3^{n'}|a - a'|_∞` is well inside
`[3^n/4, 3·3^n/4]` (`dpairLow`), and meets `A(P)` only if it is not far outside (`dpairHigh`).
-/

public section

open MeasureTheory Homogenization
open AnomalousScaling

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The pair set `A(P)` of Corollary 3.9(b) for `P = x + □_n`. -/
@[expose] def dpairA (x : Vec d) (n : ℤ) : Set (Vec d × Vec d) :=
  {z | z.1 ∈ cube x n ∧ z.2 ∈ cube x n ∧ (1 / 4 : ℝ) * (3 : ℝ) ^ n ≤ ‖z.1 - z.2‖ ∧
    ‖z.1 - z.2‖ ≤ (3 / 4 : ℝ) * (3 : ℝ) ^ n}

/-- The sup-distance of two lattice indices. -/
@[expose] def dpairDist (a a' : Fin d → ℤ) : ℝ := ‖fun i ↦ ((a i : ℝ) - (a' i : ℝ))‖

/-- The child cube `Q_a = x + 3^{n'} a + □_{n'}`. -/
@[expose] def dpairQ (x : Vec d) (n' : ℤ) (a : Fin d → ℤ) : Set (Vec d) :=
  cube (x + latticePt n' a) n'

/-- The index set `cellIndex d n' n` of the children, as a finset. -/
@[expose] def dpairIdx (d : ℕ) (n n' : ℤ) : Finset (Fin d → ℤ) := (finite_cellIndex d n' n).toFinset

open Classical in
/-- The pairs of children whose box lies in `A(P)` (`A^-(P)`). -/
@[expose] def dpairLow (d : ℕ) (n n' : ℤ) : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
  (dpairIdx d n n' ×ˢ dpairIdx d n n').filter fun p ↦
    (1 / 4 : ℝ) * (3 : ℝ) ^ n ≤ (3 : ℝ) ^ n' * (dpairDist p.1 p.2 - 1) ∧
      (3 : ℝ) ^ n' * (dpairDist p.1 p.2 + 1) ≤ (3 / 4 : ℝ) * (3 : ℝ) ^ n

open Classical in
/-- The pairs of children whose box may meet `A(P)` (`A^+(P)`). -/
@[expose] def dpairHigh (d : ℕ) (n n' : ℤ) : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
  (dpairIdx d n n' ×ˢ dpairIdx d n n').filter fun p ↦
    (3 : ℝ) ^ n' * (dpairDist p.1 p.2 - 1) < (3 / 4 : ℝ) * (3 : ℝ) ^ n ∧
      (1 / 4 : ℝ) * (3 : ℝ) ^ n < (3 : ℝ) ^ n' * (dpairDist p.1 p.2 + 1)

/-- Points of two children are at sup-distance `3^{n'} |a - a'|_∞` up to an error `3^{n'}`. -/
theorem dpair_norm_sub_mem {x : Vec d} {n' : ℤ} {a a' : Fin d → ℤ} {u u' : Vec d}
    (hu : u ∈ dpairQ x n' a) (hu' : u' ∈ dpairQ x n' a') :
    |‖u - u'‖ - (3 : ℝ) ^ n' * dpairDist a a'| < (3 : ℝ) ^ n' := by
  have h1 := mem_cube_iff_norm_sub_lt.1 hu
  have h2 := mem_cube_iff_norm_sub_lt.1 hu'
  have hs : (0 : ℝ) < (3 : ℝ) ^ n' := zpow_pos (by norm_num) _
  have hc : ‖latticePt n' a - latticePt n' a'‖ = (3 : ℝ) ^ n' * dpairDist a a' := by
    have : latticePt n' a - latticePt n' a' =
        (3 : ℝ) ^ n' • fun i ↦ ((a i : ℝ) - (a' i : ℝ)) := by
      ext i; simp [latticePt, mul_sub]
    rw [this, norm_smul, Real.norm_of_nonneg hs.le]; rfl
  have h3 : ‖(u - u') - (latticePt n' a - latticePt n' a')‖ < (3 : ℝ) ^ n' := by
    have : (u - u') - (latticePt n' a - latticePt n' a') =
        (u - (x + latticePt n' a)) - (u' - (x + latticePt n' a')) := by abel
    rw [this]
    calc _ ≤ ‖u - (x + latticePt n' a)‖ + ‖u' - (x + latticePt n' a')‖ := norm_sub_le _ _
      _ < _ := by linarith
  rw [← hc]
  exact lt_of_le_of_lt (abs_norm_sub_norm_le _ _) h3

theorem mem_dpairIdx {n n' : ℤ} {a : Fin d → ℤ} : a ∈ dpairIdx d n n' ↔ a ∈ cellIndex d n' n := by
  simp [dpairIdx]

theorem measurableSet_dpairQ (x : Vec d) (n' : ℤ) (a : Fin d → ℤ) : MeasurableSet (dpairQ x n' a) :=
  measurableSet_cube _ _

theorem dpairQ_subset {x : Vec d} {n n' : ℤ} (hn : n' ≤ n) {a : Fin d → ℤ}
    (ha : a ∈ dpairIdx d n n') : dpairQ x n' a ⊆ cube x n :=
  (cube_cellPartition hn x).2.1 a (mem_dpairIdx.1 ha)

/-- The boxes `Q_a × Q_{a'}` are pairwise disjoint. -/
theorem dpair_boxes_disjoint (x : Vec d) {n n' : ℤ} (hn : n' ≤ n) :
    Set.PairwiseDisjoint (↑(dpairIdx d n n' ×ˢ dpairIdx d n n') : Set ((Fin d → ℤ) × (Fin d → ℤ)))
      fun p ↦ dpairQ x n' p.1 ×ˢ dpairQ x n' p.2 := by
  intro p hp q hq hpq
  simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp hq
  have hd := (cube_cellPartition hn x).1
  rw [Function.onFun, Set.disjoint_left]
  rintro z ⟨h1, h2⟩ ⟨h3, h4⟩
  by_cases h : p.1 = q.1
  · have h' : p.2 ≠ q.2 := fun h' ↦ hpq (Prod.ext h h')
    exact Set.disjoint_left.1 (hd (mem_dpairIdx.1 hp.2) (mem_dpairIdx.1 hq.2) h') h2 h4
  · exact Set.disjoint_left.1 (hd (mem_dpairIdx.1 hp.1) (mem_dpairIdx.1 hq.1) h) h1 h3

/-- The boxes cover `P × P` up to a null set. -/
theorem dpair_boxes_cover (x : Vec d) {n n' : ℤ} (hn : n' ≤ n) :
    volume ((cube x n ×ˢ cube x n) \ ⋃ p ∈ dpairIdx d n n' ×ˢ dpairIdx d n n',
      dpairQ x n' p.1 ×ˢ dpairQ x n' p.2) = 0 := by
  have hU : ⋃ p ∈ dpairIdx d n n' ×ˢ dpairIdx d n n', dpairQ x n' p.1 ×ˢ dpairQ x n' p.2 =
      (⋃ a ∈ dpairIdx d n n', dpairQ x n' a) ×ˢ (⋃ a ∈ dpairIdx d n n', dpairQ x n' a) := by
    ext z; simp only [Set.mem_iUnion, Finset.mem_product, Set.mem_prod, exists_prop]
    constructor
    · rintro ⟨p, ⟨h1, h2⟩, h3, h4⟩; exact ⟨⟨p.1, h1, h3⟩, p.2, h2, h4⟩
    · rintro ⟨⟨a, h1, h3⟩, a', h2, h4⟩; exact ⟨(a, a'), ⟨h1, h2⟩, h3, h4⟩
  have hae := (cube_cellPartition hn x).2.2
  have hnull : volume (cube x n \ ⋃ a ∈ dpairIdx d n n', dpairQ x n' a) = 0 := by
    have := (ae_eq_set.1 hae).1
    convert this using 3
    ext z; simp [dpairIdx, dpairQ, latticePt]
  rw [hU]
  set U := ⋃ a ∈ dpairIdx d n n', dpairQ x n' a
  refine measure_mono_null (t := ((cube x n \ U) ×ˢ cube x n) ∪ (cube x n ×ˢ (cube x n \ U)))
    ?_ (measure_union_null ?_ ?_)
  · rintro ⟨u, u'⟩ ⟨⟨h1, h2⟩, h3⟩
    by_cases hu : u ∈ U
    · exact Or.inr ⟨h1, h2, fun hu' ↦ h3 ⟨hu, hu'⟩⟩
    · exact Or.inl ⟨⟨h1, hu⟩, h2⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, hnull, zero_mul]
  · rw [Measure.volume_eq_prod, Measure.prod_prod, hnull, mul_zero]

/-- The shell `{z : z.1 ∈ P, | |z.1 - z.2| - t | < 2 s}`. -/
@[expose] def dpairShell (x : Vec d) (n : ℤ) (t s : ℝ) : Set (Vec d × Vec d) :=
  {z | z.1 ∈ cube x n ∧ |‖z.1 - z.2‖ - t| < 2 * s}

theorem dpair_box_subset_A {x : Vec d} {n n' : ℤ} (hn : n' ≤ n) {p : (Fin d → ℤ) × (Fin d → ℤ)}
    (hp : p ∈ dpairLow d n n') {z : Vec d × Vec d} (hz : z ∈ dpairQ x n' p.1 ×ˢ dpairQ x n' p.2) :
    z ∈ dpairA x n := by
  classical
  simp only [dpairLow, Finset.mem_filter, Finset.mem_product] at hp
  obtain ⟨⟨h1, h2⟩, hl, hu⟩ := hp
  have h := abs_lt.1 (dpair_norm_sub_mem hz.1 hz.2)
  exact ⟨dpairQ_subset hn h1 hz.1, dpairQ_subset hn h2 hz.2, by linarith [h.1, h.2],
    by linarith [h.1, h.2]⟩

theorem dpair_mem_high {x : Vec d} {n n' : ℤ} {p : (Fin d → ℤ) × (Fin d → ℤ)}
    (hp : p ∈ dpairIdx d n n' ×ˢ dpairIdx d n n') {z : Vec d × Vec d}
    (hz : z ∈ dpairQ x n' p.1 ×ˢ dpairQ x n' p.2) (hA : z ∈ dpairA x n) : p ∈ dpairHigh d n n' := by
  classical
  have h := abs_lt.1 (dpair_norm_sub_mem hz.1 hz.2)
  obtain ⟨-, -, h3, h4⟩ := hA
  simp only [dpairHigh, Finset.mem_filter]
  exact ⟨hp, by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

theorem dpair_box_subset_shell {x : Vec d} {n n' : ℤ} (hn : n' ≤ n)
    {p : (Fin d → ℤ) × (Fin d → ℤ)} (hp : p ∈ dpairHigh d n n') (hp' : p ∉ dpairLow d n n')
    {z : Vec d × Vec d} (hz : z ∈ dpairQ x n' p.1 ×ˢ dpairQ x n' p.2) :
    z ∈ dpairShell x n ((1 / 4 : ℝ) * (3 : ℝ) ^ n) ((3 : ℝ) ^ n') ∪
      dpairShell x n ((3 / 4 : ℝ) * (3 : ℝ) ^ n) ((3 : ℝ) ^ n') := by
  classical
  have hs : (0 : ℝ) < (3 : ℝ) ^ n' := zpow_pos (by norm_num) _
  have h := abs_lt.1 (dpair_norm_sub_mem hz.1 hz.2)
  simp only [dpairHigh, Finset.mem_filter] at hp
  have hP : p ∈ dpairIdx d n n' ×ˢ dpairIdx d n n' := hp.1
  have hmem : z.1 ∈ cube x n := dpairQ_subset hn (Finset.mem_product.1 hP).1 hz.1
  have hnl : ¬ ((1 / 4 : ℝ) * (3 : ℝ) ^ n ≤ (3 : ℝ) ^ n' * (dpairDist p.1 p.2 - 1) ∧
      (3 : ℝ) ^ n' * (dpairDist p.1 p.2 + 1) ≤ (3 / 4 : ℝ) * (3 : ℝ) ^ n) := by
    intro hh; exact hp' (by simp only [dpairLow, Finset.mem_filter]; exact ⟨hP, hh⟩)
  obtain ⟨-, hlo, hhi⟩ := hp
  by_cases hA : (3 : ℝ) ^ n' * (dpairDist p.1 p.2 - 1) < (1 / 4 : ℝ) * (3 : ℝ) ^ n
  · exact Or.inl ⟨hmem, abs_lt.2 ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩⟩
  · have hB : (3 / 4 : ℝ) * (3 : ℝ) ^ n < (3 : ℝ) ^ n' * (dpairDist p.1 p.2 + 1) := by
      by_contra hc; exact hnl ⟨not_lt.1 hA, not_lt.1 hc⟩
    exact Or.inr ⟨hmem, abs_lt.2 ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩⟩

end

end IntermittentField
