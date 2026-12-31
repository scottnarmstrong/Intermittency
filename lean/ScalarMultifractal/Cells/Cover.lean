module

public import ScalarMultifractal.Cells.Family
public import ScalarMultifractal.Frozen.Defs.addressCell
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Frozen.cellOf_eq_of_mem
import IntermittentField.Zero.Dissipation.Sandwich
import Mathlib.Topology.MetricSpace.Thickening

/-! # Closed cells, addresses and cells near a compact set (Section 2)

Source: `sections/01-setting.tex:7, 24-28`, `sections/10-typical.tex:30`. The closed cells of one
scale cover the closed cube; a point on no cell face has a cell `Q_n(x)` of every scale, and these
cells decrease and shrink to the point; the enlarged cells of small scale which meet a compact
subset of an open set lie in the open set. -/

public section

open Homogenization AnomalousScaling IntermittentField

namespace ScalarMultifractal.Cells

variable {d : ℕ}

/-- The part of `V` outside its cells of scale `n` lies on the faces of the cells. -/
theorem sdiff_cubeCells_subset_frontier (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k) :
    cube (latticePt k z) k \ ⋃ Q ∈ cubeCells z k n h, Q ⊆
      ⋃ Q ∈ cubeCells z k n h, frontier Q := by
  intro x hx
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 (zdiss_sdiff_subset_frontier (latticePt k z) h ⟨hx.1,
    fun hc ↦ hx.2 <| by
      obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.1 hc
      exact Set.mem_biUnion (mem_cubeCells.2 ⟨a, mem_dpairIdx.1 ha, rfl⟩) hxa⟩)
  exact Set.mem_biUnion (mem_cubeCells.2 ⟨a, mem_dpairIdx.1 ha, rfl⟩) hxa

/-- The closed cells of scale `n` cover the closed cube. -/
theorem closure_cube_subset_biUnion_closure (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k) :
    closure (cube (latticePt k z) k) ⊆ ⋃ Q ∈ cubeCells z k n h, closure Q := by
  refine closure_minimal (fun x hx ↦ ?_)
    ((cubeCells z k n h).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure)
  by_cases hU : x ∈ ⋃ Q ∈ cubeCells z k n h, Q
  · exact Set.biUnion_mono subset_rfl (fun _ _ ↦ subset_closure) hU
  · exact Set.biUnion_mono subset_rfl (fun _ _ ↦ frontier_subset_closure)
      (sdiff_cubeCells_subset_frontier z k n h ⟨hx, hU⟩)

/-- Every point lies in the closed cell of each scale with index `cellOf n x`. -/
theorem mem_closure_cube_cellOf (n : ℤ) (x : Vec d) :
    x ∈ closure (cube (latticePt n (cellOf n x)) n) := by
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  rw [Dimension.closure_cube_eq, mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have h := mul_le_mul_of_nonneg_left (abs_sub_round (x i / (3 : ℝ) ^ n)) h3.le
  rw [← abs_of_pos h3, ← abs_mul, abs_of_pos h3, mul_sub, mul_div_cancel₀ _ h3.ne'] at h
  simpa [latticePt, cellOf, div_eq_mul_inv] using h

/-- A point on no face of scale `n` lies in an open cell of scale `n`. -/
theorem exists_mem_cube_of_notMem_frontier {n : ℤ} {x : Vec d}
    (hx : ∀ z : Fin d → ℤ, x ∉ frontier (cube (latticePt n z) n)) :
    ∃ z : Fin d → ℤ, x ∈ cube (latticePt n z) n := by
  refine ⟨cellOf n x, of_not_not fun hc ↦ hx (cellOf n x) ?_⟩
  rw [(cube_isDomain _ _).1.frontier_eq]
  exact ⟨mem_closure_cube_cellOf n x, hc⟩

/-- `Q_n(x)` is the cell of scale `-n` which contains `x`. -/
theorem addressCell_eq {n : ℕ}
    (x : {x : Vec d // ∃ z : Fin d → ℤ, x ∈ cube (latticePt (-(n : ℤ)) z) (-(n : ℤ))})
    {z : Fin d → ℤ} (hz : x.1 ∈ cube (latticePt (-(n : ℤ)) z) (-(n : ℤ))) :
    addressCell n x = cube (latticePt (-(n : ℤ)) z) (-(n : ℤ)) := by
  rw [addressCell, cellOf_eq_of_mem hz]

/-- `x ∈ Q_n(x)`. -/
theorem mem_addressCell {n : ℕ}
    (x : {x : Vec d // ∃ z : Fin d → ℤ, x ∈ cube (latticePt (-(n : ℤ)) z) (-(n : ℤ))}) :
    x.1 ∈ addressCell n x := by
  obtain ⟨z, hz⟩ := x.2
  rwa [addressCell_eq x hz]

/-- An open cell and a closed cell of the same scale with a common point are the same cell. -/
theorem index_eq_of_mem_closure {n : ℤ} {x : Vec d} {z v : Fin d → ℤ}
    (hz : x ∈ closure (cube (latticePt n z) n)) (hv : x ∈ cube (latticePt n v) n) : z = v :=
  let ⟨_, hy, hyz⟩ := mem_closure_iff.1 hz _ (cube_isDomain _ _).1 hv
  (cellOf_eq_of_mem hyz).symm.trans (cellOf_eq_of_mem hy)

/-- Two lattice cubes with a common point are nested. -/
theorem cube_subset_of_mem {j n : ℤ} (hn : n ≤ j) {x : Vec d} {w v : Fin d → ℤ}
    (hw : x ∈ cube (latticePt j w) j) (hv : x ∈ cube (latticePt n v) n) :
    cube (latticePt n v) n ⊆ cube (latticePt j w) j := by
  have hcl := closure_cube_subset_biUnion_closure w j n hn (subset_closure hw)
  obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.1 hcl
  obtain ⟨u, rfl, hu⟩ := mem_cubeCells_iff_subset.1 hQ
  rwa [index_eq_of_mem_closure hxQ hv] at hu

/-- For `x` in the lattice cube `V`, the cell `Q_n(x)` is a cell of `V`. -/
theorem addressCell_mem_cubeCells {n : ℕ}
    (x : {x : Vec d // ∃ z : Fin d → ℤ, x ∈ cube (latticePt (-(n : ℤ)) z) (-(n : ℤ))})
    {w : Fin d → ℤ} {k : ℤ} (hk : -(n : ℤ) ≤ k) (hx : x.1 ∈ cube (latticePt k w) k) :
    addressCell n x ∈ cubeCells w k (-(n : ℤ)) hk := by
  obtain ⟨z, hz⟩ := x.2
  rw [addressCell_eq x hz]
  exact mem_cubeCells_iff_subset.2 ⟨z, rfl, cube_subset_of_mem hk hx hz⟩

/-- The cells `Q_n(x)` decrease in `n`. -/
theorem addressCell_anti {x : Vec d}
    (hx : ∀ n : ℕ, ∃ z : Fin d → ℤ, x ∈ cube (latticePt (-(n : ℤ)) z) (-(n : ℤ))) :
    Antitone fun n : ℕ ↦ addressCell n ⟨x, hx n⟩ := by
  intro m n hmn
  obtain ⟨z, hz⟩ := hx m
  obtain ⟨w, hw⟩ := hx n
  simp only [addressCell_eq ⟨x, hx m⟩ hz, addressCell_eq ⟨x, hx n⟩ hw]
  exact cube_subset_of_mem (by omega) hz hw

/-- A closed lattice cube lies in the closed sup-norm ball of radius its side about any of its
points. -/
theorem closure_cube_subset_closedBall {n : ℤ} {c x : Vec d} (hx : x ∈ closure (cube c n)) :
    closure (cube c n) ⊆ Metric.closedBall x ((3 : ℝ) ^ n) := by
  intro y hy
  rw [Dimension.closure_cube_eq, Metric.mem_closedBall] at hx hy
  rw [Metric.mem_closedBall]
  linarith [dist_triangle_right y x c]

/-- **Cells near a compact set**: for `K ⊆ U`, `K` compact and `U` open, the cubes `Q + □_{n+j}`
of all cells `Q` of small scale `n` whose closure meets `K` have closure in `U`. -/
theorem exists_scale_closure_cube_subset {K U : Set (Vec d)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) (j : ℕ) :
    ∃ n₀ : ℤ, ∀ n ≤ n₀, ∀ c : Vec d, (closure (cube c n) ∩ K).Nonempty →
      closure (cube c (n + j)) ⊆ U := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (3 : ℝ)⁻¹ < 1)
  refine ⟨-(N + j : ℕ), fun n hn c ⟨x, hxc, hxK⟩ ↦ ?_⟩
  have hx : x ∈ closure (cube c (n + j)) :=
    closure_mono (TwoLevel.chainA_cube_subset c (by omega)) hxc
  refine (closure_cube_subset_closedBall hx).trans (Set.Subset.trans ?_ hsub)
  refine (Metric.closedBall_subset_closedBall ?_).trans (Metric.closedBall_subset_cthickening hxK δ)
  calc (3 : ℝ) ^ (n + j) ≤ 3 ^ (-(N : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by push_cast at hn; omega)
    _ = (3 : ℝ)⁻¹ ^ N := by rw [zpow_neg, zpow_natCast, inv_pow]
    _ ≤ δ := hN.le

end ScalarMultifractal.Cells
