module

public import MatrixChaos.Composition.Driver.Euler
public import MatrixChaos.Composition.Kunita.Sum.Grid
public import MatrixChaos.Composition.L2.Limit

/-! # The Euler positions along a grid, as compositions over initial segments

The `j`-th Euler position along the `N`-step grid of `[a, b]` is the composition over the first
`j + 1` grid points, a partition of `[a, t_j]` of mesh `(b - a) / N`: one step more applies one more
Euler map (`sections/07-pf-composition.tex:3`, the discrete equation of (e.comp.flow)).
-/

public section

open scoped NNReal

namespace MatrixChaos

/-- The first `j + 1` points of the `N`-step grid of `[a, b]`. -/
@[expose] noncomputable def kunitaPartition (a b : ℝ≥0) (N j : ℕ) : List ℝ≥0 :=
  (List.range (j + 1)).map (kunitaGrid a b N)

variable {d : ℕ} {Ω : Type*} {a b : ℝ≥0} {N j : ℕ}

theorem kunitaPartition_grid_succ_sub (k : ℕ) :
    kunitaGrid a b N (k + 1) - kunitaGrid a b N k = (b - a) / N := by
  have e : kunitaGrid a b N (k + 1) = kunitaGrid a b N k + (b - a) / N := by
    unfold kunitaGrid
    push_cast
    rw [add_mul, one_mul, add_div, add_assoc]
  rw [e, add_tsub_cancel_left]

theorem kunitaPartition_succ :
    kunitaPartition a b N (j + 1) = kunitaPartition a b N j ++ [kunitaGrid a b N (j + 1)] := by
  simp [kunitaPartition, List.range_succ (n := j + 1)]

theorem getLast?_kunitaPartition :
    (kunitaPartition a b N j).getLast? = some (kunitaGrid a b N j) := by
  simp [kunitaPartition, List.getLast?_map, List.getLast?_range]
  rfl

theorem mem_Icc_of_mem_kunitaPartition {u : ℝ≥0} (hu : u ∈ kunitaPartition a b N j) :
    u ∈ Set.Icc a (kunitaGrid a b N j) := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
  exact ⟨le_kunitaGrid i, kunitaGrid_mono (Nat.le_of_lt_succ (List.mem_range.1 hi))⟩

theorem isFlowPartition_kunitaPartition :
    IsFlowPartition a (kunitaGrid a b N j) (kunitaPartition a b N j) := by
  refine ⟨?_, getLast?_kunitaPartition, ?_⟩
  · simp [kunitaPartition, List.range_succ_eq_map, kunitaGrid]
    rfl
  · exact List.pairwise_le_range.map _ fun i k (h : i ≤ k) => kunitaGrid_mono h

theorem mesh_kunitaPartition_le : mesh (kunitaPartition a b N j) ≤ (b - a) / N := by
  induction j with
  | zero => simp [kunitaPartition]
  | succ j ih =>
    obtain ⟨l, hl⟩ : ∃ l, kunitaPartition a b N j = l ++ [kunitaGrid a b N j] :=
      List.getLast?_eq_some_iff.1 getLast?_kunitaPartition
    have e : kunitaPartition a b N (j + 1) =
        l ++ kunitaGrid a b N j :: [kunitaGrid a b N (j + 1)] := by
      rw [kunitaPartition_succ, hl, List.append_assoc, List.singleton_append]
    rw [e, mesh_append_cons, ← hl, mesh_cons_cons, mesh_singleton, kunitaPartition_grid_succ_sub, max_zero]
    exact max_le ih le_rfl

/-- One more grid point applies one more Euler map. -/
theorem flowEuler_kunitaPartition_succ
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : ℝ≥0 → ℝ≥0 → ℝ}
    (ω : Ω) :
    flowEuler V c (kunitaPartition a b N (j + 1)) ω =
      flowStep V c (kunitaGrid a b N j) (kunitaGrid a b N (j + 1)) ω ∘
        flowEuler V c (kunitaPartition a b N j) ω := by
  rw [kunitaPartition_succ]
  exact flowEuler_concat getLast?_kunitaPartition _ ω

theorem flowEuler_kunitaPartition_zero
    {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c : ℝ≥0 → ℝ≥0 → ℝ}
    (ω : Ω) : flowEuler V c (kunitaPartition a b N 0) ω = id := by
  simp [kunitaPartition]

end MatrixChaos
