module

public import MatrixChaos.Composition.BackInv.Telescope
public import MatrixChaos.Composition.Driver.Euler

/-! # The partial forward composition is an Euler composition on a sublist of the grid

`Φ = eulerFwdFrom W g s t N j ω k` (the `k` steps from index `j` of the `N`-grid of `[s, t]`) is the
`flowEuler` of the driver `-W` and the multiplier `√(g a)` over the grid points `t_j, …, t_{j+k}`;
these points are increasing and lie in `[s, t]` when `j + k ≤ N`.
-/

public section

open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}

/-- The grid points `t_j, …, t_{j+k}` of the `N`-grid of `[s, t]`. -/
@[expose] noncomputable def eulerGridFrom (s t : ℝ≥0) (N j k : ℕ) : List ℝ≥0 :=
  (List.range (k + 1)).map fun i : ℕ => s + ((j + i : ℕ) : ℝ≥0) * (t - s) / N

theorem eulerFwdFrom_eq_flowEuler
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g : ℝ≥0 → ℝ)
    (s t : ℝ≥0) (N j k : ℕ) (ω : Ω) :
    eulerFwdFrom W g s t N j ω k =
      flowEuler (fun u ω y => -W u ω y) (fun a _ => Real.sqrt (g a)) (eulerGridFrom s t N j k) ω := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlast : (eulerGridFrom s t N j k).getLast? = some (s + ((j + k : ℕ) : ℝ≥0) * (t - s) / N) := by
      rw [eulerGridFrom, List.getLast?_map, List.getLast?_range]
      rfl
    have e : eulerGridFrom s t N j (k + 1) =
        eulerGridFrom s t N j k ++ [s + ((j + (k + 1) : ℕ) : ℝ≥0) * (t - s) / N] := by
      rw [eulerGridFrom, eulerGridFrom, List.range_succ (n := k + 1), List.map_append,
        List.map_singleton]
    rw [e, flowEuler_concat hlast, ← ih]
    funext y
    simp only [eulerFwdFrom, Function.comp_apply, eulerFwdStep, flowStep, Nat.cast_add,
      Nat.cast_one]
    rw [sub_eq_add_neg, ← smul_neg, neg_sub, neg_sub_neg, ← add_assoc]

theorem pairwise_eulerGridFrom (s t : ℝ≥0) (N j k : ℕ) : (eulerGridFrom s t N j k).Pairwise (· ≤ ·) :=
  List.pairwise_le_range.map _ fun i i' (h : i ≤ i') => by gcongr

theorem mem_Icc_of_mem_eulerGridFrom {s t u : ℝ≥0} (hst : s ≤ t) {N j k : ℕ} (hjk : j + k ≤ N)
    (hu : u ∈ eulerGridFrom s t N j k) : u ∈ Set.Icc s t := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
  refine mem_Icc_of_mem_gridOn hst (N := N) (List.mem_map.2 ⟨j + i, ?_, rfl⟩)
  have := List.mem_range.1 hi
  exact List.mem_range.2 (by omega)

end MatrixChaos
