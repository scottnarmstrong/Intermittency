module

public import MatrixChaos.Frozen.Defs.fieldStochSum
import MatrixChaos.Composition.Driver.Euler
import MatrixChaos.Composition.Moments.Steps

/-! # The uniform grids of the sums `fieldStochSum`

`kunitaGrid a b N k = a + k (b - a) / N`, the `k`-th point of the grid with `N` steps, its monotonicity,
the compatibility of a grid with its refinements, and the form of `fieldStochSum 0` along it.
-/

public section

open Finset
open scoped NNReal

namespace MatrixChaos

/-- The `k`-th point of the grid of `[a, b]` with `N` steps. -/
@[expose] noncomputable def kunitaGrid (a b : ℝ≥0) (N k : ℕ) : ℝ≥0 := a + k * (b - a) / N

variable {a b : ℝ≥0} {N m : ℕ}

theorem le_kunitaGrid (k : ℕ) : a ≤ kunitaGrid a b N k := le_self_add

theorem kunitaGrid_mono {k k' : ℕ} (h : k ≤ k') : kunitaGrid a b N k ≤ kunitaGrid a b N k' := by
  unfold kunitaGrid
  gcongr

theorem kunitaGrid_le (hab : a ≤ b) {k : ℕ} (hk : k ≤ N) : kunitaGrid a b N k ≤ b :=
  (mem_Icc_of_mem_gridOn hab (N := N) (List.mem_map.2
    ⟨k, List.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩)).2






variable {d : ℕ} {Ω : Type*} {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {c : ℝ≥0 → ℝ}

/-- The sum of the definition at `θ = 0`. -/
theorem fieldStochSum_zero (ω : Ω) :
    fieldStochSum 0 c W X a b N ω = ∑ j ∈ range N, c (kunitaGrid a b N j) •
      (W (kunitaGrid a b N (j + 1)) ω (X (kunitaGrid a b N j) ω) -
        W (kunitaGrid a b N j) ω (X (kunitaGrid a b N j) ω)) := by
  simp only [fieldStochSum, kunitaGrid, Nat.cast_add, Nat.cast_one, sub_zero, one_smul, zero_smul,
    add_zero]

end MatrixChaos
