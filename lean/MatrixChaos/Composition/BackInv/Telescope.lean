module

public import MatrixChaos.Frozen.Defs.compEulerBack
public import MatrixChaos.Frozen.Defs.compEulerFlow
import Mathlib.Algebra.BigOperators.Intervals

/-! # The telescoping identity for `φ^N ∘ ψ^N`

Step 1 of the route to `φ_{s,t} ∘ ψ̄_{s,t} = id`: with the Euler maps `Ψ_j(y) = y - β_j ΔW_j(y)` and
`Ψ̃_j(y) = y + β_j ΔW_j(y)`, the partial forward composition `Φ_j = Ψ_{N-1} ∘ ⋯ ∘ Ψ_j` and the
partial backward position `Z_j = Ψ̃_j ∘ ⋯ ∘ Ψ̃_{N-1}`,
`φ^N(ψ^N y) - y = ∑_j [Φ_{j+1}(Ψ_j(Ψ̃_j(Z_{j+1} y))) - Φ_{j+1}(Z_{j+1} y)]`.
-/

public section

open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}

/-- The `j`-th forward Euler map of `compEulerFlow`. -/
@[expose] noncomputable def eulerFwdStep
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g : ℝ≥0 → ℝ)
    (s t : ℝ≥0) (N j : ℕ) (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  y - Real.sqrt (g (s + j * (t - s) / N)) •
    (W (s + (j + 1) * (t - s) / N) ω y - W (s + j * (t - s) / N) ω y)

/-- The `j`-th backward Euler map of `compEulerBack`. -/
@[expose] noncomputable def eulerBwdStep
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g : ℝ≥0 → ℝ)
    (s t : ℝ≥0) (N j : ℕ) (ω : Ω) (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  y + Real.sqrt (g (s + j * (t - s) / N)) •
    (W (s + (j + 1) * (t - s) / N) ω y - W (s + j * (t - s) / N) ω y)

/-- The forward composition `Ψ_{j+k-1} ∘ ⋯ ∘ Ψ_j` of `k` consecutive forward maps from index `j`. -/
@[expose] noncomputable def eulerFwdFrom
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g : ℝ≥0 → ℝ)
    (s t : ℝ≥0) (N j : ℕ) (ω : Ω) :
    ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | 0 => id
  | k + 1 => eulerFwdStep W g s t N (j + k) ω ∘ eulerFwdFrom W g s t N j ω k

/-- The backward composition `Ψ̃_j ∘ ⋯ ∘ Ψ̃_{j+k-1}` of `k` consecutive backward maps from `j`. -/
@[expose] noncomputable def eulerBwdFrom
    (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g : ℝ≥0 → ℝ)
    (s t : ℝ≥0) (N : ℕ) (ω : Ω) :
    ℕ → ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | _, 0 => id
  | j, k + 1 => eulerBwdStep W g s t N j ω ∘ eulerBwdFrom W g s t N ω (j + 1) k

variable (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (g : ℝ≥0 → ℝ)
  (s t : ℝ≥0) (N : ℕ) (ω : Ω)

theorem compEulerFlow_eq_eulerFwdFrom :
    compEulerFlow W g s t N ω = eulerFwdFrom W g s t N 0 ω N := by
  have h : ∀ k, (List.range k).foldl (fun f (j : ℕ) => eulerFwdStep W g s t N j ω ∘ f) id =
      eulerFwdFrom W g s t N 0 ω k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
      simp only [eulerFwdFrom, Nat.zero_add]
  rw [← h N, compEulerFlow]
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.foldl_map]
  rfl

theorem compEulerBack_eq_eulerBwdFrom :
    compEulerBack W g s t N ω = eulerBwdFrom W g s t N ω 0 N := by
  have h : ∀ k j, (List.range k).foldr
      (fun (i : ℕ) f => eulerBwdStep W g s t N (j + i) ω ∘ f) id =
      eulerBwdFrom W g s t N ω j k := by
    intro k
    induction k with
    | zero => intro j; rfl
    | succ k ih =>
      intro j
      have e : ∀ x : ℕ, j + (x + 1) = (j + 1) + x := fun x => by omega
      rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
      have e' : (fun (x : ℕ) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =>
            eulerBwdStep W g s t N (j + (x + 1)) ω ∘ f) =
          fun (x : ℕ) (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =>
            eulerBwdStep W g s t N ((j + 1) + x) ω ∘ f := by
        funext x f
        rw [e]
      rw [Nat.add_zero, e', ih (j + 1)]
      rfl
  have h0 := h N 0
  simp only [Nat.zero_add] at h0
  rw [← h0, compEulerBack]
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.foldr_map]
  rfl

/-- The forward composition from `j` with `k + 1` steps applies the step `j` first. -/
theorem eulerFwdFrom_succ_first (j k : ℕ) :
    eulerFwdFrom W g s t N j ω (k + 1) =
      eulerFwdFrom W g s t N (j + 1) ω k ∘ eulerFwdStep W g s t N j ω := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have h1 : eulerFwdFrom W g s t N j ω (k + 1 + 1) =
        eulerFwdStep W g s t N (j + (k + 1)) ω ∘ eulerFwdFrom W g s t N j ω (k + 1) := rfl
    have h2 : eulerFwdFrom W g s t N (j + 1) ω (k + 1) =
        eulerFwdStep W g s t N (j + 1 + k) ω ∘ eulerFwdFrom W g s t N (j + 1) ω k := rfl
    rw [h1, ih j, h2, show j + 1 + k = j + (k + 1) by omega]
    rfl

/-- **Telescoping.** For `N` steps, `φ^N(ψ^N y) - y` is the sum over `j < N` of
`Φ_{j+1}(Ψ_j(Ψ̃_j(Z_{j+1}))) - Φ_{j+1}(Z_{j+1})`, with `Φ_{j+1} = Ψ_{N-1} ∘ ⋯ ∘ Ψ_{j+1}` and
`Z_{j+1} = Ψ̃_{j+1} ∘ ⋯ ∘ Ψ̃_{N-1} y`. -/
theorem compEulerFlow_comp_compEulerBack_sub (y : EuclideanSpace ℝ (Fin d)) :
    compEulerFlow W g s t N ω (compEulerBack W g s t N ω y) - y =
      ∑ j ∈ Finset.range N,
        (eulerFwdFrom W g s t N (j + 1) ω (N - (j + 1))
            (eulerFwdStep W g s t N j ω (eulerBwdStep W g s t N j ω
              (eulerBwdFrom W g s t N ω (j + 1) (N - (j + 1)) y))) -
          eulerFwdFrom W g s t N (j + 1) ω (N - (j + 1))
            (eulerBwdFrom W g s t N ω (j + 1) (N - (j + 1)) y)) := by
  let T (j : ℕ) := eulerFwdFrom W g s t N j ω (N - j) (eulerBwdFrom W g s t N ω j (N - j) y)
  have hT (j : ℕ) (hj : j < N) : T j = eulerFwdFrom W g s t N (j + 1) ω (N - (j + 1))
      (eulerFwdStep W g s t N j ω (eulerBwdStep W g s t N j ω
        (eulerBwdFrom W g s t N ω (j + 1) (N - (j + 1)) y))) := by
    have e : N - j = (N - (j + 1)) + 1 := by omega
    simp only [T, e, eulerFwdFrom_succ_first, eulerBwdFrom, Function.comp_apply]
  have hN : T N = y := by simp [T, eulerFwdFrom, eulerBwdFrom]
  have h0 : T 0 = compEulerFlow W g s t N ω (compEulerBack W g s t N ω y) := by
    simp [T, compEulerFlow_eq_eulerFwdFrom, compEulerBack_eq_eulerBwdFrom]
  calc _ = T 0 - T N := by rw [h0, hN]
    _ = ∑ j ∈ Finset.range N, (T j - T (j + 1)) := (Finset.sum_range_sub' T N).symm
    _ = _ := Finset.sum_congr rfl fun j hj => by rw [hT j (Finset.mem_range.1 hj)]

end MatrixChaos
