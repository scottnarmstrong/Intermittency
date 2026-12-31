module

public import MatrixChaos.Composition.Driver.Euler
public import MatrixChaos.Composition.Kunita.Forward.Partition
public import MatrixChaos.Frozen.Defs.fieldStochSum

/-! # The reversed grid

The grid of `[s, t]` read backward from `t` is the uniform grid of `[0, t - s]` in the reversed
time `v = t - u` (`sections/01-statements.tex:241-245`, `sections/07-pf-composition.tex:3`):
`t - v_j = u_{N - j}`, the increment of the reversed noise `W_t - W_{t - v}` over `[v_j, v_{j+1}]`
is the increment of `W` over `[u_{N-1-j}, u_{N-j}]`, and the sum `fieldStochSum 1` is a forward Itô
sum of the reversed noise (`θ ↦ 1 - θ`).
-/

public section

open Finset
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {s t : ℝ≥0} {N : ℕ}

/-- The point of the reversed grid is `t` minus the grid point. -/
theorem kunitaBack_sub_grid (hst : s ≤ t) (hN : 0 < N) {j : ℕ} (hj : j ≤ N) :
    t - kunitaGrid 0 (t - s) N j = kunitaGrid s t N (N - j) := by
  obtain ⟨h, rfl⟩ := exists_add_of_le hst
  have hN0 : (N : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  unfold kunitaGrid
  rw [add_tsub_cancel_left, zero_add, tsub_zero]
  refine tsub_eq_of_eq_add ?_
  rw [add_assoc, ← add_div, ← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hj,
    mul_div_cancel_left₀ _ hN0]

/-- One more step adds `(b - a) / N`. -/
theorem kunitaBack_grid_succ (a b : ℝ≥0) (N k : ℕ) :
    kunitaGrid a b N (k + 1) = kunitaGrid a b N k + (b - a) / N := by
  unfold kunitaGrid
  push_cast
  rw [add_mul, one_mul, add_div, add_assoc]

variable {E V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The backward sums are forward sums of the reversed noise.** The sum of `W` along `X` with
parameter `θ` on `[s, t]` equals the sum of the reversed noise along `X'(v) = X(t - v)` on
`[0, t - s]` with parameter `1 - θ` and the coefficient `v ↦ c (t - (v + (t - s)/N))`, the value
of `c` at the left end of the original step. -/
theorem fieldStochSum_eq_rev (hst : s ≤ t) (hN : 0 < N) (θ : ℝ) (c : ℝ≥0 → ℝ)
    (W : ℝ≥0 → Ω → E → V) (X : ℝ≥0 → Ω → E) (ω : Ω) :
    fieldStochSum θ c W X s t N ω =
      fieldStochSum (1 - θ) (fun v => c (t - (v + (t - s) / N)))
        (fun v ω y => W t ω y - W (t - v) ω y) (fun v ω => X (t - v) ω) 0 (t - s) N ω := by
  have hs : ∀ j, j < N → t - kunitaGrid 0 (t - s) N j = kunitaGrid s t N (N - j) :=
    fun j hj => kunitaBack_sub_grid hst hN hj.le
  have hs' : ∀ j, j < N → t - kunitaGrid 0 (t - s) N (j + 1) = kunitaGrid s t N (N - 1 - j) :=
    fun j hj => by
      rw [kunitaBack_sub_grid hst hN hj, show N - (j + 1) = N - 1 - j by omega]
  have hv : ∀ j, kunitaGrid 0 (t - s) N (j + 1) = kunitaGrid 0 (t - s) N j + (t - s) / N :=
    fun j => by rw [kunitaBack_grid_succ, tsub_zero]
  unfold fieldStochSum
  rw [← sum_range_reflect]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j < N := mem_range.1 hj
  have e0 : ∀ (a b : ℝ≥0) (k : ℕ), a + (k : ℝ≥0) * (b - a) / N = kunitaGrid a b N k := fun _ _ _ => rfl
  have e1 : ∀ (a b : ℝ≥0) (k : ℕ), a + ((k : ℝ≥0) + 1) * (b - a) / N = kunitaGrid a b N (k + 1) :=
    fun a b k => by simp [kunitaGrid]
  simp only [e0, e1, ← hv]
  rw [show N - 1 - j + 1 = N - j by omega, ← hs j hj', ← hs' j hj']
  simp only [sub_sub_cancel, sub_sub_sub_cancel_left]
  module

end MatrixChaos
