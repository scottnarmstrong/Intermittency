module

public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.stochSum
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # Grid sums with clamped times

For the dyadic grid `g_j = j / 2^m` and `a ≤ b`, the clamp `c_j(t) = max(g_j, min(t, g_{j+1}))` of `t`
into the cell `[g_j, g_{j+1}]` splits an increment over the cells:
`∑_{j<J} (f(c_j b) - f(c_j a)) = f b - f a` when `a, b ≤ g_J`.  The sums `gramZ` (cell sums
`O_{g_j}ᵗ (S_{c_j t} - S_{c_j s}) O_{g_j}`) are additive in the interval, and `gramSum` is the sum over
an arbitrary partition.
-/

public section
open Finset Matrix
open scoped NNReal

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*}

/-- The dyadic grid point `j / 2^m`. -/
@[expose] noncomputable def gramGrid (m j : ℕ) : ℝ≥0 := (j : ℝ≥0) / 2 ^ m

/-- The projection of `t` onto the interval `[a, b]`. -/
@[expose] def gramClamp (a b t : ℝ≥0) : ℝ≥0 := max a (min t b)

/-- The projection of `t` onto the cell `[g_j, g_{j+1}]` of the level-`m` grid. -/
@[expose] noncomputable def gramCell (m j : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  gramClamp (gramGrid m j) (gramGrid m (j + 1)) t

/-- The cell sum `∑_{j<J} O_{g_j}ᵗ (S_{c_j t} - S_{c_j s}) O_{g_j}` at level `m`. -/
@[expose] noncomputable def gramZ (S O : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (m J : ℕ) (s t : ℝ≥0)
    (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j ∈ range J, (O (gramGrid m j) ω)ᵀ *
    (S (gramCell m j t) ω - S (gramCell m j s) ω) * O (gramGrid m j) ω

/-- The sum over the partition `τ_0 ≤ ⋯ ≤ τ_N` with left-endpoint weights. -/
@[expose] noncomputable def gramSum (S O : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (τ : ℕ → ℝ≥0)
    (N : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k ∈ range N, (O (τ k) ω)ᵀ * (S (τ (k + 1)) ω - S (τ k) ω) * O (τ k) ω

theorem gramGrid_mono (m : ℕ) : Monotone (gramGrid m) := fun i j h => by
  unfold gramGrid
  gcongr

theorem gramGrid_zero (m : ℕ) : gramGrid m 0 = 0 := by simp [gramGrid]

theorem gramClamp_mono {a b : ℝ≥0} : Monotone (gramClamp a b) := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)

theorem gramCell_mono (m j : ℕ) : Monotone (gramCell m j) := gramClamp_mono

theorem gramCell_le (m j : ℕ) (t : ℝ≥0) : gramCell m j t ≤ gramGrid m (j + 1) :=
  max_le (gramGrid_mono m j.le_succ) (min_le_right _ _)

theorem gramCell_of_ge (m j : ℕ) {x : ℝ≥0} (h : gramGrid m (j + 1) ≤ x) :
    gramCell m j x = gramGrid m (j + 1) := by
  unfold gramCell gramClamp
  rw [min_eq_right h]; exact max_eq_right (gramGrid_mono m j.le_succ)

theorem gramCell_of_le (m j : ℕ) {x : ℝ≥0} (h : x ≤ gramGrid m j) :
    gramCell m j x = gramGrid m j := by
  unfold gramCell gramClamp
  exact max_eq_left ((min_le_left _ _).trans h)

theorem le_gramCell (m j : ℕ) (t : ℝ≥0) : gramGrid m j ≤ gramCell m j t := le_max_left _ _

/-- The cell increments add up to the increment. -/
theorem gramClamp_telescope {E : Type*} [AddCommGroup E] (f : ℝ≥0 → E) (m J : ℕ) {a b : ℝ≥0}
    (ha : a ≤ gramGrid m J) (hb : b ≤ gramGrid m J) :
    ∑ j ∈ range J, (f (gramCell m j b) - f (gramCell m j a)) = f b - f a := by
  have key : ∀ x : ℝ≥0, ∀ J : ℕ, ∑ j ∈ range J, (f (gramCell m j x) -
      f (gramGrid m j)) = f (min x (gramGrid m J)) - f (gramGrid m 0) := by
    intro x J
    induction J with
    | zero => simp [gramGrid_zero]
    | succ n ih =>
      rw [sum_range_succ, ih]
      have hmn := gramGrid_mono m (Nat.le_succ n)
      by_cases h : gramGrid m n ≤ x
      · have h1 : gramCell m n x = min x (gramGrid m (n + 1)) := by
          unfold gramCell gramClamp
          exact max_eq_right (le_min h hmn)
        rw [h1, min_eq_right h]; abel
      · have h1 : gramCell m n x = gramGrid m n := by
          unfold gramCell gramClamp
          exact max_eq_left ((min_le_left _ _).trans (not_le.mp h).le)
        rw [h1, min_eq_left (not_le.mp h).le, min_eq_left ((not_le.mp h).le.trans hmn)]; abel
  have := congrArg₂ (· - ·) (key b J) (key a J)
  simp only [sum_sub_distrib] at this
  rw [min_eq_left hb, min_eq_left ha] at this
  simpa [sum_sub_distrib] using this

theorem gramZ_add (S O : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (m J : ℕ) (r s t : ℝ≥0) (ω : Ω) :
    gramZ S O m J r t ω = gramZ S O m J r s ω + gramZ S O m J s t ω := by
  unfold gramZ
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul, ← mul_add]
  congr 2
  abel

theorem gramSum_eq_stochSum (S O : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ) (a b : ℝ≥0) (N : ℕ) (ω : Ω) :
    stochSum 0 S (fun u ω => (O u ω)ᵀ) O a b N ω =
      gramSum S O (fun k => a + k * (b - a) / N) N ω := by
  simp [stochSum, gramSum]

/-- An orthogonal matrix has squared Frobenius norm `d`. -/
theorem frobNorm_sq_of_orth {M : Matrix (Fin d) (Fin d) ℝ} (h : Mᵀ * M = 1) :
    frobNorm M ^ 2 = d := by
  rw [frobNorm_sq_eq_sum_entries]
  have : ∀ j, ∑ i, M i j ^ 2 = 1 := fun j => by
    have := congrFun (congrFun h j) j
    simpa [Matrix.mul_apply, sq] using this
  simp [Finset.sum_comm (f := fun i j => M i j ^ 2), this]

end MatrixChaos
