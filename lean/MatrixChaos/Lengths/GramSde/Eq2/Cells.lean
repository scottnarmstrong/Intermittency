module

public import MatrixChaos.Lengths.GramSde.Stilde.Process
import MatrixChaos.Lengths.GramSde.Stilde.Clamp

/-! # Coarse cells of a fine uniform partition

`sections/06-pf-brownian.tex:47`. The uniform partition of `[0, t]` into `N` steps is refined by splitting
each cell `[c_j, c_{j+1}]` into `M` equal steps: the fine points are those of the uniform partition into `N M`
steps. Both `∑_j A_j (∑_{i<M} O_iᵗ ΔS_i O_i) A_j` and the coarse sum `∑_j A_j O_jᵗ ΔS_j O_j A_j` are written
as sums over the fine steps `k = j M + i`, with the weights of the coarse index `k / M`.
-/

public section

open MeasureTheory Matrix Finset
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*}

/-- The `M`-fold refinement of the cell `[c_j, c_{j+1}]` of the uniform partition into `N` steps is
a piece of the uniform partition into `N M` steps. -/
theorem gram2_unif_cell {t : ℝ≥0} {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (j i : ℕ) :
    gramUnif (gramUnif 0 t N j) (gramUnif 0 t N (j + 1)) M i = gramUnif 0 t (N * M) (j * M + i) := by
  have hle : gramUnif 0 t N j ≤ gramUnif 0 t N (j + 1) := gramUnif_mono N (Nat.le_succ j)
  apply NNReal.coe_injective
  have hd : ((gramUnif 0 t N (j + 1) - gramUnif 0 t N j : ℝ≥0) : ℝ) = (t : ℝ) / N := by
    rw [NNReal.coe_sub hle, gramUnif_step (zero_le : (0 : ℝ≥0) ≤ t)]
    simp
  have hj : (gramUnif 0 t N j : ℝ) = j * t / N := by simp [gramUnif]
  rw [show gramUnif (gramUnif 0 t N j) (gramUnif 0 t N (j + 1)) M i = gramUnif 0 t N j +
    i * (gramUnif 0 t N (j + 1) - gramUnif 0 t N j) / M from rfl]
  rw [NNReal.coe_add, NNReal.coe_div, NNReal.coe_mul, hd, hj, NNReal.coe_natCast, NNReal.coe_natCast]
  simp only [gramUnif, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_sub (zero_le : (0 : ℝ≥0) ≤ t), NNReal.coe_zero, sub_zero, zero_add]
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have hM' : (M : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Sums over `N M` fine steps are iterated sums over `N` cells of `M` steps. -/
theorem gram2_sum_mul {E : Type*} [AddCommMonoid E] (f : ℕ → E) (N M : ℕ) :
    ∑ k ∈ range (N * M), f k = ∑ j ∈ range N, ∑ i ∈ range M, f (j * M + i) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

variable {S O A : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

/-- The cell sums, multiplied by the weights at the left end of the cell, are the fine sums with the
weights at the coarse index `k / M`. -/
theorem gram2_cells_eq (b : ℝ) (t : ℝ≥0) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (ω : Ω) :
    ∑ j ∈ range N, (b • A (gramUnif 0 t N j) ω) *
        stochSum 0 S (fun u ω => (O u ω)ᵀ) O (gramUnif 0 t N j) (gramUnif 0 t N (j + 1)) M ω *
          A (gramUnif 0 t N j) ω =
      ∑ k ∈ range (N * M), (b • A (gramUnif 0 t N (k / M)) ω) *
        ((O (gramUnif 0 t (N * M) k) ω)ᵀ * (S (gramUnif 0 t (N * M) (k + 1)) ω -
          S (gramUnif 0 t (N * M) k) ω) * O (gramUnif 0 t (N * M) k) ω) *
        A (gramUnif 0 t N (k / M)) ω := by
  rw [gram2_sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [gramSum_eq_stochSum, gramSum, mul_sum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hdiv : (j * M + i) / M = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt (mem_range.1 hi), zero_add]
  have e : gramUnif 0 t (N * M) (j * M + i + 1) = gramUnif 0 t (N * M) (j * M + (i + 1)) := rfl
  have h1 := gram2_unif_cell (t := t) hN hM j i
  have h2 := gram2_unif_cell (t := t) hN hM j (i + 1)
  simp only [gramUnif] at h1 h2 e ⊢
  rw [hdiv, e, h1, h2]

/-- The coarse sum is the fine sum whose weights and `O` are frozen at the coarse index `k / M`. -/
theorem gram2_coarse_eq (b : ℝ) (t : ℝ≥0) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (ω : Ω) :
    stochSum 0 S (fun u ω => b • (A u ω * (O u ω)ᵀ)) (fun u ω => O u ω * A u ω) 0 t N ω =
      ∑ k ∈ range (N * M), (b • A (gramUnif 0 t N (k / M)) ω) *
        ((O (gramUnif 0 t N (k / M)) ω)ᵀ * (S (gramUnif 0 t (N * M) (k + 1)) ω -
          S (gramUnif 0 t (N * M) k) ω) * O (gramUnif 0 t N (k / M)) ω) *
        A (gramUnif 0 t N (k / M)) ω := by
  rw [gram2_sum_mul]
  unfold stochSum
  refine sum_congr rfl fun j _ => ?_
  have hdiv (i : ℕ) (hi : i < M) : (j * M + i) / M = j := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hi, zero_add]
  have hsum : ∑ i ∈ range M, (S (gramUnif 0 t (N * M) (j * M + i + 1)) ω -
      S (gramUnif 0 t (N * M) (j * M + i)) ω) =
      S (gramUnif 0 t N (j + 1)) ω - S (gramUnif 0 t N j) ω := by
    refine (sum_range_sub (fun i => S (gramUnif 0 t (N * M) (j * M + i)) ω) M).trans ?_
    have hl := gram2_unif_cell (t := t) hN hM j M
    have h0 := gram2_unif_cell (t := t) hN hM j 0
    rw [gramUnif_last (gramUnif_mono N (Nat.le_succ j)) hM] at hl
    rw [gramUnif_zero] at h0
    rw [Nat.add_zero] at h0
    rw [Nat.add_zero, ← hl, ← h0]
  rw [sum_congr rfl fun i hi => by rw [hdiv i (mem_range.1 hi)]]
  simp only [← mul_sum, ← sum_mul, hsum]
  simp only [sub_zero, one_smul, zero_smul, add_zero, Matrix.smul_mul, mul_assoc]
  simp only [gramUnif, Nat.cast_add, Nat.cast_one]

/-- The Riemann sum of `T` with the weights `b A` and `A` at the left ends of the coarse cells. -/
theorem gram2_stochSum_eq {T : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (b : ℝ) (t : ℝ≥0) (N : ℕ)
    (ω : Ω) : stochSum 0 T (fun u ω => b • A u ω) A 0 t N ω =
      ∑ j ∈ range N, (b • A (gramUnif 0 t N j) ω) *
        (T (gramUnif 0 t N (j + 1)) ω - T (gramUnif 0 t N j) ω) * A (gramUnif 0 t N j) ω := by
  unfold stochSum
  refine sum_congr rfl fun j _ => ?_
  simp only [sub_zero, one_smul, zero_smul, add_zero, gramUnif, Nat.cast_add, Nat.cast_one]

end MatrixChaos
