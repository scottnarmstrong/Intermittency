module

public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Order.Interval.Set.Basic

/-!
# Uniform partitions and the modulus of a continuous path

`llqv_pt s k i = i s / (k + 1)` are the points of the uniform partition of `[0, s]` into `k + 1`
intervals; `llqv_modulus f s k` is the largest increment of `f` over that partition. It tends to
`0` when `f` is continuous. A real-sum inequality used for the second-moment bound is included.
-/

public section

open Filter Topology
open scoped NNReal

namespace LagrangianIntermittency.Laws.QuadVar

/-- The `i`-th point `i s / (k + 1)` of the uniform partition of `[0, s]` into `k + 1` intervals. -/
@[expose] noncomputable def llqv_pt (s : ℝ≥0) (k i : ℕ) : ℝ≥0 := (i : ℝ≥0) * s / (k + 1)

/-- The largest absolute increment of `f` over the uniform partition of `[0, s]`. -/
@[expose] noncomputable def llqv_modulus (f : ℝ≥0 → ℝ) (s : ℝ≥0) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' Finset.nonempty_range_add_one
    fun i ↦ |f (llqv_pt s k (i + 1)) - f (llqv_pt s k i)|

lemma llqv_pt_zero (s : ℝ≥0) (k : ℕ) : llqv_pt s k 0 = 0 := by simp [llqv_pt]

lemma llqv_pt_last (s : ℝ≥0) (k : ℕ) : llqv_pt s k (k + 1) = s := by
  simp [llqv_pt]

lemma llqv_pt_mono (s : ℝ≥0) (k : ℕ) : Monotone (llqv_pt s k) := fun i j hij ↦ by
  unfold llqv_pt
  gcongr

lemma llqv_pt_le (s : ℝ≥0) {k i : ℕ} (hi : i ≤ k + 1) : llqv_pt s k i ≤ s :=
  (llqv_pt_mono s k hi).trans_eq (llqv_pt_last s k)

/-- Each increment of the partition is at most the modulus. -/
lemma llqv_abs_le_modulus (f : ℝ≥0 → ℝ) (s : ℝ≥0) {k i : ℕ} (hi : i ≤ k) :
    |f (llqv_pt s k (i + 1)) - f (llqv_pt s k i)| ≤ llqv_modulus f s k :=
  Finset.le_sup' (fun i ↦ |f (llqv_pt s k (i + 1)) - f (llqv_pt s k i)|)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

lemma llqv_modulus_nonneg (f : ℝ≥0 → ℝ) (s : ℝ≥0) (k : ℕ) : 0 ≤ llqv_modulus f s k :=
  (abs_nonneg _).trans (llqv_abs_le_modulus f s (Nat.zero_le k))

/-- The modulus is at most `2B` if `|f| ≤ B` on `[0, s]`. -/
lemma llqv_modulus_le {f : ℝ≥0 → ℝ} {s : ℝ≥0} {B : ℝ} (hB : ∀ t ≤ s, |f t| ≤ B) (k : ℕ) :
    llqv_modulus f s k ≤ 2 * B :=
  Finset.sup'_le _ _ fun i hi ↦ by
    have := hB _ (llqv_pt_le s (Nat.succ_le_succ (Finset.mem_range.1 hi |> Nat.lt_succ_iff.1)))
    have h2 := hB _ (llqv_pt_le s ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)).trans k.le_succ))
    calc _ ≤ |f _| + |f _| := abs_sub _ _
      _ ≤ _ := by linarith

/-- The modulus of a continuous function on `[0, s]` tends to `0` along uniform partitions. -/
lemma llqv_modulus_tendsto {f : ℝ≥0 → ℝ} (hf : Continuous f) (s : ℝ≥0) :
    Tendsto (llqv_modulus f s) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt ((s : ℝ) / δ)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk' : (s : ℝ) / (k + 1) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hN
    have : (N : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hmod : llqv_modulus f s k ≤ ε / 2 := Finset.sup'_le _ _ fun i hi ↦ by
    have hi' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have := h (llqv_pt s k (i + 1)) ⟨zero_le, llqv_pt_le s (Nat.succ_le_succ hi')⟩
      (llqv_pt s k i) ⟨zero_le, llqv_pt_le s (hi'.trans k.le_succ)⟩ ?_
    · exact (Real.dist_eq _ _ ▸ this).le
    · rw [NNReal.dist_eq]
      have e : ((llqv_pt s k (i + 1) : ℝ≥0) : ℝ) - llqv_pt s k i = s / (k + 1) := by
        simp [llqv_pt]; ring
      rw [e, abs_of_nonneg (by positivity)]
      exact hk'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (llqv_modulus_nonneg f s k)]
  linarith

/-- Pointwise bound on `∑ (x_i² - y_i)²` for increments `x_i` with `|x_i| ≤ m` and
`0 ≤ y_i ≤ a`, in terms of `∑ (x_i² - y_i)`. -/
lemma llqv_sum_sq_le (n : ℕ) (x y : ℕ → ℝ) {m a : ℝ} (hx : ∀ i < n, |x i| ≤ m)
    (hy : ∀ i < n, 0 ≤ y i ∧ y i ≤ a) :
    ∑ i ∈ Finset.range n, (x i ^ 2 - y i) ^ 2 ≤ 2 * m ^ 2 * ∑ i ∈ Finset.range n, y i
      + 2 * m ^ 2 * |∑ i ∈ Finset.range n, (x i ^ 2 - y i)|
      + 2 * a * ∑ i ∈ Finset.range n, y i := by
  have h1 : ∀ i ∈ Finset.range n, (x i ^ 2 - y i) ^ 2 ≤ 2 * m ^ 2 * x i ^ 2 + 2 * a * y i :=
    fun i hi ↦ by
      have hi := Finset.mem_range.1 hi
      have h0 := hx i hi
      obtain ⟨y0, ya⟩ := hy i hi
      have hxm : x i ^ 2 ≤ m ^ 2 := sq_le_sq.2 (by simpa [abs_of_nonneg ((abs_nonneg _).trans h0)] using h0)
      have : x i ^ 4 ≤ m ^ 2 * x i ^ 2 := by nlinarith [sq_nonneg (x i)]
      nlinarith [mul_nonneg y0 (sub_nonneg.2 ya)]
  have h2 : ∑ i ∈ Finset.range n, x i ^ 2 ≤ |∑ i ∈ Finset.range n, (x i ^ 2 - y i)|
      + ∑ i ∈ Finset.range n, y i := by
    have := le_abs_self (∑ i ∈ Finset.range n, x i ^ 2 - ∑ i ∈ Finset.range n, y i)
    rw [Finset.sum_sub_distrib]
    linarith
  calc _ ≤ ∑ i ∈ Finset.range n, (2 * m ^ 2 * x i ^ 2 + 2 * a * y i) := Finset.sum_le_sum h1
    _ = 2 * m ^ 2 * ∑ i ∈ Finset.range n, x i ^ 2 + 2 * a * ∑ i ∈ Finset.range n, y i := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by nlinarith [sq_nonneg m]

end LagrangianIntermittency.Laws.QuadVar
