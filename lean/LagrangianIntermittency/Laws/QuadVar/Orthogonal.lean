module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Orthogonality of martingale differences

If `g ∈ L²` has vanishing conditional expectation given `m'` and `f ∈ L²` is `m'`-measurable then
`∫ f g = 0`; hence `∫ (∑_{i<n} D_i)² = ∑_{i<n} ∫ D_i²` for `L²` martingale differences `D_i`
adapted to an increasing sequence of σ-algebras.
-/

public section

open MeasureTheory

namespace LagrangianIntermittency.Laws.QuadVar

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- An `m'`-measurable `L²` function is orthogonal to an `L²` function of vanishing
`m'`-conditional expectation. -/
lemma llqv_integral_mul_eq_zero {m' : MeasurableSpace Ω} (hm : m' ≤ m0) {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m'] f) (hf2 : MemLp f 2 P) (hg2 : MemLp g 2 P)
    (hg : P[g | m'] =ᵐ[P] 0) : ∫ ω, f ω * g ω ∂P = 0 := by
  have hfg : Integrable (f * g) P := hf2.integrable_mul hg2
  have h := condExp_mul_of_stronglyMeasurable_left hf hfg (hg2.integrable one_le_two)
  have h0 : ∫ ω, P[f * g | m'] ω ∂P = 0 := by
    rw [integral_congr_ae (h.trans ?_) (g := 0)]
    · simp
    · filter_upwards [hg] with ω hω
      simp [hω]
  rw [integral_condExp hm] at h0
  exact h0

/-- The second moment of a sum of `L²` martingale differences is the sum of the second moments. -/
lemma llqv_integral_sq_sum {ℱ : ℕ → MeasurableSpace Ω} (hmono : Monotone ℱ) (hle : ∀ n, ℱ n ≤ m0)
    {D : ℕ → Ω → ℝ} (n : ℕ) (hmeas : ∀ i < n, StronglyMeasurable[ℱ (i + 1)] (D i))
    (hL2 : ∀ i < n, MemLp (D i) 2 P) (hcond : ∀ i < n, P[D i | ℱ i] =ᵐ[P] 0) :
    ∫ ω, (∑ i ∈ Finset.range n, D i ω) ^ 2 ∂P = ∑ i ∈ Finset.range n, ∫ ω, D i ω ^ 2 ∂P := by
  induction n with
  | zero => simp
  | succ n ih =>
    replace ih := ih (fun i hi ↦ hmeas i (by omega)) (fun i hi ↦ hL2 i (by omega))
      (fun i hi ↦ hcond i (by omega))
    have hL2n := hL2 n n.lt_succ_self
    have hcondn := hcond n n.lt_succ_self
    have hS : MemLp (fun ω ↦ ∑ i ∈ Finset.range n, D i ω) 2 P := by
      have := memLp_finsetSum' (Finset.range n) fun i hi ↦ hL2 i (by simp at hi; omega)
      rwa [show (∑ i ∈ Finset.range n, D i) = fun ω ↦ ∑ i ∈ Finset.range n, D i ω by
        ext ω; simp] at this
    have hSm : StronglyMeasurable[ℱ n] fun ω ↦ ∑ i ∈ Finset.range n, D i ω :=
      Finset.stronglyMeasurable_fun_sum _ fun i hi ↦
        (hmeas i (by simp at hi; omega)).mono (hmono (Finset.mem_range.1 hi))
    have hx := llqv_integral_mul_eq_zero (hle n) hSm hS hL2n hcondn
    have h1 := hS.integrable_sq
    have h2 : Integrable (fun ω ↦ 2 * ((∑ i ∈ Finset.range n, D i ω) * D n ω)) P :=
      (hS.integrable_mul hL2n).const_mul 2
    have h3 := hL2n.integrable_sq
    have : ∀ ω, (∑ i ∈ Finset.range (n + 1), D i ω) ^ 2 = (∑ i ∈ Finset.range n, D i ω) ^ 2
        + 2 * ((∑ i ∈ Finset.range n, D i ω) * D n ω) + D n ω ^ 2 := fun ω ↦ by
      rw [Finset.sum_range_succ]; ring
    simp_rw [this]
    have h12 : Integrable (fun ω ↦ (∑ i ∈ Finset.range n, D i ω) ^ 2
        + 2 * ((∑ i ∈ Finset.range n, D i ω) * D n ω)) P := h1.add h2
    rw [integral_add h12 h3, integral_add h1 h2, integral_const_mul, hx, ih,
      Finset.sum_range_succ]
    simp
