module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration

/-! # Orthogonality of independent centred vectors

Step D4 of `sections/13-bshells.tex`. The mean square of a sum of pairwise independent centred
vectors of a Hilbert space is the sum of the mean squares; if the vectors are only independent within
the classes of a finite partition, the number of classes is lost. -/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace QuenchedIntermittency.ShellTiltLaw

variable {Ω ι H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] [BorelSpace H]

/-- Pairwise independent centred vectors of a Hilbert space are orthogonal in the mean. -/
theorem integral_norm_sum_sq_eq (s : Finset ι) {Y : ι → Ω → H} (hY : ∀ i ∈ s, MemLp (Y i) 2 μ)
    [IsFiniteMeasure μ] (h0 : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 0)
    (hind : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IndepFun (Y i) (Y j) μ) :
    ∫ ω, ‖∑ i ∈ s, Y i ω‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ := by
  have hint (i) (hi : i ∈ s) (j) (hj : j ∈ s) : Integrable (fun ω ↦ ⟪Y i ω, Y j ω⟫_ℝ) μ :=
    (L2.integrable_inner (𝕜 := ℝ) ((hY i hi).toLp _) ((hY j hj).toLp _)).congr (by
      filter_upwards [(hY i hi).coeFn_toLp, (hY j hj).coeFn_toLp] with ω h1 h2
      rw [h1, h2])
  have hexp (ω : Ω) : ‖∑ i ∈ s, Y i ω‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, ⟪Y i ω, Y j ω⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
  have hself (i : ι) : ∫ ω, ‖Y i ω‖ ^ 2 ∂μ = ∫ ω, ⟪Y i ω, Y i ω⟫_ℝ ∂μ :=
    integral_congr_ae (.of_forall fun ω ↦ (real_inner_self_eq_norm_sq _).symm)
  rw [integral_congr_ae (.of_forall hexp), Finset.sum_congr rfl fun i _ ↦ hself i, integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦ hint i hi j hj]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum _ fun j hj ↦ hint i hi j hj]
  refine Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ ?_
  have h := (hind i hi j hj hji.symm).integral_bilin ((hY i hi).integrable one_le_two)
    ((hY j hj).integrable one_le_two) (innerSL ℝ (E := H))
  refine h.trans ?_
  rw [h0 i hi, map_zero]
  rfl

/-- The mean square of a sum of centred vectors which are independent within the classes of a finite
partition. -/
theorem integral_norm_sum_sq_le {κ : Type*} [Fintype κ] [DecidableEq κ] (c : ι → κ) (s : Finset ι)
    {Y : ι → Ω → H} (hY : ∀ i ∈ s, MemLp (Y i) 2 μ) [IsFiniteMeasure μ]
    (h0 : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 0)
    (hind : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i = c j → IndepFun (Y i) (Y j) μ) :
    ∫ ω, ‖∑ i ∈ s, Y i ω‖ ^ 2 ∂μ ≤ Fintype.card κ * ∑ i ∈ s, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ := by
  have hm (t : Finset ι) (ht : t ⊆ s) : MemLp (fun ω ↦ ∑ i ∈ t, Y i ω) 2 μ :=
    memLp_finsetSum _ fun i hi ↦ hY i (ht hi)
  have hsq (t : Finset ι) (ht : t ⊆ s) : Integrable (fun ω ↦ ‖∑ i ∈ t, Y i ω‖ ^ 2) μ :=
    (hm t ht).norm.integrable_sq
  have hpt (ω : Ω) : ‖∑ i ∈ s, Y i ω‖ ^ 2 ≤
      Fintype.card κ * ∑ k : κ, ‖∑ i ∈ s with c i = k, Y i ω‖ ^ 2 := by
    rw [← Finset.sum_fiberwise s c]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    exact sq_sum_le_card_mul_sum_sq
  calc ∫ ω, ‖∑ i ∈ s, Y i ω‖ ^ 2 ∂μ
      ≤ ∫ ω, Fintype.card κ * ∑ k : κ, ‖∑ i ∈ s with c i = k, Y i ω‖ ^ 2 ∂μ :=
        integral_mono (hsq s subset_rfl) ((integrable_finsetSum _ fun k _ ↦
          hsq _ (Finset.filter_subset _ _)).const_mul _) hpt
    _ = Fintype.card κ * ∑ k : κ, ∑ i ∈ s with c i = k, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum _ fun k _ ↦ hsq _ (Finset.filter_subset _ _)]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ integral_norm_sum_sq_eq _
          (fun i hi ↦ hY i (Finset.mem_filter.1 hi).1) (fun i hi ↦ h0 i (Finset.mem_filter.1 hi).1)
          fun i hi j hj hij ↦ hind i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij
            ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
    _ = _ := by rw [Finset.sum_fiberwise]

end QuenchedIntermittency.ShellTiltLaw
