module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space

/-! # Orthogonality of martingale differences for a reverse filtration

For a decreasing family of σ-algebras `𝓖`, the terms `a j (ξ j)`, with `a j` known at `𝓖 (j+1)`,
`ξ j` known at `𝓖 j` and `E[ξ j | 𝓖 (j+1)] = 0`, are pairwise orthogonal in `L²`. The coefficient
`a j` is a continuous linear map (a matrix) or, in the second form, a scalar. -/

public section

open MeasureTheory Finset
open scoped RealInnerProductSpace

namespace MatrixChaos

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]

/-- Reverse-martingale orthogonality, with linear-map coefficients. -/
theorem integral_norm_sum_sq_of_reverseMart {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {𝓖 : ℕ → MeasurableSpace Ω} (h𝓖 : Antitone 𝓖) (hle : ∀ j, 𝓖 j ≤ mΩ) (N : ℕ)
    {a : ℕ → Ω → F →L[ℝ] G} {ξ : ℕ → Ω → F}
    (ha : ∀ j < N, StronglyMeasurable[𝓖 (j + 1)] (a j))
    (hξ : ∀ j < N, StronglyMeasurable[𝓖 j] (ξ j)) (hξi : ∀ j < N, Integrable (ξ j) P)
    (haξ : ∀ j < N, MemLp (fun ω => a j ω (ξ j ω)) 2 P)
    (hc : ∀ j < N, P[ξ j | 𝓖 (j + 1)] =ᵐ[P] 0) :
    ∫ ω, ‖∑ j ∈ range N, a j ω (ξ j ω)‖ ^ 2 ∂P =
      ∑ j ∈ range N, ∫ ω, ‖a j ω (ξ j ω)‖ ^ 2 ∂P := by
  let f (j : ℕ) (ω : Ω) : G := a j ω (ξ j ω)
  have hint (i j : ℕ) (hi : i < N) (hj : j < N) : Integrable (fun ω => ⟪f j ω, f i ω⟫) P := by
    refine ((haξ j hj).norm.integrable_mul (haξ i hi).norm).mono'
      ((haξ j hj).aestronglyMeasurable.inner (haξ i hi).aestronglyMeasurable)
      (ae_of_all _ fun ω => norm_inner_le_norm (f j ω) (f i ω))
  have horth (i j : ℕ) (hij : i < j) (hj : j < N) : ∫ ω, ⟪f j ω, f i ω⟫ ∂P = 0 := by
    have hi : i < N := hij.trans hj
    have hf : StronglyMeasurable[𝓖 (i + 1)] (f j) :=
      isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
        (((ha j hj).mono (h𝓖 (by omega))).prodMk ((hξ j hj).mono (h𝓖 (Nat.succ_le_of_lt hij))))
    let Φ (ω : Ω) : F →L[ℝ] ℝ := (innerSL ℝ (f j ω)).comp (a i ω)
    have hΦ : StronglyMeasurable[𝓖 (i + 1)] Φ :=
      (((innerSL ℝ).continuous.comp continuous_fst).clm_comp
        continuous_snd).comp_stronglyMeasurable (hf.prodMk (ha i hi))
    have hpull := condExp_bilin_of_stronglyMeasurable_left (μ := P)
      (ContinuousLinearMap.id ℝ (F →L[ℝ] ℝ)) hΦ (hint i j hi hj) (hξi i hi)
    change ∫ ω, Φ ω (ξ i ω) ∂P = 0
    rw [← integral_condExp (μ := P) (f := fun ω => Φ ω (ξ i ω)) (hle (i + 1))]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hpull, hc i hi] with ω h₁ h₂
    refine h₁.trans ?_
    rw [h₂]
    exact map_zero (Φ ω)
  have hexpand (ω : Ω) : ‖∑ j ∈ range N, f j ω‖ ^ 2 =
      ∑ i ∈ range N, ∑ j ∈ range N, ⟪f j ω, f i ω⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_sum]
    simp only [sum_inner]
  change ∫ ω, ‖∑ j ∈ range N, f j ω‖ ^ 2 ∂P = ∑ j ∈ range N, ∫ ω, ‖f j ω‖ ^ 2 ∂P
  simp only [hexpand]
  rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
    hint i j (mem_range.mp hi) (mem_range.mp hj)]
  refine sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j hj => hint i j (mem_range.mp hi) (mem_range.mp hj),
    sum_eq_single_of_mem i hi]
  · simp only [real_inner_self_eq_norm_sq]
  intro j hj hji
  rcases lt_or_gt_of_ne hji with h | h
  · simp only [real_inner_comm (f i _)]
    exact horth j i h (mem_range.mp hi)
  · exact horth i j h (mem_range.mp hj)


end MatrixChaos
