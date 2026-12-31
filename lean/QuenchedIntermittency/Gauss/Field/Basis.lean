module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Moments.CovarianceBilinDual
import QuenchedIntermittency.Gauss.Field.Annihilator
import QuenchedIntermittency.Gauss.Field.Orthonormal
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.L2Space

/-! # Covariance vectors of a Gaussian measure and the Gaussian space (`07-flat.tex`, Lemma 9.4 route)

For a Gaussian Borel probability measure `μ` on a separable real Banach space `E`, the functionals
`ℓ ∈ E*` form a subspace of `L²(μ)`; Gram–Schmidt on a dense sequence gives `ℓ_i` with
`(ℓ_i)_{i<N}` orthonormal in `L²(μ)`, whose covariance vectors `h_i = ∫ ℓ_i(x) x dμ` span a
subspace whose closure has full measure (`qigfield_exists_basis`).  Only `MemLp id 2 μ`
(Fernique) is used, so no centring is needed. -/

public section

open MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace QuenchedIntermittency.Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The `L²(μ)` inner product of two functionals is the integral of their product. -/
theorem qigfield_inner_toLp [OpensMeasurableSpace E] {μ : Measure E} (h2 : MemLp id 2 μ) (a b : StrongDual ℝ E) :
    inner ℝ (StrongDual.toLpₗ μ 2 a) (StrongDual.toLpₗ μ 2 b) = ∫ x, a x * b x ∂μ := by
  rw [StrongDual.toLpₗ_apply h2, StrongDual.toLpₗ_apply h2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (h2.continuousLinearMap_comp a),
    MemLp.coeFn_toLp (h2.continuousLinearMap_comp b)] with x ha hb
  simp only [id] at ha hb
  simp [ha, hb, mul_comm]

/-- A functional applied to the covariance vector `∫ ℓ x • x ∂μ` is `∫ ℓ x * a x ∂μ`. -/
theorem qigfield_apply_integral_smul [CompleteSpace E] [OpensMeasurableSpace E] {μ : Measure E} (h2 : MemLp id 2 μ) (ℓ a : StrongDual ℝ E) :
    a (∫ x, ℓ x • x ∂μ) = ∫ x, ℓ x * a x ∂μ := by
  have hint : Integrable (fun x => ℓ x • x) μ := by
    refine ((h2.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).const_mul ‖ℓ‖).mono' ?_ ?_
    · exact (h2.continuousLinearMap_comp ℓ).aestronglyMeasurable.smul h2.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      calc ‖ℓ x • x‖ = ‖ℓ x‖ * ‖x‖ := norm_smul _ _
        _ ≤ ‖ℓ‖ * ‖x‖ * ‖x‖ := by gcongr; exact ℓ.le_opNorm x
        _ = ‖ℓ‖ * ‖x‖ ^ 2 := by ring
  rw [← ContinuousLinearMap.integral_comp_comm a hint]
  simp

/-- **The Gaussian space and the covariance vectors.** `ℓ_i(X)`, `i < N`, is orthonormal in `L²(μ)`
(`N ≤ ∞`, `ℓ_i = 0` for `i ≥ N`), `h_i = ∫ ℓ_i(x) x dμ`, and the closed span of the `h_i` has full
measure. -/
theorem qigfield_exists_basis [CompleteSpace E] [SeparableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] :
    ∃ (N : ℕ∞) (ℓ : ℕ → StrongDual ℝ E) (h : ℕ → E),
      (∀ i j : ℕ, (i : ℕ∞) < N → (j : ℕ∞) < N →
        ∫ x, ℓ i x * ℓ j x ∂μ = if i = j then (1 : ℝ) else 0) ∧
      (∀ i : ℕ, N ≤ i → ℓ i = 0) ∧
      (∀ i, h i = ∫ x, ℓ i x • x ∂μ) ∧
      μ (closure (Submodule.span ℝ (range h) : Set E)) = 1 := by
  have h2 : MemLp id 2 μ := IsGaussian.memLp_two_id
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨N, ℓ, hon, hN, hperp⟩ := qigfield_exists_orthonormal_seq (StrongDual.toLpₗ (𝕜 := ℝ) μ 2)
  refine ⟨N, ℓ, fun i => ∫ x, ℓ i x • x ∂μ, fun i j hi hj => ?_, hN, fun _ => rfl, ?_⟩
  · rw [← qigfield_inner_toLp h2]; exact hon i j hi hj
  set H := Submodule.span ℝ (range fun i => ∫ x, ℓ i x • x ∂μ)
  obtain ⟨b, hb1, hb2⟩ := qigfield_exists_dual_seq_ker H.topologicalClosure
    (Submodule.isClosed_topologicalClosure H)
  have hb : ∀ n, ∀ᵐ x ∂μ, b n x = 0 := fun n => by
    have h0 : StrongDual.toLpₗ μ 2 (b n) = 0 := by
      refine hperp _ ⟨b n, rfl⟩ fun i => ?_
      rw [qigfield_inner_toLp h2, ← qigfield_apply_integral_smul h2]
      exact hb1 n _ (H.le_topologicalClosure (Submodule.subset_span ⟨i, rfl⟩))
    rw [StrongDual.toLpₗ_apply h2] at h0
    filter_upwards [Lp.eq_zero_iff_ae_eq_zero.1 h0,
      MemLp.coeFn_toLp (h2.continuousLinearMap_comp (b n))] with x h3 h1
    simpa using h1.symm.trans h3
  refine (prob_compl_eq_zero_iff isClosed_closure.measurableSet).1 <|
    measure_mono_null (fun x hx => ?_) (measure_iUnion_null fun n => ae_iff.1 (hb n))
  by_contra hxn
  have := hb2 x fun n => by simpa using fun h => hxn (mem_iUnion.2 ⟨n, h⟩)
  exact hx (by rw [← Submodule.topologicalClosure_coe]; exact this)

end QuenchedIntermittency.Gauss
