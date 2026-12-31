module

public import QuenchedIntermittency.Frozen.Defs.Flat_qigramComb
public import QuenchedIntermittency.Frozen.Defs.Flat_qigramMatrix
import Mathlib.MeasureTheory.Function.L2Space

/-! # The quadratic form of the Gram matrix (`07-flat.tex:13`, Lemma 9.1(a), first claim)

For `U_a ∈ L²(Q)` and `|Q| < ∞`: `ξ · G_Q(U) ξ = |Q|⁻¹ ∫_Q (∑ ξ_a (U_a - (U_a)_Q))²`, and
`(G_Q(U) ξ)_a = |Q|⁻¹ ∫_Q (U_a - (U_a)_Q) · ∑ ξ_b (U_b - (U_b)_Q)`. -/

public section

namespace QuenchedIntermittency.Flat

open MeasureTheory

variable {d : ℕ} {Q : Set (Fin d → ℝ)} {U : Fin d → (Fin d → ℝ) → ℝ}

/-- The restriction of Lebesgue measure to a set of finite measure is finite. -/
theorem qigram_isFinite (hQ : volume Q ≠ ⊤) : IsFiniteMeasure (volume.restrict Q) :=
  ⟨by simpa [Measure.restrict_apply_univ] using lt_top_iff_ne_top.2 hQ⟩

/-- The centred fields of `L²(Q)` functions are in `L²(Q)`. -/
theorem qigram_memLp_osc (hQ : volume Q ≠ ⊤) (hU : ∀ a, MemLp (U a) 2 (volume.restrict Q))
    (a : Fin d) : MemLp (qigramOsc Q U a) 2 (volume.restrict Q) := by
  have := qigram_isFinite hQ
  exact (hU a).sub (memLp_const _)

/-- The combinations of the centred fields are in `L²(Q)`. -/
theorem qigram_memLp_comb (hQ : volume Q ≠ ⊤) (hU : ∀ a, MemLp (U a) 2 (volume.restrict Q))
    (ξ : Fin d → ℝ) : MemLp (qigramComb Q U ξ) 2 (volume.restrict Q) :=
  memLp_finsetSum _ fun a _ ↦ (qigram_memLp_osc hQ hU a).const_mul (ξ a)

/-- The entries of `G_Q(U)` as normalised integrals. -/
theorem qigram_apply (Q : Set (Fin d → ℝ)) (U : Fin d → (Fin d → ℝ) → ℝ) (a b : Fin d) :
    qigramMatrix Q U a b =
      ((volume Q).toReal)⁻¹ * ∫ x in Q, qigramOsc Q U a x * qigramOsc Q U b x := by
  simp [qigramMatrix, setAverage_eq, Measure.real]

/-- `(G_Q(U) ξ)_a = |Q|⁻¹ ∫_Q (U_a - (U_a)_Q) ∑_b ξ_b (U_b - (U_b)_Q)`. -/
theorem qigram_mulVec_apply (hQ : volume Q ≠ ⊤) (hU : ∀ a, MemLp (U a) 2 (volume.restrict Q))
    (ξ : Fin d → ℝ) (a : Fin d) :
    (qigramMatrix Q U).mulVec ξ a =
      ((volume Q).toReal)⁻¹ * ∫ x in Q, qigramOsc Q U a x * qigramComb Q U ξ x := by
  have hint : ∀ b, Integrable (fun x ↦ qigramOsc Q U a x * (ξ b * qigramOsc Q U b x))
      (volume.restrict Q) := fun b ↦
    ((qigram_memLp_osc hQ hU a).integrable_mul ((qigram_memLp_osc hQ hU b).const_mul (ξ b)))
  simp only [Matrix.mulVec, dotProduct, qigram_apply, qigramComb, Finset.mul_sum]
  rw [integral_finsetSum _ fun b _ ↦ hint b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have : ∫ x in Q, qigramOsc Q U a x * (ξ b * qigramOsc Q U b x) =
      (∫ x in Q, qigramOsc Q U a x * qigramOsc Q U b x) * ξ b := by
    rw [← integral_mul_const]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  rw [this]
  ring

/-- `ξ · G_Q(U) ξ = |Q|⁻¹ ∫_Q (∑ ξ_a (U_a - (U_a)_Q))²`. -/
theorem qigram_quad (hQ : volume Q ≠ ⊤) (hU : ∀ a, MemLp (U a) 2 (volume.restrict Q))
    (ξ : Fin d → ℝ) :
    ξ ⬝ᵥ (qigramMatrix Q U).mulVec ξ =
      ((volume Q).toReal)⁻¹ * ∫ x in Q, qigramComb Q U ξ x ^ 2 := by
  have hint : ∀ a, Integrable (fun x ↦ ξ a * (qigramOsc Q U a x * qigramComb Q U ξ x))
      (volume.restrict Q) := fun a ↦
    (((qigram_memLp_osc hQ hU a).integrable_mul (qigram_memLp_comb hQ hU ξ)).const_mul (ξ a))
  simp only [dotProduct, qigram_mulVec_apply hQ hU]
  have : ∀ a, ξ a * (((volume Q).toReal)⁻¹ * ∫ x in Q, qigramOsc Q U a x * qigramComb Q U ξ x) =
      ((volume Q).toReal)⁻¹ * ∫ x in Q, ξ a * (qigramOsc Q U a x * qigramComb Q U ξ x) := by
    intro a
    rw [integral_const_mul]; ring
  simp only [this, ← Finset.mul_sum]
  rw [← integral_finsetSum _ fun a _ ↦ hint a]
  congr 2
  ext x
  simp only [qigramComb, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  ring

end QuenchedIntermittency.Flat
