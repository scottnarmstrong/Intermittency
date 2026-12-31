module

public import AnomalousScaling.Model.Core.Rotation
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.Order
import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic

/-! # The total variation of `e·𝓜 e` for a positive semidefinite matrix measure (09:10)

If `𝓜` is a matrix-valued measure whose values are positive semidefinite, the total variation of the
signed measure `E ↦ tr(𝓜(E) e eᵗ) = e·𝓜(E) e` is the measure `E ↦ e·𝓜(E) e`
(`zdiss_totalVariation_apply`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- The measure `μ_e`: the total variation of the signed measure `E ↦ tr(𝓜(E) e eᵗ) = e·𝓜(E) e`
(the `μe` of `tendsto_dissipation_pair_inviscid`). -/
@[expose] noncomputable def zdissMu (μ : VectorMeasure (Vec d) (Mat d)) (e : Vec d) : Measure (Vec d) :=
  SignedMeasure.totalVariation ((μ.mapRange ((Matrix.traceAddMonoidHom (Fin d) ℝ).comp
    (AddMonoidHom.mulRight (Matrix.vecMulVec e e)))
    (continuous_id.mul continuous_const).matrix_trace))

/-- The signed measure `E ↦ tr(𝓜(E) e eᵗ)` takes the value `e·𝓜(E) e`. -/
theorem zdiss_trace_apply (μ : VectorMeasure (Vec d) (Mat d)) (e : Vec d) (E : Set (Vec d)) :
    (μ.mapRange ((Matrix.traceAddMonoidHom (Fin d) ℝ).comp
      (AddMonoidHom.mulRight (Matrix.vecMulVec e e)))
      (continuous_id.mul continuous_const).matrix_trace) E = vecDot e (matVecMul (μ E) e) := by
  erw [VectorMeasure.mapRange_apply]
  simp only [AddMonoidHom.coe_comp, Function.comp_apply, Matrix.traceAddMonoidHom_apply,
    AddMonoidHom.coe_mulRight, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    vecDot, matVecMul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **The total variation of `e·𝓜 e`**: for positive semidefinite values it is `e·𝓜(·) e`. -/
theorem zdiss_totalVariation_apply (μ : VectorMeasure (Vec d) (Mat d)) (e : Vec d)
    (hpsd : ∀ E, MeasurableSet E → (μ E).PosSemidef) {E : Set (Vec d)} (hE : MeasurableSet E) :
    zdissMu μ e E = ENNReal.ofReal (vecDot e (matVecMul (μ E) e)) := by
  unfold zdissMu
  set s := μ.mapRange ((Matrix.traceAddMonoidHom (Fin d) ℝ).comp
      (AddMonoidHom.mulRight (Matrix.vecMulVec e e)))
      (continuous_id.mul continuous_const).matrix_trace with hs
  have hnn : ∀ F, MeasurableSet F → 0 ≤ s F := by
    intro F hF
    rw [hs, zdiss_trace_apply]
    have := (hpsd F hF).dotProduct_mulVec_nonneg e
    simpa [vecDot, matVecMul, dotProduct, Matrix.mulVec] using this
  have h0 : 0 ≤[Set.univ] s := by
    refine (VectorMeasure.le_restrict_univ_iff_le _ _).2 ?_
    rw [VectorMeasure.le_iff]
    intro F hF
    simpa using hnn F hF
  have hρ := SignedMeasure.toMeasureOfZeroLE_toSignedMeasure s h0
  set ρ := SignedMeasure.toMeasureOfZeroLE s Set.univ MeasurableSet.univ h0 with hρdef
  have hvar : SignedMeasure.totalVariation s = ρ := by
    rw [SignedMeasure.totalVariation_eq_variation, ← hρ, Measure.variation_toSignedMeasure]
  rw [hvar, ← ENNReal.ofReal_toReal (measure_ne_top ρ E), ← measureReal_def,
    SignedMeasure.toMeasureOfZeroLE_real_apply s h0 MeasurableSet.univ hE, Set.univ_inter, hs,
    zdiss_trace_apply]

end IntermittentField
