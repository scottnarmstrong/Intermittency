module

public import AnomalousScaling.Frozen.Defs.matInner
import IntermittentField.Block.Remainders.Columns
import Mathlib.Probability.Independence.Integration
import AnomalousScaling.FirstOrder.Decoupling.Upper

/-! # Frobenius inequalities for the decomposition of `𝔹_{□_m,Q} - 𝔹_{V_z,Q}` -/

public section

open Homogenization Homogenization.Book.Ch02 AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

/-- `|X + Y + Z|_F² ≤ 3 (|X|_F² + |Y|_F² + |Z|_F²)`. -/
theorem gndesc_matInner_add3_le (X Y Z : Mat d) :
    matInner (X + Y + Z) (X + Y + Z) ≤ 3 * (matInner X X + matInner Y Y + matInner Z Z) := by
  simp only [FirstOrder.dec_matInner_eq, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
  nlinarith [sq_nonneg (X a b - Y a b), sq_nonneg (Y a b - Z a b), sq_nonneg (X a b - Z a b)]

/-- `|B S|_F ≤ |S|_op |B|_F`, squared. -/
theorem gndesc_matInner_mul_le (B S : Mat d) :
    matInner (B * S) (B * S) ≤ matrixOperatorNorm S ^ 2 * matInner B B := by
  rw [bkrem_matInner_self_eq_sum, bkrem_matInner_self_eq_sum B, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (vecNorm_nonneg _) (bkrem_vecNorm_transpose_mul_le B S _) 2

/-- The Frobenius square is nonnegative. -/
theorem gndesc_matInner_self_nonneg (X : Mat d) : 0 ≤ matInner X X := by
  simp only [FirstOrder.dec_matInner_eq]
  exact Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_self_nonneg _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}

/-- `X ↦ |X|_F²` is continuous. -/
theorem gndesc_continuous_matInner_self : Continuous fun X : Mat d ↦ matInner X X := by
  simp only [FirstOrder.dec_matInner_eq]
  fun_prop

/-- `X ↦ |X|_op` is measurable. -/
theorem gndesc_measurable_matrixOperatorNorm :
    Measurable fun X : Mat d ↦ matrixOperatorNorm X :=
  Algsuperdiff.Frozen.Assumptions.ShellField.continuous_matrixOperatorNorm.measurable

/-- A product of a.e. measurable random matrices is a.e. measurable. -/
theorem gndesc_aemeasurable_mul {U V : Ω → Mat d} (hU : AEMeasurable U μ) (hV : AEMeasurable V μ) :
    AEMeasurable (fun ω ↦ U ω * V ω) μ := by
  refine aemeasurable_pi_iff.2 fun a ↦ aemeasurable_pi_iff.2 fun b ↦ ?_
  simp only [Matrix.mul_apply]
  refine Finset.aemeasurable_fun_sum _ fun k _ ↦ ?_
  exact (((measurable_pi_apply k).comp_aemeasurable (aemeasurable_pi_iff.1 hU a))).mul
    ((measurable_pi_apply b).comp_aemeasurable (aemeasurable_pi_iff.1 hV k))

/-- If `T` is independent of the family `Φ` and `B = ψ ∘ Φ`, then `E |B T|_F² ≤ E |B|_F² · E |T|_op²`. -/
theorem gndesc_lintegral_mul_indep {Z : Type*} [MeasurableSpace Z] {Φ : Ω → Z} {Tf : Ω → Mat d}
    (hT : Measurable Tf) {ψ : Z → Mat d} (hψ : Measurable ψ)
    (hB : AEMeasurable (fun ω ↦ ψ (Φ ω)) μ) (hind : ProbabilityTheory.IndepFun Tf Φ μ) :
    ∫⁻ ω, ENNReal.ofReal (matInner (ψ (Φ ω) * Tf ω) (ψ (Φ ω) * Tf ω)) ∂μ ≤
      (∫⁻ ω, ENNReal.ofReal (matInner (ψ (Φ ω)) (ψ (Φ ω))) ∂μ) *
        ∫⁻ ω, ENNReal.ofReal (matrixOperatorNorm (Tf ω) ^ 2) ∂μ := by
  have h1 : Measurable fun x : Mat d ↦ ENNReal.ofReal (matrixOperatorNorm x ^ 2) :=
    (gndesc_measurable_matrixOperatorNorm.pow_const 2).ennreal_ofReal
  have h2 : Measurable fun z : Z ↦ ENNReal.ofReal (matInner (ψ z) (ψ z)) :=
    (gndesc_continuous_matInner_self.measurable.comp hψ).ennreal_ofReal
  have hind' := (hind.comp h1 h2).symm
  rw [← ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' (f := fun ω ↦
    ENNReal.ofReal (matInner (ψ (Φ ω)) (ψ (Φ ω)))) (g := fun ω ↦
    ENNReal.ofReal (matrixOperatorNorm (Tf ω) ^ 2))
    ((gndesc_continuous_matInner_self.measurable.comp_aemeasurable hB).ennreal_ofReal)
    (h1.comp hT).aemeasurable hind']
  refine MeasureTheory.lintegral_mono fun ω ↦ ?_
  rw [← ENNReal.ofReal_mul (gndesc_matInner_self_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by
    rw [mul_comm]
    exact gndesc_matInner_mul_le _ _)

/-- The pointwise decomposition `𝔹_m - 𝔹_L = 𝔹_L T + 𝔹_{L'} Σ + R` of `06:29`. -/
theorem gndesc_matInner_decomp_le (Bm BL BL' Tf Sig : Mat d) :
    matInner (Bm - BL) (Bm - BL) ≤ 3 * (matInner (BL * Tf) (BL * Tf) +
      matInner (BL' * Sig) (BL' * Sig) +
      matInner (Bm - BL * (1 + Tf) - BL' * Sig) (Bm - BL * (1 + Tf) - BL' * Sig)) := by
  have := gndesc_matInner_add3_le (BL * Tf) (BL' * Sig) (Bm - BL * (1 + Tf) - BL' * Sig)
  have e : Bm - BL = BL * Tf + BL' * Sig + (Bm - BL * (1 + Tf) - BL' * Sig) := by
    noncomm_ring
  rw [e]
  exact this

end IntermittentField
