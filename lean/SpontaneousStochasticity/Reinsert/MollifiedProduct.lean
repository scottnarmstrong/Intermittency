module

public import Homogenization.Ambient.CoefficientFieldHilbert
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The matrix products in the mollified comparison forcing -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Homogenization.Book MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_matrix_apply_aestronglyMeasurable {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → Mat d} {U : Ω → HilbertVec d}
    (hA : AEStronglyMeasurable A μ) (hU : AEStronglyMeasurable U μ) :
    AEStronglyMeasurable (fun ω => matToHilbertOperator d (A ω) (U ω)) μ := by
  have hc : Continuous (fun x : Mat d × HilbertVec d => matToHilbertOperator d x.1 x.2) :=
    ((matToHilbertOperator d).continuous.comp continuous_fst).clm_apply continuous_snd
  have hp : AEStronglyMeasurable (fun ω : Ω => (A ω, U ω)) μ := hA.prodMk hU
  change AEStronglyMeasurable ((fun x : Mat d × HilbertVec d =>
    matToHilbertOperator d x.1 x.2) ∘ fun ω => (A ω, U ω)) μ
  exact hc.comp_aestronglyMeasurable hp

/-- The two pointwise matrix products in sections/05-contraction.tex:325
and :346 obey Hölder with the Frobenius coefficient size. The first
correction uses orders 160/11 and 32, the even correction orders 8 and 8. -/
theorem reinsertion_mollified_matrix_moment {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p q r : ℝ≥0∞} [ENNReal.HolderTriple p q r]
    {A : Ω → Mat d} {U : Ω → HilbertVec d}
    (hA : AEStronglyMeasurable A μ)
    (hAₚ : MemLp (fun ω => Ch02.matrixFrobeniusNorm (A ω)) p μ)
    (hU : MemLp U q μ) :
    let F := fun ω => matToHilbertOperator d (A ω) (U ω)
    MemLp F r μ ∧ eLpNorm F r μ ≤
      eLpNorm (fun ω => Ch02.matrixFrobeniusNorm (A ω)) p μ * eLpNorm U q μ := by
  intro F
  let L := fun ω => Ch02.matrixFrobeniusNorm (A ω)
  have hm : AEStronglyMeasurable F μ := reinsertion_matrix_apply_aestronglyMeasurable hA hU.aestronglyMeasurable
  have hpoint : ∀ᵐ ω ∂μ, ‖F ω‖ ≤ ‖(L • U) ω‖ := by
    refine Filter.Eventually.of_forall fun ω => ?_
    change ‖matToHilbertOperator d (A ω) (U ω)‖ ≤ ‖L ω • U ω‖
    rw [norm_smul, Real.norm_of_nonneg (Ch02.matrixFrobeniusNorm_nonneg _)]
    refine ((matToHilbertOperator d (A ω)).le_opNorm (U ω)).trans ?_
    exact mul_le_mul_of_nonneg_right (Ch02.matrixOperatorNorm_le_matrixFrobeniusNorm _) (norm_nonneg _)
  have hLp : MemLp (L • U) r μ := MemLp.smul (p := p) (q := q) (r := r) (φ := L) (f := U) hAₚ hU
  have hn := eLpNorm_mono_ae (p := r) (g := L • U) hm hpoint
  exact ⟨memLp_iff.mpr (hn.trans_lt hLp.eLpNorm_lt_top),
    hn.trans (eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r) (φ := L) (f := U)
      hAₚ.aestronglyMeasurable hU.aestronglyMeasurable)⟩

end SpontaneousStochasticity.Reinsert
