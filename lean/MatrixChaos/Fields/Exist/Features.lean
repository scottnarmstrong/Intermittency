module

public import MatrixChaos.Common.Gaussian.Law
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! # Tensor features for matrix-valued Gaussian fields

Tensor a scalar kernel feature with each coordinate of the prescribed matrix Gaussian law.
The inner products of these features give the matrix covariance times the scalar kernel.
-/

public section

open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace

namespace MatrixChaos.Fields

variable {B : Type*} [MeasurableSpace B] {μ : Measure B} {d : ℕ}

private theorem fieldFeature_memLp {T : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hT : Gaussian.IsCovTensor T) (f : Lp ℝ 2 μ) (i j : Fin d) :
    MemLp (fun p : B × Matrix (Fin d) (Fin d) ℝ => f p.1 * p.2 i j) 2
      (μ.prod (Gaussian.gaussianMatrix T)) := by
  have hm : Measurable (fun p : B × Matrix (Fin d) (Fin d) ℝ => f p.1 * p.2 i j) :=
    ((Lp.stronglyMeasurable f).measurable.comp measurable_fst).mul
      (((continuous_id.matrix_elem i j).measurable).comp measurable_snd)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
  simp_rw [mul_pow]
  exact ((memLp_two_iff_integrable_sq (Lp.memLp f).aestronglyMeasurable).1 (Lp.memLp f)).mul_prod
    ((memLp_two_iff_integrable_sq ((Gaussian.hasCov_gaussianMatrix hT).1 i j).1.aestronglyMeasurable).1
      ((Gaussian.hasCov_gaussianMatrix hT).1 i j).1)

/-- The Hilbert-space feature of a single matrix entry. -/
noncomputable def fieldFeature {T : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hT : Gaussian.IsCovTensor T) (f : Lp ℝ 2 μ) (i j : Fin d) :
    Lp ℝ 2 (μ.prod (Gaussian.gaussianMatrix T)) :=
  (fieldFeature_memLp hT f i j).toLp _

theorem inner_fieldFeature [SFinite μ] {T : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hT : Gaussian.IsCovTensor T) (f g : Lp ℝ 2 μ) (i j k l : Fin d) :
    ⟪fieldFeature hT f i j, fieldFeature hT g k l⟫_ℝ = T i j k l * ⟪f, g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have hcov := congrFun (congrFun (congrFun (congrFun
    (Gaussian.hasCov_gaussianMatrix hT).2 i) j) k) l
  change (∫ M, M i j * M k l ∂Gaussian.gaussianMatrix T) = T i j k l at hcov
  calc
    _ = ∫ p : B × Matrix (Fin d) (Fin d) ℝ, (g p.1 * f p.1) * (p.2 i j * p.2 k l)
        ∂μ.prod (Gaussian.gaussianMatrix T) := by
      apply integral_congr_ae
      filter_upwards [(fieldFeature_memLp hT f i j).coeFn_toLp,
        (fieldFeature_memLp hT g k l).coeFn_toLp] with p hf hg
      change fieldFeature hT f i j p = _ at hf
      change fieldFeature hT g k l p = _ at hg
      rw [hf, hg, RCLike.inner_apply, conj_trivial]
      ring
    _ = (∫ x, g x * f x ∂μ) * (∫ M, M i j * M k l ∂Gaussian.gaussianMatrix T) :=
      integral_prod_mul (fun x => g x * f x) (fun M : Matrix (Fin d) (Fin d) ℝ => M i j * M k l)
    _ = _ := by rw [hcov, mul_comm]; rfl

end MatrixChaos.Fields
