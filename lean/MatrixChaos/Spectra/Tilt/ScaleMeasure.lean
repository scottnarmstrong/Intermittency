module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The image of a measure on `ℝ^d` in the coordinates of the scale `e^{-n}`. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ}

/-- The image of `e^{-dn} μ` under `y ↦ e^{-n} y`. -/
@[expose] noncomputable def scaleMeasure (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  Measure.map (fun y => Real.exp (-(n : ℝ)) • y) (ENNReal.ofReal (Real.exp (-(d * (n : ℝ)))) • μ)

private noncomputable def scaleHomeo (d n : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
  Homeomorph.smulOfNeZero _ (Real.exp_pos (-(n : ℝ))).ne'

private theorem measurable_scale (n : ℕ) :
    Measurable fun y : EuclideanSpace ℝ (Fin d) => Real.exp (-(n : ℝ)) • y :=
  (scaleHomeo d n).continuous.measurable

theorem scaleMeasure_apply (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    scaleMeasure n μ A = ENNReal.ofReal (Real.exp (-(d * (n : ℝ)))) *
      μ ((fun y => Real.exp (-(n : ℝ)) • y) ⁻¹' A) := by
  rw [scaleMeasure, Measure.map_apply (measurable_scale n) hA,
    Measure.smul_apply, smul_eq_mul]

theorem measurable_scaleMeasure (n : ℕ) :
    Measurable (scaleMeasure n : Measure (EuclideanSpace ℝ (Fin d)) → _) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp_rw [scaleMeasure_apply n _ hA]
  exact (Measure.measurable_coe (measurable_scale n hA)).const_mul _

theorem scaleMeasure_volume (n : ℕ) :
    scaleMeasure n (volume : Measure (EuclideanSpace ℝ (Fin d))) = volume := by
  have h := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (Real.exp_pos (-(n : ℝ))).ne'
  rw [scaleMeasure, Measure.map_smul _ (measurable_scale n).aemeasurable]
  refine (congrArg (ENNReal.ofReal (Real.exp (-(d * (n : ℝ)))) • ·) h).trans ?_
  rw [smul_smul, ← ENNReal.ofReal_mul (Real.exp_nonneg _), finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
  simp

instance (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure μ] :
    IsLocallyFiniteMeasure (scaleMeasure n μ) := by
  have : IsFiniteMeasureOnCompacts (scaleMeasure n μ) := ⟨fun K hK => by
    rw [scaleMeasure_apply n μ hK.measurableSet]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((scaleHomeo d n).isCompact_preimage.2 hK).measure_lt_top⟩
  infer_instance

theorem integral_scaleMeasure (n : ℕ) (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, f x ∂scaleMeasure n μ =
      Real.exp (-(d * (n : ℝ))) * ∫ y, f (Real.exp (-(n : ℝ)) • y) ∂μ := by
  rw [scaleMeasure]
  refine ((scaleHomeo d n).measurableEmbedding.integral_map f).trans ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
  rfl

theorem locallyIntegrable_scaleMeasure {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LocallyIntegrable (fun y => f (Real.exp (-(n : ℝ)) • y)) μ) :
    LocallyIntegrable f (scaleMeasure n μ) := by
  refine (locallyIntegrable_map_homeomorph (scaleHomeo d n)).2 fun x => ?_
  obtain ⟨U, hU, hi⟩ := hf x
  refine ⟨U, hU, ?_⟩
  rw [IntegrableOn, Measure.restrict_smul]
  exact Integrable.smul_measure hi ENNReal.ofReal_ne_top

/-- Rescaled densities converge against a test when the densities converge in the coordinates of
the scale. -/
theorem tendsto_integral_scaleMeasure {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {q : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    (h : Tendsto (fun j => ∫ y, f (Real.exp (-(n : ℝ)) • y) * q j (Real.exp (-(n : ℝ)) • y))
      atTop (𝓝 (∫ y, f (Real.exp (-(n : ℝ)) • y) ∂μ))) :
    Tendsto (fun j => ∫ x, f x * q j x) atTop (𝓝 (∫ x, f x ∂scaleMeasure n μ)) := by
  rw [integral_scaleMeasure]
  refine (h.const_mul _).congr fun j => ?_
  rw [← integral_scaleMeasure n volume (fun x => f x * q j x), scaleMeasure_volume]

end MatrixChaos.Spectra
