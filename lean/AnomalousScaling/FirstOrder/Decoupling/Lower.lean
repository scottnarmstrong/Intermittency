module

public import AnomalousScaling.FirstOrder.Decoupling.Resample
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The mean over the upper shells

`decLower` is the mean of a matrix over the shells above the scale `l`: a version of the
conditional expectation given the shells up to `l` (AZ `sections/13-first-order.tex:527-547`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (matrixOperatorNorm matrixOperatorNorm_nonneg vecNorm
  abs_entry_le_matrixOperatorNorm)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

variable {d : ℕ} {n L' L m : ℤ}

/-- The mean over the shells above `l`, as a function of the other shells. -/
@[expose] noncomputable def decLower (M : ABKModel d) (l : ℤ) (S : (ℤ → ShellField d) → Mat d)
    (ω₀ : ℤ → ShellField d) : Mat d :=
  fun a b ↦ ∫ ω, S (decMerge (Set.Iic l)ᶜ (ω₀, ω)) a b ∂M.P.toMeasure

theorem dec_lower_spec (M : ABKModel d) (l : ℤ) {S : (ℤ → ShellField d) → Mat d}
    (hSm : ∀ a b, Measurable fun ω ↦ S ω a b)
    (hSi : ∀ a b, Integrable (fun ω ↦ S ω a b) M.P.toMeasure) (a b : Fin d) :
    Integrable (fun ω ↦ decLower M l S ω a b) M.P.toMeasure ∧
      Measurable (fun ω ↦ decLower M l S ω a b) ∧
      ∫ ω, decLower M l S ω a b ∂M.P.toMeasure = ∫ ω, S ω a b ∂M.P.toMeasure := by
  have hq := measurePreserving_decMerge M (Set.Iic l)ᶜ
  have h : Integrable (fun x : (ℤ → ShellField d) × (ℤ → ShellField d) ↦
      S (decMerge (Set.Iic l)ᶜ x) a b) (M.P.toMeasure.prod M.P.toMeasure) :=
    hq.integrable_comp_of_integrable (hSi a b)
  refine ⟨h.integral_prod_left, ((stronglyMeasurable_integral_decMerge M (Set.Iic l)
    (hSm a b).stronglyMeasurable).mono (shellsSigma_le_pi _)).measurable, ?_⟩
  change ∫ ω₀, ∫ ω, S (decMerge (Set.Iic l)ᶜ (ω₀, ω)) a b ∂M.P.toMeasure ∂M.P.toMeasure = _
  rw [integral_integral
    (f := fun ω₀ ω ↦ S (decMerge (Set.Iic l)ᶜ (ω₀, ω)) a b) h]
  conv_rhs => rw [← hq.map_eq]
  exact (integral_map hq.measurable.aemeasurable (hSm a b).aestronglyMeasurable).symm

/-- The largest operator norm is at most the sum of the moduli of the entries. -/
theorem dec_opNorm_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → Mat d} (hX : ∀ a b, Integrable (fun ω ↦ X ω a b) μ) :
    Integrable (fun ω ↦ matrixOperatorNorm (X ω)) μ := by
  have hXm : AEStronglyMeasurable X μ :=
    AEMeasurable.aestronglyMeasurable (β := Fin d → Fin d → ℝ)
      (AEMeasurable.of_eval fun a ↦ AEMeasurable.of_eval fun b ↦ (hX a b).aemeasurable)
  have hc : Continuous (matrixOperatorNorm : Mat d → ℝ) :=
    Algsuperdiff.Frozen.Assumptions.ShellField.continuous_matrixOperatorNorm
  have hX' : Integrable (fun ω ↦ (X ω : Fin d → Fin d → ℝ)) μ :=
    Integrable.of_eval fun a ↦ Integrable.of_eval fun b ↦ hX a b
  let T : (Fin d → Fin d → ℝ) →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    { toFun := fun A ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Matrix.of A)
      map_add' := fun A B ↦ map_add (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ))
        (Matrix.of A) (Matrix.of B)
      map_smul' := fun c A ↦ map_smul (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ))
        c (Matrix.of A) }
  refine (hX'.norm.const_mul ‖LinearMap.toContinuousLinearMap T‖).mono'
    (hc.comp_aestronglyMeasurable hXm) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (matrixOperatorNorm_nonneg _)]
  exact (LinearMap.toContinuousLinearMap T).le_opNorm (X ω : Fin d → Fin d → ℝ)

end AnomalousScaling.FirstOrder
