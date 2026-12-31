module

public import SpontaneousStochasticity.Grad.Realization
public import SpontaneousStochasticity.Grad.BoundedSolve
import SpontaneousStochasticity.Shell.Actions
import Mathlib.MeasureTheory.Function.L2Space

/-! # The stationary pairing read through the expansion weight -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad
open scoped ENNReal InnerProductSpace

/-- A spatial probability window and a bounded test function of average
one-half recover the expectation of the stationary signed pairing.
The two inputs represent the full forward and adjoint gradients. -/
theorem omission_weighted_stationary_pairing {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}
    (hP : ShellLaw d gamma cstar P) (η : Measure (Vec d)) [IsProbabilityMeasure η]
    (χ : Vec d → ℝ) (hχ : Measurable χ) {C : ℝ} (hb : ∀ x, ‖χ x‖ ≤ C)
    (hmean : (∫ x, χ x ∂η) = 1 / 2)
    (V W : ShellGradientL2 P) (ν : ℝ) :
    let f := fun ω x => χ x * (ν * vecDot (shellRealization V ω x).toVec (shellRealization W ω x).toVec)
    Integrable (Function.uncurry f) (P.toMeasure.prod η) ∧
      ν * ⟪V, W⟫_ℝ = 2 * ∫ ω, ∫ x, f ω x ∂η ∂P.toMeasure := by
  intro f
  let μ := P.toMeasure
  let Ξ := fun ω => ν * ⟪V ω, W ω⟫_ℝ
  have hΞ : Integrable Ξ μ := (memLp_one_iff_integrable.mp
    ((innerSL ℝ (E := HilbertVec d)).memLp_of_bilin 1 (Lp.memLp V) (Lp.memLp W))).const_mul ν
  let B := Function.uncurry (shellRealization Ξ)
  have hB : Integrable B (μ.prod η) :=
    memLp_one_iff_integrable.mp (memLp_shellRealization (memLp_one_iff_integrable.mpr hΞ) hP η)
  have hf : Function.uncurry f = fun p => χ p.2 * B p := by
    funext p
    change χ p.2 * (ν * vecDot (V (ShellField.translateSequence p.2 p.1)).toVec
      (W (ShellField.translateSequence p.2 p.1)).toVec) =
        χ p.2 * (ν * ⟪V (ShellField.translateSequence p.2 p.1),
          W (ShellField.translateSequence p.2 p.1)⟫_ℝ)
    rw [HilbertVec.inner_def]
  have hi : Integrable (Function.uncurry f) (μ.prod η) := by
    rw [hf]
    exact hB.bdd_mul (hχ.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => hb p.2)
  refine ⟨hi, ?_⟩
  have hfa (x : Vec d) : (∫ ω, f ω x ∂μ) = χ x * ∫ ω, Ξ ω ∂μ := by
    have hmp := Shell.measurePreserving_translate hP x
    have he (ω : ShellSequence d) : f ω x = χ x * (Ξ ∘ ShellField.translateSequence x) ω :=
      congrFun hf (ω, x)
    simp_rw [he, integral_const_mul]
    have hm : AEStronglyMeasurable Ξ (Measure.map (ShellField.translateSequence x) μ) :=
      hmp.map_eq.symm ▸ hΞ.aestronglyMeasurable
    have hh := integral_map hmp.measurable.aemeasurable hm
    rw [hmp.map_eq] at hh
    exact congrArg (fun z : ℝ => χ x * z) hh.symm
  have h :=
    calc
      (∫ ω, ∫ x, f ω x ∂η ∂μ) = ∫ p, Function.uncurry f p ∂(μ.prod η) :=
        (integral_prod _ hi).symm
      _ = ∫ x, ∫ ω, f ω x ∂μ ∂η := integral_prod_symm _ hi
      _ = (1 / 2) * ∫ ω, Ξ ω ∂μ := by simp_rw [hfa, integral_mul_const, hmean]
  change ν * ⟪V, W⟫_ℝ = 2 * (∫ ω, ∫ x, f ω x ∂η ∂μ)
  rw [h, L2.inner_def, show (∫ ω, Ξ ω ∂μ) = ν * ∫ ω, ⟪V ω, W ω⟫_ℝ ∂μ from integral_const_mul _ _]
  ring

end SpontaneousStochasticity.Omit
