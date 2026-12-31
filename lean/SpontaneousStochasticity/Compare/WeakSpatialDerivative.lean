module

public import SpontaneousStochasticity.Compare.WeakRealization
public import SpontaneousStochasticity.Compare.DifferenceEquation
public import SpontaneousStochasticity.Compare.WeakTestFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Summation by parts for the realized difference quotients -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Homogenization Grad MeasureTheory Filter
open scoped ENNReal Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- A stationary difference quotient agrees with the spatial difference
quotient of the realization, in any finite spatial test window. -/
theorem ae_comparison_realization_difference (hP : ShellLaw d gamma cstar P)
    (η : Measure (Vec d)) [SFinite η] (F : Lp ℝ 2 P.toMeasure) (i : Fin d) (δ : ℝ) :
    Function.uncurry (shellRealization (⇑(comparisonDifferenceQuotient hP (δ • basisVec i) δ F)))
      =ᵐ[P.toMeasure.prod η] fun q =>
        euclideanForwardDifferenceQuotient δ i (shellRealization (⇑F) q.1) q.2 := by
  let y := δ • basisVec i
  let UF := comparisonPullback hP y F
  have he : (⇑(comparisonDifferenceQuotient hP y δ F) : ShellSequence d → ℝ)
      =ᵐ[P.toMeasure] fun j => δ⁻¹ * (F (ShellField.translateSequence y j) - F j) := by
    filter_upwards [Lp.coeFn_smul δ⁻¹ (UF - F), Lp.coeFn_sub UF F, ae_comparisonPullback hP y F]
      with j h₁ h₂ h₃
    change (δ⁻¹ • (UF - F) : Lp ℝ 2 P.toMeasure) j = _
    rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, Function.comp_apply, smul_eq_mul]
  refine (ae_shellRealization_congr hP η he).mono fun q hq => ?_
  rw [hq]
  change δ⁻¹ * (F (ShellField.translateSequence y (ShellField.translateSequence q.2 q.1)) -
    F (ShellField.translateSequence q.2 q.1)) =
      euclideanForwardDifferenceQuotient δ i (shellRealization (⇑F) q.1) q.2
  rw [comparison_translate_add, add_comm y, euclideanForwardDifferenceQuotient_apply, div_eq_inv_mul]
  rfl

/-- Summation by parts with a locally integrable field. The assumptions
give integrability exactly where the compact spatial test and its shift
meet the field. -/
theorem comparison_integral_difference_summation_by_parts (i : Fin d) (δ : ℝ)
    (f ψ : Vec d → ℝ) (h₁ : Integrable (fun x => f x * ψ x))
    (h₂ : Integrable (fun x => f x * ψ (euclideanCoordShift (-δ) i x))) :
    (∫ x, euclideanForwardDifferenceQuotient δ i f x * ψ x) =
      -(∫ x, f x * euclideanBackwardDifferenceQuotient δ i ψ x) := by
  have h₃ : Integrable (fun x => f (euclideanCoordShift δ i x) * ψ x) := by
    have hh := (measurePreserving_add_right volume (δ • basisVec i)).integrable_comp_of_integrable h₂
    have he (x : Vec d) : euclideanCoordShift (-δ) i (x + δ • basisVec i) = x :=
      by simp [euclideanCoordShift, neg_smul]
    exact hh.congr (ae_of_all _ fun x => by
      change f (x + δ • basisVec i) * ψ (euclideanCoordShift (-δ) i (x + δ • basisVec i)) = _
      rw [he]; rfl)
  have he₁ (x : Vec d) : euclideanForwardDifferenceQuotient δ i f x * ψ x =
      δ⁻¹ * (f (euclideanCoordShift δ i x) * ψ x - f x * ψ x) := by
    rw [euclideanForwardDifferenceQuotient_apply, div_eq_inv_mul]
    ring
  have he₂ (x : Vec d) : f x * euclideanBackwardDifferenceQuotient δ i ψ x =
      δ⁻¹ * (f x * ψ x - f x * ψ (euclideanCoordShift (-δ) i x)) := by
    rw [euclideanBackwardDifferenceQuotient_apply, div_eq_inv_mul]
    ring
  simp_rw [he₁, he₂]
  rw [integral_const_mul, integral_const_mul, integral_sub h₃ h₁, integral_sub h₁ h₂,
    integral_comp_euclideanCoordShift_mul_eq_integral_mul_comp_euclideanCoordShift_neg]
  ring

end SpontaneousStochasticity.Compare
