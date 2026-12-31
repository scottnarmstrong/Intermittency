module

public import SpontaneousStochasticity.Fractional.FrozenCarrier

/-!
# The Gagliardo energy as an integral over translations

`sections/07-inviscid.tex:183`. For a measurable `f : ℝ^d → ℝ`, SS's `fractionalEnergy` is
`∫ ‖h‖^{-d-2s} ∫ |f(x+h) - f(x)|² dx dh`.
-/

public section

namespace IntermittentField

open MeasureTheory SpontaneousStochasticity SpontaneousStochasticity.Fractional
open scoped ENNReal

variable {d : ℕ}

/-- The energy through translations (Tonelli and translation invariance). -/
theorem sgpair_energy_eq (s : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    fractionalEnergy s volume f = ∫⁻ h : EuclideanSpace ℝ (Fin d),
      (∫⁻ x, ‖f (x + h) - f x‖ₑ ^ 2) * ENNReal.ofReal ((‖h‖ ^ ((d : ℝ) + 2 * s))⁻¹) := by
  unfold fractionalEnergy
  simp only [finrank_euclideanSpace_fin]
  have e : ∀ x : EuclideanSpace ℝ (Fin d), ∫⁻ y, ‖f y - f x‖ₑ ^ 2 *
      ENNReal.ofReal ((‖y - x‖ ^ ((d : ℝ) + 2 * s))⁻¹) = ∫⁻ h, ‖f (x + h) - f x‖ₑ ^ 2 *
      ENNReal.ofReal ((‖h‖ ^ ((d : ℝ) + 2 * s))⁻¹) := fun x ↦ by
    rw [← lintegral_add_left_eq_self (fun y ↦ ‖f y - f x‖ₑ ^ 2 *
      ENNReal.ofReal ((‖y - x‖ ^ ((d : ℝ) + 2 * s))⁻¹)) x]
    simp only [add_sub_cancel_left]
  simp only [e]
  rw [lintegral_lintegral_swap]
  · exact lintegral_congr fun h ↦
      lintegral_mul_const _ (((hf.comp (measurable_add_const h)).sub hf).enorm.pow_const 2)
  · have : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ f (p.1 + p.2) :=
      hf.comp measurable_add
    refine Measurable.aemeasurable ?_
    unfold Function.uncurry
    fun_prop

end IntermittentField
