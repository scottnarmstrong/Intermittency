module

public import Homogenization.Sobolev.WeakDerivatives
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Group.Bounded

/-! # The weak gradient of the spatial box average -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization MeasureTheory

private theorem omission_weighted_double_integral {d : ℕ} {Y : Type*} [MeasurableSpace Y]
    (μ : Measure (Vec d)) [SFinite μ] (η : Measure Y) [SFinite η]
    {f : Vec d → Y → ℝ} (hf : Integrable (Function.uncurry f) (μ.prod η))
    {φ : Vec d → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ x, ‖φ x‖ ≤ C) :
    (∫ x, (∫ y, f x y ∂η) * φ x ∂μ) = ∫ y, ∫ x, f x y * φ x ∂μ ∂η := by
  let G := fun z : Vec d × Y => f z.1 z.2 * φ z.1
  have hG : Integrable G (μ.prod η) := hf.mul_bdd
    (hφ.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun z => hC z.1)
  have he (x : Vec d) : (∫ y, f x y ∂η) * φ x = ∫ y, G (x, y) ∂η :=
    (integral_mul_const _ _).symm
  simp_rw [he]
  exact (integral_prod G hG).symm.trans (integral_prod_symm G hG)

/-- The weak gradient commutes with averaging translated potentials.
Product integrability gives Fubini against each compactly supported test,
including each partial derivative of that test. -/
theorem omission_weak_gradient_average {d : ℕ} {Y : Type*} [MeasurableSpace Y]
    (W : Set (Vec d)) (η : Measure Y) [SFinite η]
    (u : Vec d → Y → ℝ) (G : Vec d → Y → Vec d)
    (hu : Integrable (Function.uncurry u) ((volume.restrict W).prod η))
    (hG : ∀ i, Integrable (fun z : Vec d × Y => G z.1 z.2 i) ((volume.restrict W).prod η))
    (hweak : ∀ᵐ y ∂η, HasWeakGradientOn W (fun x => u x y) (fun x => G x y)) :
    HasWeakGradientOn W (fun x => ∫ y, u x y ∂η) (fun x i => ∫ y, G x y i ∂η) := by
  intro i φ hφ hc hS
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hder : Continuous (fun x => fderiv ℝ φ x (basisVec i)) :=
    (hφ₁.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨C, hC⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨A, hA⟩ := hder.bounded_above_of_compact_support (hc.fderiv_apply (𝕜 := ℝ) (basisVec i))
  rw [omission_weighted_double_integral (volume.restrict W) η hu hder.measurable hA,
    omission_weighted_double_integral (volume.restrict W) η (f := fun x y => G x y i)
      (hG i) hφ.continuous.measurable hC,
    ← integral_neg]
  exact integral_congr_ae (hweak.mono fun y hy => hy i φ hφ hc hS)

end SpontaneousStochasticity.Omit
