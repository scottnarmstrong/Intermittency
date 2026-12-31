module

public import AZCondensed.Frozen.Defs.solutionGrad
public import Homogenization.Geometry.Translation
import AZCondensed.Frozen.eq_solution_iff
import AZCondensed.Model.Series.Realization
import Homogenization.Sobolev.H1.Translation

/-! # Translation of forced Dirichlet gradients

The H¹₀ function and each test function are translated in opposite directions.
The weak equation then determines the translated gradient.
-/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open scoped ENNReal

namespace AZCondensed.Fresh.Covariance

variable {d : ℕ} {U : Set (Vec d)}

private theorem gradient_of_h10_ae (u : H10Function U) :
    hilbertVectorL2ToVectorL2
        (ZeroTraceSobolev.gradient (ZeroTraceSobolev.ofH10Function u)) =ᵐ[volume.restrict U]
      u.toH1Function.grad := by
  rw [ZeroTraceSobolev.gradient_ofH10Function]
  filter_upwards [coeFn_hilbertVectorL2ToVectorL2 u.toH1Function.gradToHilbertVectorL2,
    u.toH1Function.coeFn_gradToHilbertVectorL2] with x h₁ h₂
  rw [h₁, h₂]
  rfl

private theorem gradient_h10_representative (hU : IsOpen U) (w : ZeroTraceSobolev U) :
    ∃ u : H10Function U, u.toH1Function.grad =ᵐ[volume.restrict U]
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) := by
  obtain ⟨u, -, hu⟩ := Model.exists_h10Function_of_isOpen hU w
  exact ⟨u, by simpa only [ZeroTraceSobolev.gradient_ofH10Function, hu] using (gradient_of_h10_ae u).symm⟩

/-- Translating the coefficient and forcing of the Dirichlet problem translates
its weak gradient, including for nonzero forcing. -/
theorem solutionGrad_translate [NeZero d] (z : Vec d)
    (hU : IsOpen U ∧ Bornology.IsBounded U)
    (hV : IsOpen (translateSet z U) ∧ Bornology.IsBounded (translateSet z U))
    (a : CoeffField d) (ha : IsUniformlyElliptic U a)
    (ha' : IsUniformlyElliptic (translateSet z U) (fun x ↦ a (x - z)))
    (ξ : Vec d) (g : VectorL2 U) (g' : VectorL2 (translateSet z U))
    (hg : ∀ᵐ x ∂volume.restrict (translateSet z U), g' x = g (x - z)) :
    ∀ᵐ x ∂volume.restrict (translateSet z U),
      solutionGrad (translateSet z U) hV (fun x ↦ a (x - z)) ha' ξ g' x =
        solutionGrad U hU a ha ξ g (x - z) := by
  let V := translateSet z U
  let a' : CoeffField d := fun x ↦ a (x - z)
  let w := solutionZeroTrace U hU a ha ξ g
  have hw := (eq_solution_iff U hU a ha ξ g w).1 rfl
  have hs := measurePreserving_subRight_restrict_translateSet z U
  obtain ⟨u, hu⟩ := gradient_h10_representative hU.1 w
  let w' := ZeroTraceSobolev.ofH10Function (u.translate z)
  have hw' : ∀ᵐ x ∂volume.restrict V,
      hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w') x =
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) (x - z) := by
    filter_upwards [gradient_of_h10_ae (u.translate z), hs.quasiMeasurePreserving.ae hu]
      with x h₁ h₂
    exact h₁.trans h₂
  have hsol : IsWeakSolution V a' ξ g' w' := by
    intro v'
    obtain ⟨v, hv⟩ := gradient_h10_representative hV.1 v'
    let v₀ := ZeroTraceSobolev.ofH10Function (v.untranslate z)
    have hv₀ : ∀ᵐ x ∂volume.restrict V,
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v₀) (x - z) =
          hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v') x := by
      filter_upwards [hs.quasiMeasurePreserving.ae (gradient_of_h10_ae (v.untranslate z)), hv]
        with x h₁ h₂
      change hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v₀) (x - z) =
        (v.untranslate z).toH1Function.grad (x - z) at h₁
      rw [H10Function.untranslate_toH1Function, H1Function.untranslate_grad, sub_add_cancel] at h₁
      exact h₁.trans h₂
    have hl : (∫ x in V, vecDot
        (matVecMul (a' x) (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w') x))
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v') x)) =
        ∫ x in U, vecDot
          (matVecMul (a x) (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w) x))
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v₀) x) := by
      rw [← hs.integral_comp (MeasurableEquiv.subRight z).measurableEmbedding]
      apply integral_congr_ae
      filter_upwards [hw', hv₀] with x h₁ h₂
      rw [show a' x = a (x - z) from rfl, h₁, h₂]
    have hr : (∫ x in V, vecDot (g' x)
        (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v') x)) =
        ∫ x in U, vecDot (g x)
          (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient v₀) x) := by
      rw [← hs.integral_comp (MeasurableEquiv.subRight z).measurableEmbedding]
      apply integral_congr_ae
      filter_upwards [hg, hv₀] with x h₁ h₂
      rw [h₁, h₂]
    rw [hl, hr]
    exact hw v₀
  have hEq := (eq_solution_iff V hV a' ha' ξ g' w').2 hsol
  change ∀ᵐ x ∂volume.restrict V, solutionGrad V hV a' ha' ξ g' x =
    solutionGrad U hU a ha ξ g (x - z)
  filter_upwards [hw'] with x hx
  simp only [solutionGrad, ← hEq, hx]
  rfl

end AZCondensed.Fresh.Covariance
