module

public import SpontaneousStochasticity.Reinsert.MollifiedFlux
import SpontaneousStochasticity.Reinsert.Close.KernelAverage
public import Homogenization.Ambient.ScalarMatrix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The five normalized terms of the mollified forcing -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

private theorem reinsertion_kernel_difference_integrable {d : ℕ} {η : Measure (Vec d)}
    {S : Set (Vec d)} (hS : IsCompact S) (hη : ∀ᵐ x ∂η, x ∈ S)
    (A : CoeffField d) (A₀ : Mat d) (hA : Continuous A) (v : Vec d → HilbertVec d)
    (hv : Integrable v η) :
    Integrable (fun x => (matToHilbertOperator d (A x) - matToHilbertOperator d A₀) (v x)) η := by
  have H := reinsertion_kernel_flux_integrable hS hη (hA.sub (continuous_const (y := A₀))) hv
  simpa only [Pi.sub_apply, map_sub] using H

/-- Apply the five-term flux identity on the kernel of the physical
mollifier. The upper commutator is written as the difference of the
commutators of the two harmonic potentials. -/
theorem reinsertion_kernel_forcing {d : ℕ} (η : Measure (Vec d))
    {S : Set (Vec d)} (hS : IsCompact S) (hη : ∀ᵐ x ∂η, x ∈ S)
    (σ : ℝ) (hσ : 0 < σ) (t : ℝ)
    (a b k : CoeffField d) (ha : Continuous a) (hb : Continuous b) (hk : Continuous k)
    (Btr : Mat d) (u u₀ : Vec d → HilbertVec d) (hu : Integrable u η) (hu₀ : Integrable u₀ η) :
    let L := matToHilbertOperator d
    let w := u - u₀
    let U := ∫ x, u x ∂η
    let U₀ := ∫ x, u₀ x ∂η
    let W := ∫ x, w x ∂η
    let A x := σ⁻¹ • a x
    let B x := σ⁻¹ • b x
    let K x := t • (σ⁻¹ • k x)
    let J := ∫ x, L (A x + B x) (w x) + L (K x) (u x) ∂η
    let R (H : CoeffField d) (v : Vec d → HilbertVec d) :=
      σ⁻¹ • ∫ x, L (H x - H 0) (v x) ∂η
    J - L (1 + Btr) W =
      t • L (σ⁻¹ • k 0) U +
      t • R k u +
      (σ⁻¹ • ∫ x, L (a x - scalarMatrix σ) (w x) ∂η) +
      (R b u - R b u₀) +
      L (B 0 - Btr) (U - U₀) := by
  intro L w U U₀ W A B K J R
  have hw : Integrable w η := hu.sub hu₀
  have hA (x : Vec d) : A x - 1 = σ⁻¹ • (a x - scalarMatrix σ) := by
    have hId : σ⁻¹ • scalarMatrix (d := d) σ = (1 : Mat d) := by
      change σ⁻¹ • (σ • (1 : Mat d)) = 1
      rw [smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
    rw [smul_sub, hId]
  have hB (x : Vec d) : B x - B 0 = σ⁻¹ • (b x - b 0) := (smul_sub ..).symm
  have hK (x : Vec d) : K x - K 0 = t • (σ⁻¹ • (k x - k 0)) := by
    rw [smul_sub, smul_sub]
  have hca : Continuous A := ha.const_smul σ⁻¹
  have hcb : Continuous B := hb.const_smul σ⁻¹
  have hck : Continuous K := (hk.const_smul σ⁻¹).const_smul t
  have hAi := reinsertion_kernel_difference_integrable hS hη A 1 hca w hw
  have hBi := reinsertion_kernel_difference_integrable hS hη B (B 0) hcb w hw
  have hKi := reinsertion_kernel_difference_integrable hS hη K (K 0) hck u hu
  have H := reinsertion_mollified_flux_decomposition η
    (fun x => L (A x)) (fun x => L (B x)) (fun x => L (K x))
    (L 1) (L (B 0)) (L Btr) (L (K 0)) u w hu hw hAi hBi hKi
  have hdiff : W = U - U₀ := integral_sub hu hu₀
  have huB := reinsertion_kernel_flux_integrable hS hη (hb.sub (continuous_const (y := b 0))) hu
  have hu₀B := reinsertion_kernel_flux_integrable hS hη (hb.sub (continuous_const (y := b 0))) hu₀
  have hBw : (∫ x, L (b x - b 0) (w x) ∂η) =
      (∫ x, L (b x - b 0) (u x) ∂η) - ∫ x, L (b x - b 0) (u₀ x) ∂η := by
    calc
      _ = ∫ x, L (b x - b 0) (u x) - L (b x - b 0) (u₀ x) ∂η :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => map_sub (L (b x - b 0)) (u x) (u₀ x))
      _ = _ := integral_sub huB hu₀B
  have hJ : J = L (1 + Btr) W + (L (K 0) U +
      (∫ x, L (K x - K 0) (u x) ∂η) +
      (∫ x, L (A x - 1) (w x) ∂η) +
      (∫ x, L (B x - B 0) (w x) ∂η) +
      L (B 0 - Btr) W) := by
    simpa only [J, map_add, map_sub] using H
  rw [hJ, add_sub_cancel_left, hdiff]
  have h₁ : L (K 0) U = t • L (σ⁻¹ • k 0) U := by
    change L (t • (σ⁻¹ • k 0)) U = _
    rw [map_smul, smul_apply]
  have h₂ : (∫ x, L (K x - K 0) (u x) ∂η) = t • R k u := by
    simp_rw [hK, map_smul, smul_apply]
    rw [integral_smul, integral_smul]
  have h₃ : (∫ x, L (A x - 1) (w x) ∂η) =
      σ⁻¹ • (∫ x, L (a x - scalarMatrix σ) (w x) ∂η) := by
    simp_rw [hA, map_smul, smul_apply]
    exact integral_smul ..
  have h₄ : (∫ x, L (B x - B 0) (w x) ∂η) = R b u - R b u₀ := by
    simp_rw [hB, map_smul, smul_apply]
    rw [integral_smul, hBw, smul_sub]
  rw [h₁, h₂, h₃, h₄]

end SpontaneousStochasticity.Reinsert
