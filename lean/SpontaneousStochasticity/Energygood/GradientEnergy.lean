module

public import SpontaneousStochasticity.Interfaces.Energygood
public import Homogenization.Book.Ch03.Theorems.CoarsePoincare
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.EndPoints

/-! # The negative gradient norm at the omitted-block energy normalization -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization Homogenization.Book Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Section4.Support

private theorem energygood_poincare_normalize {ν σ Λ E : ℝ} (hν : 0 < ν)
    (hσ : 0 < σ) (hΛ : 0 < Λ) :
    Real.rpow Λ (-(1 / 2 : ℝ)) * Real.sqrt (ν * E) =
      Real.sqrt (σ * Λ⁻¹) * (Real.sqrt (ν / σ) * Real.sqrt E) := by
  change Λ ^ (-(1 / 2 : ℝ)) * Real.sqrt (ν * E) = _
  rw [Real.rpow_neg hΛ.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv,
    ← Real.sqrt_mul (inv_nonneg.mpr hΛ.le),
    ← Real.sqrt_mul (div_nonneg hν.le hσ.le),
    ← Real.sqrt_mul (mul_nonneg hσ.le (inv_nonneg.mpr hΛ.le))]
  congr 1
  field_simp

/-- Coarse Poincaré at order 1/4 for a harmonic potential whose coefficient
has symmetric part equal to the viscosity. -/
theorem block_gradient_negative_norm {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (a : TriadicCoeffFamily d) {ν σ : ℝ} (hν : 0 < ν) (hσ : 0 < σ)
    (hs : ∀ᵐ x ∂volumeMeasureOn (openCubeSet Q),
      symmPart ((a.coeffOn Q).toCoeffField x) = ν • (1 : Mat d))
    (u : H1Function (openCubeSet Q))
    (hu : IsDivFormWeakSolutionOn (a.coeffOn Q).toCoeffField (openCubeSet Q) u 0) :
    cubeBesovNegativeVectorSeminormTwo Q (1 / 4) u.grad ≤
      Ch03.poincareDiscountFactor (1 / 4) (.finite 2) *
        (Real.sqrt (σ * (lambdaSq Q (1 / 4) (.finite 2) a)⁻¹) *
          Interfaces.Energy.blockNormalizedEnergy ν σ (openCubeSet Q) u.grad) := by
  let v : Ch03.CubeSolution Q a := ⟨u, by
    refine ⟨⟨u, rfl⟩, ?_⟩
    intro φ
    change (∫ x in openCubeSet Q, vecDot (matVecMul ((a.coeffOn Q).toCoeffField x) (u.grad x))
      (φ.toH1Function.grad x)) = 0
    simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hu φ⟩
  have he : Ch03.solutionEnergyNorm Q a v =
      Real.sqrt (ν * volumeAverage (openCubeSet Q) (fun x => ‖HilbertVec.ofVec (u.grad x)‖ ^ 2)) := by
    have hg : variationEnergyIntegrand (cubeDomain Q) (a.coeffOn Q) v
        =ᵐ[volumeMeasureOn (openCubeSet Q)] (ν • (fun x => ‖HilbertVec.ofVec (u.grad x)‖ ^ 2)) := by
      filter_upwards [hs] with x hx
      change vecDot (u.grad x) (matVecMul (symmPart ((a.coeffOn Q).toCoeffField x)) (u.grad x))
        = ν * ‖HilbertVec.ofVec (u.grad x)‖ ^ 2
      rw [hx, matVecMul_smul_one, vecDot_smul_right, HilbertVec.norm_sq_eq_vecDot]
    change Real.sqrt (volumeAverage (openCubeSet Q)
      (variationEnergyIntegrand (cubeDomain Q) (a.coeffOn Q) v)) = _
    rw [Ch03.volumeAverage_eq_of_ae_eq hg, volumeAverage_smul]
  have hq : (Ch02.MultiscaleExponent.finite 2).IsAdmissible := by norm_num
  have H := Ch03.coarsePoincareGradient_negativeBesov_le Q a (s := 1 / 4) v (by norm_num) hq
  rw [Ch03.scaleNormalizedNegativeBesovVectorNorm_finite_two_eq_cubeBesovNegativeVectorSeminormTwo,
    Ch03.coarsePoincareGradientRHS, he, Ch03.poincareLowerEllipticityFactor,
    mul_assoc, energygood_poincare_normalize hν hσ (lambdaSq_pos Q a (by norm_num) hq)] at H
  exact H

end SpontaneousStochasticity.Energygood
