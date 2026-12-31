module

public import SpontaneousStochasticity.FractionalCaccioppoli.Base
public import SpontaneousStochasticity.Interfaces.Energy
import Algsuperdiff.Section4.Support.NormalizedL2
import Homogenization.Ambient.CoefficientFieldHilbert

/-! # Interior energy of the harmonic part of the expansion -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization Homogenization.Book Homogenization.Book.Ch03
open MeasureTheory Algsuperdiff.Section4.Support Interfaces.Energy
open scoped ENNReal

/-- The inner window at scale `j-1` is compared with the oscillation
on the entire harmonicity cube at scale `j`. The two sides use the
same cutoff diffusivity and the ellipticity factor is dimensionless. -/
theorem exists_omission_harmonic_interior_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℤ) (a : CoeffFamily d) (ν σ : ℝ), 0 < ν → 0 < σ →
      let Q := originCube d j
      let U := openCubeSet Q
      let V := openCube (0 : Vec d) ((3 : ℝ) ^ (j - 1))
      ∀ u : ForcedCubeSolution Q a 0,
        (∀ᵐ x ∂volume.restrict V, symmPart ((a.coeffOn Q).toCoeffField x) = ν • (1 : Mat d)) →
        let L := Ch02.LambdaS Q (1 / 4) a / σ + σ / Ch02.lambdaS Q (1 / 4) a
        blockNormalizedEnergy ν σ V u.toH1.grad ≤
          C * L ^ 2 * ((3 : ℝ) ^ (-j) *
            normalizedL2On U (fun x => u.toH1.toFun x - volumeAverage U u.toH1.toFun)) := by
  obtain ⟨C, hC, h⟩ := FractionalCaccioppoli.fractionalCaccioppoli_quarter_average (d := d)
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro j a ν σ hν hσ Q U V u hsym L
  have hzero : Legacy.ForceSobolevRegularity Q (1 / 2) (0 : Vec d → Vec d) := by
    intro i
    change Ch01.Legacy.MemFractionalSobolev Q (1 / 2) 2 (0 : Vec d → ℝ)
    refine ⟨MemLp.zero, ?_⟩
    unfold Gagliardo.MemWsp
    rw [Gagliardo.gagliardoKernel_zero]
    exact MemLp.zero
  have hs0 : Ch01.Legacy.fractionalSobolevSeminorm Q (1 / 2) 2 (0 : Vec d → ℝ) = 0 := by
    change (Gagliardo.cubeGagliardoESeminorm Q (1 / 2) 2 (0 : Vec d → ℝ)).toReal = 0
    unfold Gagliardo.cubeGagliardoESeminorm
    rw [Gagliardo.gagliardoKernel_zero, eLpNorm_zero, ENNReal.toReal_zero]
  have hsn : Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo Q (1 / 2) (0 : Vec d → Vec d) = 0 := by
    unfold Legacy.scaleNormalizedPositiveSobolevVectorSeminormTwo
    change _ * (∑ _i : Fin d, Ch01.Legacy.fractionalSobolevSeminorm Q (1 / 2) 2 (0 : Vec d → ℝ)) = 0
    simp only [hs0, Finset.sum_const_zero, mul_zero]
  have hCacc := h u hσ hzero
  dsimp only at hCacc
  rw [hsn, zero_div, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] at hCacc
  let D := blockNormalizedEnergy ν σ V u.toH1.grad
  let O := normalizedL2On U (fun x => u.toH1.toFun x - volumeAverage U u.toH1.toFun)
  have hD : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (normalizedL2On_nonneg _ _)
  have hO : 0 ≤ O := normalizedL2On_nonneg _ _
  have hsqD : D ^ 2 = localizedCoeffEnergyValue V (a.coeffOn Q) u.toH1 / σ := by
    have H : (∫ x in V, vecDot (u.toH1.grad x)
        (matVecMul (symmPart ((a.coeffOn Q).toCoeffField x)) (u.toH1.grad x))) =
        ∫ x in V, ν * ‖HilbertVec.ofVec (u.toH1.grad x)‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hsym] with x hx
      rw [hx, smul_matVecMul, matVecMul_one, vecDot_smul_right,
        HilbertVec.norm_sq_eq_vecDot, HilbertVec.toVec_ofVec]
    have hnon : 0 ≤ volumeAverage V (fun x => ‖HilbertVec.ofVec (u.toH1.grad x)‖ ^ 2) :=
      mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _ => sq_nonneg _)
    change (Real.sqrt (ν / σ) * normalizedL2On V (fun x => ‖HilbertVec.ofVec (u.toH1.grad x)‖)) ^ 2 = _
    rw [mul_pow, Real.sq_sqrt (div_nonneg hν.le hσ.le), normalizedL2On, Real.sq_sqrt hnon]
    unfold localizedCoeffEnergyValue normalizedSetAverage volumeAverage
    rw [H, integral_const_mul]
    ring
  have hsqO : O ^ 2 = normalizedL2SqOnSet U (fun x => u.toH1.toFun x - integralAverage U u.toH1.toFun) := by
    have hnon : 0 ≤ volumeAverage U (fun x => (u.toH1.toFun x - volumeAverage U u.toH1.toFun) ^ 2) :=
      mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _ => sq_nonneg _)
    change Real.sqrt _ ^ 2 = _
    rw [Real.sq_sqrt hnon]
    rfl
  have hZ : (3 : ℝ) ^ (-2 * (j : ℝ)) = ((3 : ℝ) ^ (-j)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    push_cast
    ring
  have hsq : D ^ 2 ≤ (Real.sqrt C * L ^ 2 * ((3 : ℝ) ^ (-j) * O)) ^ 2 := by
    rw [hsqD, mul_pow, mul_pow, Real.sq_sqrt hC.le, ← pow_mul, mul_pow, hsqO, ← hZ]
    exact hCacc
  have hnon : 0 ≤ Real.sqrt C * L ^ 2 * ((3 : ℝ) ^ (-j) * O) := by positivity
  exact (sq_le_sq₀ hD hnon).mp hsq

end SpontaneousStochasticity.Omit
