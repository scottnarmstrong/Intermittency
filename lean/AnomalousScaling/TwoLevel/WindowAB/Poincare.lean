module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.OffGrid

/-!
# Coarse Poincaré on a cube

The deterministic estimate used in AZ (09:299–303). First pass from the value
oscillation to a negative gradient seminorm, then use the coarse Poincaré bound
at gradient order (1/4) and ellipticity order (1/8).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

/-- The squared oscillation of an unforced solution is controlled by its energy
and the inverse coarse lower ellipticity at order (1/8). -/
theorem exists_two_poincare (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (i : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube y i) a →
      ∀ ν : ℝ, 0 < ν →
      (∀ᵐ x ∂volume.restrict (cube y i), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ u : H1Function (cube y i), IsDivFormWeakSolutionOn a (cube y i) u 0 →
        cubeOscillation (cube y i) i u.toFun ^ 2 ≤
          C * (lowerEllipticity (1 / 8) (.finite 2) 1 y i a)⁻¹ *
            (ν * volumeAverage (cube y i) fun x ↦ vecNormSq (u.grad x)) := by
  obtain ⟨Co, hCo, ho⟩ := exists_cubeOscillation_le_besovNegSeminorm d
  obtain ⟨Cp, hCp, hp⟩ := exists_coarsePoincare_forced_rotCube d
  let K := Co * (3 / 4 : ℝ)⁻¹ * (Cp * (1 / 4 : ℝ) ^ (-(3 / 2) : ℝ))
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K ^ 2, by positivity, fun y i a ↦ ?_⟩
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  suffices h : IsUniformlyElliptic (rotCube 1 y i) a →
      ∀ ν : ℝ, 0 < ν →
      (∀ᵐ x ∂volume.restrict (rotCube 1 y i), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ u : H1Function (rotCube 1 y i), IsDivFormWeakSolutionOn a (rotCube 1 y i) u 0 →
        cubeOscillation (rotCube 1 y i) i u.toFun ^ 2 ≤
          K ^ 2 * (lowerEllipticity (1 / 8) (.finite 2) 1 y i a)⁻¹ *
            (ν * volumeAverage (rotCube 1 y i) fun x ↦ vecNormSq (u.grad x)) by
    rwa [compare_rotCube_one] at h
  intro ha ν hν hsym u hu
  let Q := rotCube (1 : Mat d) y i
  let lam := lowerEllipticity (1 / 8) (.finite 2) 1 y i a
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  have hlam : 0 ≤ lam := by
    dsimp only [lam]
    rw [lowerEllipticity_eq hF]
    exact (lambdaSq_pos _ _ (by norm_num) (by norm_num [MultiscaleExponent.IsAdmissible])).le
  have hzero : fracSeminorm (1 / 4) Q (0 : Vec d → Vec d) = 0 := by
    simp [fracSeminorm, vecNormSq, vecDot]
  have hb := (hp 1 hR y i a ha (1 / 4) (by norm_num) (by norm_num) 0 MemLp.zero
    (hzero ▸ ENNReal.zero_ne_top) u hu).1
  let A := volumeAverage Q fun x ↦ vecNormSq (u.grad x)
  have hA : 0 ≤ A := mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
    (integral_nonneg fun x ↦ vecNormSq_nonneg (u.grad x))
  rw [compare_sqrt_energy hν.le hsym, hzero] at hb
  simp only [ENNReal.toReal_zero, mul_zero, add_zero, show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] at hb
  have hosc := ho 1 hR y i (3 / 4) (by norm_num) (by norm_num) u
  rw [show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num,
    show (3 / 4 : ℝ) - 1 = -(1 / 4) by norm_num] at hosc
  have hbound := hosc.trans (mul_le_mul' le_rfl hb)
  rw [← ENNReal.ofReal_mul (by positivity)] at hbound
  have hpow : (3 : ℝ) ^ (-(1 / 4 : ℝ) * i) * (3 : ℝ) ^ ((1 / 4 : ℝ) * i) = 1 := by
    rw [← Real.rpow_add three_pos, neg_mul, neg_add_cancel, Real.rpow_zero]
  let T := Cp * (1 / 4 : ℝ) ^ (-(3 / 2) : ℝ)
  have hcancel : Co * (3 / 4 : ℝ)⁻¹ * (3 : ℝ) ^ (-(1 / 4 : ℝ) * i) *
      ((3 : ℝ) ^ ((1 / 4 : ℝ) * i) * (T * lam ^ (-(1 / 2) : ℝ) *
        (Real.sqrt ν * Real.sqrt A))) =
        K * Real.sqrt lam⁻¹ * (Real.sqrt ν * Real.sqrt A) := by
    rw [Real.sqrt_inv, Real.sqrt_eq_rpow lam, ← Real.rpow_neg hlam]
    calc
      _ = ((3 : ℝ) ^ (-(1 / 4 : ℝ) * i) * (3 : ℝ) ^ ((1 / 4 : ℝ) * i)) *
          (K * lam ^ (-(1 / 2) : ℝ) * (Real.sqrt ν * Real.sqrt A)) := by
        dsimp only [K, T]
        ring
      _ = _ := by rw [hpow, one_mul]
  change ENNReal.ofReal (cubeOscillation Q i u.toFun) ≤ ENNReal.ofReal _ at hbound
  rw [hcancel] at hbound
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hbound
  have hM : 0 ≤ cubeOscillation Q i u.toFun :=
    mul_nonneg (zpow_nonneg three_pos.le _) (normalizedL2On_nonneg _ _)
  calc
    _ ≤ (K * Real.sqrt lam⁻¹ * (Real.sqrt ν * Real.sqrt A)) ^ 2 := pow_le_pow_left₀ hM h 2
    _ = K ^ 2 * lam⁻¹ * (ν * A) := by
      rw [mul_pow (K * _), mul_pow K, mul_pow (Real.sqrt ν),
        Real.sq_sqrt (inv_nonneg.2 hlam), Real.sq_sqrt hν.le, Real.sq_sqrt hA]

end AnomalousScaling.TwoLevel
