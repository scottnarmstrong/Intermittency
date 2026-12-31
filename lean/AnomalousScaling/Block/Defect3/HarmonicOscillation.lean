module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.cube
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Field

/-!
# Oscillation of the full harmonic solution

The coarse Poincaré and negative Besov bounds convert the gradient energy
into the oscillation used for the fractional partition forcing.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.Block

/-- The full harmonic solution's oscillation on an interior cube, in the
diffusivity normalization of the gradient energy. -/
theorem blk_exists_harmonic_oscillation_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (ν : ℝ), 0 < ν → ∀ (m l : ℤ)
      (ω : ℤ → Algsuperdiff.Frozen.Assumptions.ShellField d) (y : Vec d) (σ : ℝ), 0 < σ →
      ∀ u : H1Function (cube y l), IsDivFormWeakSolutionOn (coeffField ν m ω) (cube y l) u 0 →
        cubeOscillation (cube y l) l u.toFun ≤ C *
          Real.sqrt (σ * (lowerEllipticity (1 / 4) (.finite 2) 1 y l (coeffField ν m ω))⁻¹) *
          foEnergy σ ν (cube y l) u.grad := by
  obtain ⟨Co, hCo, ho⟩ := exists_cubeOscillation_le_besovNegSeminorm d
  obtain ⟨Cp, hCp, hp⟩ := exists_coarsePoincare_forced_rotCube d
  let C := (2 * Co) * (Cp * (1 / 2 : ℝ) ^ (-(3 / 2) : ℝ))
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro ν hν m l ω y σ hσ u hu
  let Q := cube y l
  let a := (coeffField ν m ω : CoeffField d)
  let R : Mat d := 1
  have hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hQ : rotCube R y l = Q := compare_rotCube_one y l
  have ha : IsUniformlyElliptic (rotCube R y l) a := by
    rw [hQ]
    exact coeffField_isUniformlyElliptic hν m ω (cube_isDomain y l).2.1
  let lam := lowerEllipticity (1 / 4) (.finite 2) R y l a
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  have hlam : 0 ≤ lam := by
    dsimp only [lam]
    rw [lowerEllipticity_eq hF]
    exact (lambdaSq_pos _ _ (by norm_num) (by norm_num [MultiscaleExponent.IsAdmissible])).le
  have hrot : ∀ v : H1Function (rotCube R y l),
      IsDivFormWeakSolutionOn a (rotCube R y l) v 0 →
      cubeOscillation (rotCube R y l) l v.toFun ≤ C * Real.sqrt (σ * lam⁻¹) *
        foEnergy σ ν (rotCube R y l) v.grad := by
    intro v hv
    have hosc := ho R hR y l (1 / 2) (by norm_num) (by norm_num) v
    have hb := (hp R hR y l a ha (1 / 2) (by norm_num) (by norm_num) 0 MemLp.zero
      (by simp [fracSeminorm, vecNormSq, vecDot]) v hv).1
    let E := Real.sqrt (volumeAverage (rotCube R y l) fun z ↦ vecDot (v.grad z) (matVecMul (a z) (v.grad z)))
    have hb' : besovNegSeminorm (1 / 2) R y l v.grad ≤
        ENNReal.ofReal ((3 : ℝ) ^ ((1 / 2 : ℝ) * l) *
          (Cp * (1 / 2 : ℝ) ^ (-(3 / 2) : ℝ) * lam ^ (-(1 / 2) : ℝ) * E)) := by
      (convert hb using 3; norm_num [fracSeminorm, vecNormSq, vecDot, lam, E])
    have ho' : ENNReal.ofReal (cubeOscillation (rotCube R y l) l v.toFun) ≤
        ENNReal.ofReal (2 * Co * (3 : ℝ) ^ (-(1 / 2 : ℝ) * l)) *
          besovNegSeminorm (1 / 2) R y l v.grad := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
        show (1 / 2 : ℝ)⁻¹ = 2 by norm_num, mul_comm Co 2] at hosc
      exact hosc
    have hbound := ho'.trans (mul_le_mul' le_rfl hb')
    rw [← ENNReal.ofReal_mul (by positivity)] at hbound
    have hexp : (3 : ℝ) ^ (-(1 / 2 : ℝ) * l) * (3 : ℝ) ^ ((1 / 2 : ℝ) * l) = 1 := by
      rw [← Real.rpow_add three_pos]
      ring_nf
      exact Real.rpow_zero _
    have hrew : 2 * Co * (3 : ℝ) ^ (-(1 / 2 : ℝ) * l) *
        ((3 : ℝ) ^ ((1 / 2 : ℝ) * l) * (Cp * (1 / 2 : ℝ) ^ (-(3 / 2) : ℝ) *
          lam ^ (-(1 / 2) : ℝ) * E)) = C * lam ^ (-(1 / 2) : ℝ) * E := by
      calc
        _ = ((3 : ℝ) ^ (-(1 / 2 : ℝ) * l) * (3 : ℝ) ^ ((1 / 2 : ℝ) * l)) *
            (C * lam ^ (-(1 / 2) : ℝ) * E) := by dsimp only [C]; ring
        _ = _ := by rw [hexp, one_mul]
    rw [hrew] at hbound
    have hsqrt : (Real.sqrt σ)⁻¹ * Real.sqrt (σ * lam⁻¹) = lam ^ (-(1 / 2) : ℝ) := by
      rw [Real.sqrt_mul hσ.le, ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hσ).ne', one_mul,
        Real.sqrt_inv, Real.sqrt_eq_rpow, Real.rpow_neg hlam]
    have henergy : E = Real.sqrt ν * normalizedL2On (rotCube R y l) (fun z ↦ vecNorm (v.grad z)) := by
      unfold E normalizedL2On
      rw [← Real.sqrt_mul hν.le]
      congr 1
      have hquad (z) : vecDot (v.grad z) (matVecMul (a z) (v.grad z)) = ν * vecNormSq (v.grad z) :=
        vecDot_matVecMul_of_add_swap (coeffField_add_swap ν m ω z) _
      simp_rw [hquad, vecNorm_sq_eq_vecNormSq]
      unfold volumeAverage
      rw [integral_const_mul, mul_left_comm ν]
    show cubeOscillation (rotCube R y l) l v.toFun ≤ C * Real.sqrt (σ * lam⁻¹) *
        foEnergy σ ν (rotCube R y l) v.grad
    ·
      refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
        (mul_nonneg hC.le (Real.sqrt_nonneg _)) (foEnergy_nonneg _ _ _ _))).1 (hbound.trans_eq ?_)
      congr 1
      rw [henergy, foEnergy]
      calc
        _ = C * ((Real.sqrt σ)⁻¹ * Real.sqrt (σ * lam⁻¹)) *
            (Real.sqrt ν * normalizedL2On (rotCube R y l) (fun z ↦ vecNorm (v.grad z))) := by
          rw [hsqrt]
        _ = _ := by ring
  rw [hQ] at hrot
  exact hrot u hu

end AnomalousScaling.Block
