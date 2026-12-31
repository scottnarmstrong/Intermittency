module

public import QuenchedIntermittency.Flat.Analytic.Step1.Bridge
public import AnomalousScaling.Prelim.HomogDet.Energy
public import AnomalousScaling.Prelim.HomogDet2.ZeroTrace
import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import AnomalousScaling.Prelim.Compare.OffGrid
import IntermittentField.Exponents.Dimension.Kernel

/-! # The uniform Dirichlet estimate used in Proposition 9.2, Step 3

Combine ABK26 (2.82), (2.79), (C.8) and AZ (5.1) at exponent `1/4`, with coarse
lower ellipticity at `(1/8, 2)`. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On)
open scoped ENNReal

namespace QuenchedIntermittency.Flat

private theorem qiflatS3_frac_bound (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ g : Fin d → qiLittleHolder d,
      fracSeminorm (1 / 4) (rotCube (1 : Mat d) 0 0) (qiflatS1_field g) ≤
        ENNReal.ofReal (C * ‖g‖) := by
  obtain ⟨C, hC, HC⟩ := fracSeminorm_le_holderHalfSeminorm d
  refine ⟨C * Real.sqrt d, mul_pos hC (Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))), fun g ↦ ?_⟩
  have H := HC (1 / 4) ⟨by norm_num, le_rfl⟩ 1 (one_mem _) 0 0 (qiflatS1_field g)
  simp only [Int.cast_zero, mul_zero, Real.rpow_zero, mul_one] at H
  refine H.trans ?_
  rw [mul_assoc, ENNReal.ofReal_mul hC.le]
  refine mul_le_mul_right ?_ _
  refine iInf₂_le_of_le _ Filter.EventuallyEq.rfl (iSup₂_le fun x _ ↦ iSup₂_le fun y _ ↦ ?_)
  apply ENNReal.ofReal_le_ofReal
  apply div_le_of_le_mul₀ (Real.rpow_nonneg (vecNorm_nonneg _) _) (by positivity)
  have hd : dist x y ≤ vecNorm (x - y) := by
    rw [dist_eq_norm]
    exact AnomalousScaling.norm_le_vecNorm _
  rw [mul_assoc]
  refine (IntermittentField.Dimension.vecNorm_le_sqrt_mul_norm _).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg
      (vecNorm_nonneg _) _))).2 fun i ↦ ?_) (Real.sqrt_nonneg _))
  rw [Real.norm_eq_abs, Pi.sub_apply]
  exact (qiflatS1_abs_field_sub_le g x y i).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd (by norm_num)) (norm_nonneg _))

/-- The unit-cube zero-trace estimate of Step 3, with the `X^d` norm controlling the forcing. -/
theorem qiflatS3_exists_l2_le (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : CoeffField d), IsUniformlyElliptic (cube (0 : Vec d) 0) a →
      ∀ (g : Fin d → qiLittleHolder d) (w : H10Function (cube (0 : Vec d) 0)),
        IsDivFormWeakSolutionOn a (cube (0 : Vec d) 0) w.toH1Function (qiflatS1_field g) →
        normalizedL2On (cube (0 : Vec d) 0) w.toH1Function.toFun ≤
          C * (lowerEllipticity (1 / 8) (.finite 2) 1 0 0 a)⁻¹ * ‖g‖ := by
  obtain ⟨CF, hCF, HF⟩ := qiflatS3_frac_bound d
  obtain ⟨CE, hCE, HE⟩ := exists_energy_forced_rotCube d
  obtain ⟨CP, hCP, HP⟩ := exists_coarsePoincare_forced_rotCube d
  obtain ⟨CZ, hCZ, HZ⟩ := exists_l2_le_besovNegSeminorm_rotCube d
  let A := (1 / 4 : ℝ) ^ (-(3 / 2) : ℝ)
  let B := (1 / 4 : ℝ) ^ (-3 : ℝ)
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨CZ * (CP * A * (CE * B) + CP * B) * CF, by positivity, ?_⟩
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hD := compare_rotCube_one (0 : Vec d) 0
  rw [← hD]
  intro a ha g w hw
  have hg : MemVectorL2 (rotCube (1 : Mat d) 0 0) (qiflatS1_field g) :=
    hD.symm ▸ qiflatS1_memLp g
  let D := rotCube (1 : Mat d) 0 0
  let L := lowerEllipticity (1 / 8) (.finite 2) 1 0 0 a
  let G := (fracSeminorm (1 / 4) D (qiflatS1_field g)).toReal
  let E := Real.sqrt (volumeAverage D fun x ↦
    vecDot (w.toH1Function.grad x) (matVecMul (a x) (w.toH1Function.grad x)))
  have hG : G ≤ CF * ‖g‖ := ENNReal.toReal_le_of_le_ofReal (by positivity) (HF g)
  have hG0 : 0 ≤ G := ENNReal.toReal_nonneg
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (HF g)
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  have hL : 0 < L := by
    change 0 < lowerEllipticity (1 / 8) (.finite 2) 1 0 0 a
    rw [lowerEllipticity_eq hF]
    exact lambdaSq_pos _ _ (by norm_num) (by norm_num [MultiscaleExponent.IsAdmissible])
  have hs : (1 / 4 : ℝ) / 2 = 1 / 8 := by norm_num
  have hzero : fracSeminorm (1 / 4) D (0 : H1Function D).grad = 0 := by
    simp [fracSeminorm, vecNormSq, vecDot]
  have havg : vecNorm (volumeAverageVec D (0 : H1Function D).grad) = 0 := by
    have hz : volumeAverageVec D (0 : H1Function D).grad = 0 := by
      funext i
      simp [volumeAverageVec, volumeAverage]
    rw [hz]
    simp [vecNorm]
  have e := (HE 1 hR 0 0 a ha (1 / 4) (by norm_num) (by norm_num) _ hg hfin).1
    w.toH1Function 0 hw (hzero ▸ ENNReal.zero_ne_top) ⟨w, .of_forall fun x ↦ by simp⟩
  dsimp only [D] at hzero havg
  have hE : E ≤ CE * B * L ^ (-(1 / 2) : ℝ) * G := by
    simpa only [hs, hzero, havg, ENNReal.toReal_zero, mul_zero, add_zero, Int.cast_zero,
      Real.rpow_zero, one_mul] using e
  have p := (HP 1 hR 0 0 a ha (1 / 4) (by norm_num) (by norm_num) _ hg hfin _ hw).1
  simp only [hs, Int.cast_zero, mul_zero, Real.rpow_zero, one_mul] at p
  have hP : besovNegSeminorm (1 / 4) 1 0 0 w.toH1Function.grad ≤
      ENNReal.ofReal (CP * A * L ^ (-(1 / 2) : ℝ) * E + CP * B * L⁻¹ * G) := p
  have hpow : L ^ (-(1 / 2) : ℝ) * L ^ (-(1 / 2) : ℝ) = L⁻¹ := by
    rw [← Real.rpow_add hL, show (-(1 / 2) : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one]
  have htop : CP * A * L ^ (-(1 / 2) : ℝ) * E + CP * B * L⁻¹ * G ≤
      (CP * A * (CE * B) + CP * B) * L⁻¹ * G := by
    calc
      _ ≤ CP * A * L ^ (-(1 / 2) : ℝ) * (CE * B * L ^ (-(1 / 2) : ℝ) * G) +
          CP * B * L⁻¹ * G := by gcongr
      _ = _ := by
        linear_combination (CP * A * (CE * B) * G) * hpow
  have z := HZ 1 hR 0 0 (1 / 4) (by norm_num) (by norm_num) w
  simp only [Int.cast_zero, neg_zero, zpow_zero, one_mul, mul_zero, Real.rpow_zero, mul_one] at z
  have hz := z.trans (mul_le_mul_right (hP.trans (ENNReal.ofReal_le_ofReal htop)) _)
  rw [← ENNReal.ofReal_mul hCZ.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hz
  calc
    _ ≤ CZ * ((CP * A * (CE * B) + CP * B) * L⁻¹ * (CF * ‖g‖)) :=
      hz.trans (by gcongr)
    _ = _ := by ring

end QuenchedIntermittency.Flat
