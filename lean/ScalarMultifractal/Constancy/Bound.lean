module

public import ScalarMultifractal.Constancy.Energy
import AnomalousScaling.FirstOrder.OneShellA.Solutions
import AnomalousScaling.Frozen.eq_solution_iff
import AnomalousScaling.LocalStability.Meas.Solution
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Weighted.Basic.Homogeneity
import IntermittentField.Inviscid.Cell.Div
import IntermittentField.Inviscid.PreA.Affine
import QuenchedIntermittency.Flat.Analytic.Step1.Bound
import QuenchedIntermittency.Flat.Analytic.Step1.Solution
import QuenchedIntermittency.Flat.Analytic.Step3.Gauge

/-! # The uniform bound of the energy form (Lemma 10.4)

Source: `sections/10-typical.tex:80-90`. The energy of the affine data is bounded by the coarse
ellipticity of the reference coefficient, and the energy of a Hölder load by the energy estimate for
the coarse-grained equation. Both bounds are uniform in the viscosity. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open QuenchedIntermittency QuenchedIntermittency.Flat
open DivergenceFormProcess.Form
open scoped ENNReal

namespace ScalarMultifractal.Constancy

/-- The fractional seminorm of a little-Hölder load is bounded by its norm. -/
private theorem exists_frac_le (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 < C ∧ ∀ g : Fin d → qiLittleHolder d,
    fracSeminorm (1 / 4) (cube (0 : Vec d) 0) (qiflatS1_field g) ≤ ENNReal.ofReal (C * ‖g‖) := by
  obtain ⟨C, hC, H⟩ := fracSeminorm_le_holderHalfSeminorm d
  have hd : (0 : ℝ) < d := Nat.cast_pos.2 (NeZero.pos d)
  refine ⟨C * d, mul_pos hC hd, fun g ↦ ?_⟩
  have h := H (1 / 4) ⟨by norm_num, le_rfl⟩ 1 (one_mem _) 0 0 (qiflatS1_field g)
  rw [compare_rotCube_one, Int.cast_zero, mul_zero, Real.rpow_zero, mul_one] at h
  rw [mul_assoc, ENNReal.ofReal_mul hC.le]
  refine h.trans (mul_le_mul_right (le_trans ?_ (qiflatS1_dataSeminorm_le g)) _)
  refine iInf₂_le_of_le _ Filter.EventuallyEq.rfl (iSup₂_mono fun x _ ↦ iSup₂_mono fun z _ ↦ ?_)
  by_cases hxz : x = z
  · simp [hxz, vecNorm]
  · refine le_iSup_of_le hxz (le_of_eq ?_)
    rw [IntermittentField.ivcell_euclideanDist_eq, IntermittentField.ivcell_euclideanDist_eq]

/-- The energy of the solution with zero boundary values and a Hölder load. -/
private theorem exists_load_energy (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 < C ∧ ∀ (a : CoeffField d),
    IsUniformlyElliptic (cube (0 : Vec d) 0) a → ∀ (g : Fin d → qiLittleHolder d)
      (w : H1Function (cube (0 : Vec d) 0)),
        IsDivFormWeakSolutionOn a (cube (0 : Vec d) 0) w (qiflatS1_field g) →
        (∃ z : H10Function (cube (0 : Vec d) 0), z.toH1Function.toFun = w.toFun) →
        ∫ x in cube (0 : Vec d) 0, vecDot (w.grad x) (matVecMul (a x) (w.grad x)) ≤
          C * (lowerEllipticity (1 / 8) (.finite 2) 1 0 0 a)⁻¹ * ‖g‖ ^ 2 := by
  obtain ⟨CF, hCF, HF⟩ := exists_frac_le d
  obtain ⟨CE, hCE, HE⟩ := exists_energy_forced_rotCube d
  have hD := compare_rotCube_one (0 : Vec d) 0
  let B := (1 / 4 : ℝ) ^ (-3 : ℝ)
  have hB : 0 < B := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨(CE * B * CF) ^ 2, by positivity, ?_⟩
  have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hvol : (volume (cube (0 : Vec d) 0)).toReal = 1 := by
    rw [(compare_cube_domain (0 : Vec d) 0).2.2.2]; simp
  rw [← hD] at HF hvol ⊢
  intro a ha g w hw ⟨z, hz⟩
  have hg : MemVectorL2 (rotCube (1 : Mat d) 0 0) (qiflatS1_field g) := hD.symm ▸ qiflatS1_memLp g
  set L := lowerEllipticity (1 / 8) (.finite 2) 1 0 0 a
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  have hL : 0 < L := (lambdaSq_pos _ F (by norm_num)
    (by norm_num [MultiscaleExponent.IsAdmissible])).trans_eq (lowerEllipticity_eq hF _ _).symm
  have h0 : fracSeminorm (1 / 4) (rotCube (1 : Mat d) 0 0) (0 : H1Function (rotCube (1 : Mat d) 0 0)).grad = 0 := by
    simp [fracSeminorm, vecNormSq, vecDot]
  have h0' : vecNorm (volumeAverageVec (rotCube (1 : Mat d) 0 0) (0 : H1Function (rotCube (1 : Mat d) 0 0)).grad) = 0 := by
    have h : volumeAverageVec (rotCube (1 : Mat d) 0 0) (0 : H1Function (rotCube (1 : Mat d) 0 0)).grad = 0 := by
      funext i
      simp [volumeAverageVec, volumeAverage]
    rw [h]
    simp [vecNorm]
  have e := (HE 1 hR 0 0 a ha (1 / 4) (by norm_num) (by norm_num) _ hg
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (HF g))).1
    w 0 hw (h0 ▸ ENNReal.zero_ne_top) ⟨z, .of_forall fun x ↦ by simp [hz]⟩
  rw [h0, h0', show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num, volumeAverage, hvol, inv_one, one_mul] at e
  simp only [Int.cast_zero, mul_zero, Real.rpow_zero, one_mul, ENNReal.toReal_zero, add_zero] at e
  have hG : (fracSeminorm (1 / 4) (rotCube (1 : Mat d) 0 0) (qiflatS1_field g)).toReal ≤ CF * ‖g‖ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (HF g)
  have hpow : (L ^ (-(1 / 2) : ℝ)) ^ 2 = L⁻¹ := by
    rw [← Real.rpow_mul_natCast hL.le, ← Real.rpow_neg_one]
    norm_num
  refine (Real.sqrt_le_left (by positivity)).1 (e.trans (mul_le_mul_of_nonneg_left hG (by positivity))) |>.trans
    (le_of_eq ?_)
  rw [← hpow]
  ring

private theorem abs_vecDot_le {d : ℕ} (u v : Vec d) : |vecDot u v| ≤ (vecNormSq u + vecNormSq v) / 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [vecNormSq, vecNormSq, vecDot, vecDot, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [abs_mul]
  nlinarith only [sq_nonneg (|u i| - |v i|), abs_mul_abs_self (u i), abs_mul_abs_self (v i)]

variable {d : ℕ} [NeZero d]

/-- The normalized energy of the solution with data `y`. -/
private noncomputable def quad (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (y : Data d) : ℝ :=
  ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * ∫ x in cube (0 : Vec d) 0, vecNormSq (dataGrad ν ω y x)

private theorem quad_slope (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) :
    quad M ν ω (ξ, 0) ≤ d * ivpre_R M ν ω ^ 2 * ‖ξ‖ ^ 2 := by
  have hσ : 0 < sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 := (Annealed.sigmaBar _ 0).2
  have h0 : l2OnUnitCube (qiflatS1_field (0 : Fin d → qiLittleHolder d)) = 0 := by
    simpa using qiflatS1_l2_add_smul (1 : ℝ) (0 : Fin d → qiLittleHolder d) 0
  have h := (ivpre_energy M ν ω ξ).2
  have hn := vecNormSq_le_card_mul_norm_sq ξ
  rw [Fintype.card_fin] at hn
  rw [quad, div_mul_eq_mul_div, div_le_iff₀ hσ]
  have he : ∫ x in cube (0 : Vec d) 0, vecNormSq (dataGrad ν ω (ξ, 0) x) = ∫ x in cube (0 : Vec d) 0, vecNormSq
      (ξ + hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient (solutionZeroTrace (cube 0 0) (cube_isDomain 0 0)
        (coeffField ν.1 0 ω) (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0)) x) := by
    rw [dataGrad, h0]
    rfl
  rw [he]
  refine h.trans ?_
  calc _ ≤ sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * ivpre_R M ν ω ^ 2 * (d * ‖ξ‖ ^ 2) := by gcongr
    _ = _ := by ring

private theorem exists_quad_load (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ν : {v : ℝ // 0 < v})
    (ω : ℤ → ShellField d) (g : Fin d → qiLittleHolder d), quad M ν ω (0, g) ≤
      C * ivpre_R M ν ω ^ 2 * (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)⁻¹ ^ 2 * ‖g‖ ^ 2 := by
  obtain ⟨C, hC, H⟩ := exists_load_energy d
  refine ⟨C * 2, by positivity, fun M ν ω g ↦ ?_⟩
  have hσ : 0 < sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 := (Annealed.sigmaBar _ 0).2
  have ha := coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain (0 : Vec d) 0).2.1
  obtain ⟨u, ⟨ψ, hψ⟩, -, hg, hw⟩ := Weighted.exists_h1_of_isWeakSolution (compare_cube_domain (0 : Vec d) 0).1
    ((eq_solution_iff _ (cube_isDomain 0 0) _ ha 0 (l2OnUnitCube (qiflatS1_field g)) _).1 rfl)
  have hw' : IsDivFormWeakSolutionOn (coeffField ν.1 0 ω) (cube (0 : Vec d) 0) u (qiflatS1_field g) := fun φ ↦ by
    refine (hw φ).trans (congrArg Neg.neg (integral_congr_ae ?_))
    rw [l2OnUnitCube, dite_eq_left (qiflatS1_memLp _)]
    filter_upwards [(qiflatS1_memLp g).coeFn_toLp] with x hx
    rw [hx]
  have h := H _ ha g u hw' ⟨ψ, by rw [hψ]; funext x; simp [vecDot]⟩
  have he : ∫ x in cube (0 : Vec d) 0, vecDot (u.grad x) (matVecMul (coeffField ν.1 0 ω x) (u.grad x)) =
      ν.1 * ∫ x in cube (0 : Vec d) 0, vecNormSq (dataGrad ν ω (0, g) x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (hg.mono fun x hx ↦ ?_)
    dsimp only
    rw [show dataGrad ν ω (0, g) x = u.grad x from hx.symm, ← vecDot_matVecMul_symmPart,
      FirstOrder.osa_symmPart_coeffField]
    simp [matVecMul, vecNormSq, vecDot, Finset.mul_sum, mul_left_comm, Matrix.one_apply]
  rw [he] at h
  have hG := qiflatS3_base_gauge M ν ω
  have hG' : (lowerEllipticity (1 / 8) (.finite 2) 1 0 0 (coeffField ν.1 0 ω))⁻¹ ≤
      2 * ivpre_R M ν ω ^ 2 * (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hσ, mul_comm]
    exact hG
  rw [quad, div_eq_inv_mul, mul_assoc]
  calc _ ≤ (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)⁻¹ * (C * (2 * ivpre_R M ν ω ^ 2 *
        (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)⁻¹) * ‖g‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h.trans (by gcongr)) (inv_nonneg.2 hσ.le)
    _ = _ := by ring

private theorem abs_energyForm_le (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (y y' : Data d)
    (t : C(qiholder_Dbar d, ℝ)) :
    |energyForm M ν ω y y' t| ≤ ‖t‖ * ((quad M ν ω y + quad M ν ω y') / 2) := by
  have hc : 0 < ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 := div_pos ν.2 (Annealed.sigmaBar _ 0).2
  have hy : Integrable (fun x ↦ vecNormSq (dataGrad ν ω y x)) (volume.restrict (cube 0 0)) :=
    LocalStability.locMeas_integrable_vecDot (memLp_dataGrad ν ω y) (memLp_dataGrad ν ω y)
  have hy' : Integrable (fun x ↦ vecNormSq (dataGrad ν ω y' x)) (volume.restrict (cube 0 0)) :=
    LocalStability.locMeas_integrable_vecDot (memLp_dataGrad ν ω y') (memLp_dataGrad ν ω y')
  have hi : Integrable (fun x ↦ ‖t‖ * ((vecNormSq (dataGrad ν ω y x) + vecNormSq (dataGrad ν ω y' x)) / 2))
      (volume.restrict (cube 0 0)) := ((hy.add hy').div_const 2).const_mul ‖t‖
  have h : |∫ x in cube (0 : Vec d) 0, t (qiflatS1_clamp x) * vecDot (dataGrad ν ω y x) (dataGrad ν ω y' x)| ≤
      ∫ x in cube (0 : Vec d) 0, ‖t‖ * ((vecNormSq (dataGrad ν ω y x) + vecNormSq (dataGrad ν ω y' x)) / 2) :=
    (Real.norm_eq_abs _).symm.le.trans (norm_integral_le_of_norm_le hi (ae_of_all _ fun x ↦
      (norm_mul (t (qiflatS1_clamp x)) (vecDot (dataGrad ν ω y x) (dataGrad ν ω y' x))).le.trans
        (mul_le_mul (t.norm_coe_le_norm _) (abs_vecDot_le _ _) (norm_nonneg _) (norm_nonneg _))))
  rw [integral_const_mul, integral_div, integral_add hy hy'] at h
  rw [energyForm_apply, abs_mul, abs_of_pos hc]
  refine (mul_le_mul_of_nonneg_left h hc.le).trans (le_of_eq ?_)
  rw [quad, quad]
  ring

private theorem quad_le (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (y : Data d) :
    quad M ν ω y ≤ 2 * (quad M ν ω (y.1, 0) + quad M ν ω (0, y.2)) := by
  have h (z : Data d) : quad M ν ω z = energyForm M ν ω z z 1 := by
    simp [quad, energyForm_apply, vecNormSq]
  have h0 (z : Data d) : 0 ≤ quad M ν ω z :=
    mul_nonneg (div_pos ν.2 (Annealed.sigmaBar _ 0).2).le (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
  have h1 : ‖(1 : C(qiholder_Dbar d, ℝ))‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun x ↦ by simp
  have hle (z z' : Data d) : energyForm M ν ω z z' 1 ≤ (quad M ν ω z + quad M ν ω z') / 2 :=
    ((le_abs_self _).trans (abs_energyForm_le M ν ω z z' 1)).trans
      (mul_le_of_le_one_left (by linarith [h0 z, h0 z']) h1)
  have hy : quad M ν ω y = quad M ν ω (y.1, 0) + energyForm M ν ω (y.1, 0) (0, y.2) 1 +
      (energyForm M ν ω (0, y.2) (y.1, 0) 1 + quad M ν ω (0, y.2)) := by
    rw [h y, h (y.1, 0), h (0, y.2), ← add_assoc]
    conv_lhs => rw [show y = (y.1, 0) + (0, y.2) by simp]
    simp only [map_add, LinearMap.add_apply]
    ring
  linarith [hle (y.1, 0) (0, y.2), hle (0, y.2) (y.1, 0)]

/-- The energy form is nonnegative on the diagonal, for nonnegative test functions. -/
theorem energyForm_combination_nonneg (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    (e : Fin d → ℝ) (y : Fin d → Data d) {t : C(qiholder_Dbar d, ℝ)} (ht : ∀ v, 0 ≤ t v) :
    0 ≤ ∑ i, ∑ j, e i * e j * energyForm M ν ω (y i) (y j) t := by
  have h : ∑ i, ∑ j, e i * e j * energyForm M ν ω (y i) (y j) t =
      energyForm M ν ω (∑ i, e i • y i) (∑ j, e j • y j) t := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h, energyForm_apply]
  exact mul_nonneg (div_pos ν.2 (Annealed.sigmaBar _ 0).2).le
    (integral_nonneg fun _ ↦ mul_nonneg (ht _) (vecNormSq_nonneg _))

/-- **The energy form is bounded** in terms of the coarse ellipticity of the reference coefficient and
the running diffusivity. -/
theorem exists_energyForm_bound (d : ℕ) [NeZero d] : ∃ C : ℝ, 0 < C ∧ ∀ (M : ABKModel d) (ν : {v : ℝ // 0 < v})
    (ω : ℤ → ShellField d) (y y' : Data d) (t : C(qiholder_Dbar d, ℝ)), |energyForm M ν ω y y' t| ≤
      C * (ivpre_R M ν ω ^ 2 * (1 + (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)⁻¹ ^ 2)) *
        (‖y‖ ^ 2 + ‖y'‖ ^ 2) * ‖t‖ := by
  obtain ⟨C, hC, H⟩ := exists_quad_load d
  refine ⟨d + C, by positivity, fun M ν ω y y' t ↦ ?_⟩
  set s := (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)⁻¹ ^ 2
  have hs : 0 ≤ s := by positivity
  have hq (y : Data d) : quad M ν ω y ≤ 2 * ((d + C) * (ivpre_R M ν ω ^ 2 * (1 + s))) * ‖y‖ ^ 2 := by
    have h₁ := quad_slope M ν ω y.1
    have h₂ := H M ν ω y.2
    have h₃ : d * ivpre_R M ν ω ^ 2 * ‖y.1‖ ^ 2 ≤ d * ivpre_R M ν ω ^ 2 * ‖y‖ ^ 2 := by
      gcongr; exact norm_fst_le y
    have h₄ : C * ivpre_R M ν ω ^ 2 * s * ‖y.2‖ ^ 2 ≤ C * ivpre_R M ν ω ^ 2 * s * ‖y‖ ^ 2 := by
      gcongr; exact norm_snd_le y
    have h₅ : 0 ≤ (d * s + C) * (ivpre_R M ν ω ^ 2 * ‖y‖ ^ 2) := by positivity
    linarith [quad_le M ν ω y]
  refine (abs_energyForm_le M ν ω y y' t).trans ?_
  have h := mul_le_mul_of_nonneg_left (add_le_add (hq y) (hq y')) (norm_nonneg t)
  linarith

end ScalarMultifractal.Constancy
