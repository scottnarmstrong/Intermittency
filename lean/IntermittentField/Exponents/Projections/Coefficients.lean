module

public import IntermittentField.Local.Base.Comparison
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Exports.Ellipticity
import AnomalousScaling.Exports.MeanGradient
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Prelim.Shared.Ellipticity
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.FirstOrder.Good.Cubes
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.CountGeo.Paths

/-!
# Deterministic coefficient estimates on a small cube

Lemma 8.2(b) of the intermittent field paper, sections/08-exponents.tex:77–89.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On volumeAverage_sq_nonneg)
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

private theorem exproj_shift_elliptic {x : Vec d} {i : ℤ} {a : CoeffField d} {H : Mat d}
    (ha : IsUniformlyElliptic (rotCube 1 x i) a) (hH : matTranspose H = -H) :
    IsUniformlyElliptic (rotCube 1 x i) fun p ↦ a p - H := by
  have : IsFiniteMeasure (volume.restrict (rotCube (1 : Mat d) x i)) :=
    isFiniteMeasure_restrict.2
      (rotCube_isDomain (one_mem _) x i).2.1.measure_lt_top.ne
  have hn : matTranspose (-H) = -(-H) :=
    (Matrix.transpose_neg H).trans (congrArg Neg.neg hH)
  simpa only [sub_eq_add_neg] using ha.add_constant_skew hn

private theorem exproj_shift_energy {U : Set (Vec d)} {a : CoeffField d} {H : Mat d} {ν : ℝ}
    (hs : ∀ᵐ p ∂volume.restrict U, symmPart (a p) = ν • (1 : Mat d))
    (hH : matTranspose H = -H) (F : Vec d → Vec d) :
    volumeAverage U (fun p ↦ vecDot (F p) (matVecMul (a p - H) (F p))) =
      ν * volumeAverage U (fun p ↦ vecNormSq (F p)) := by
  have hs' : ∀ᵐ p ∂volume.restrict U, symmPart (a p - H) = ν • (1 : Mat d) := by
    filter_upwards [hs] with p hp
    rw [← hp, symmPart_eq_smul_add_transpose, symmPart_eq_smul_add_transpose]
    have hsub : matTranspose (a p - H) = matTranspose (a p) - matTranspose H :=
      Matrix.transpose_sub _ _
    rw [hsub, hH]
    congr 1
    abel
  unfold volumeAverage
  rw [integral_congr_ae (localBase_energy_eq hs' F), integral_const_mul]
  ring

variable [NeZero d]

private theorem exproj_error_caps {x : Vec d} {i : ℤ} {b : CoeffField d}
    (hb : IsUniformlyElliptic (rotCube 1 x i) b) {σ Z : ℝ} (hσ : 0 < σ)
    (hZ : 1 + homogErrorS (1 / 32) 1 x i b σ ≤ Z) :
    1 ≤ Z ∧ σ * (lowerEllipticity (1 / 32) (.finite 2) 1 x i b)⁻¹ ≤ 2 * Z ^ 2 := by
  let E := homogErrorS (1 / 32) 1 x i b σ
  have hE : 0 ≤ E := homogErrorS_nonneg (by norm_num) ..
  have hZ₁ : 1 ≤ Z := by linarith only [hE, hZ]
  have h := (Exports.ellipticity_le_homogErrorS (one_mem _) hb hσ
    (by norm_num : (0 : ℝ) < 1 / 32)).2.2
  have h₂ : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hsq := pow_le_pow_left₀ (by linarith only [hE] : 0 ≤ 1 + E) hZ 2
  exact ⟨hZ₁, h.trans (by nlinarith only [mul_le_mul_of_nonneg_right h₂ hE, hsq, hE])⟩

/-- The mean gradient bound of Lemma 8.2(b), including the explicit factor two. -/
theorem exproj_mean {x : Vec d} {i : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube 1 x i) a) {ν : ℝ} (hν : 0 < ν)
    (hs : ∀ᵐ p ∂volume.restrict (rotCube 1 x i), symmPart (a p) = ν • (1 : Mat d))
    {H : Mat d} (hH : matTranspose H = -H) {σ Z : ℝ} (hσ : 0 < σ)
    (hZ : 1 + homogErrorS (1 / 32) 1 x i (fun p ↦ a p - H) σ ≤ Z)
    (u : H1Function (rotCube 1 x i)) (hu : IsDivFormWeakSolutionOn a (rotCube 1 x i) u 0) :
    σ * vecNormSq (volumeAverageVec (rotCube 1 x i) u.grad) ≤
      2 * Z ^ 2 * (ν * volumeAverage (rotCube 1 x i) fun p ↦ vecNormSq (u.grad p)) := by
  have hb := exproj_shift_elliptic ha hH
  have hv := (localBase_solution_sub_skew hH u).2 hu
  have h := Exports.vecNormSq_volumeAverageVec_grad_le hb u hv (by norm_num : (0 : ℝ) < 1 / 32)
  rw [exproj_shift_energy hs hH] at h
  have hD : 0 ≤ ν * volumeAverage (rotCube 1 x i) (fun p ↦ vecNormSq (u.grad p)) :=
    mul_nonneg hν.le (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ vecNormSq_nonneg _))
  exact (mul_le_mul_of_nonneg_left h hσ.le).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (exproj_error_caps hb hσ hZ).2 hD)

private theorem exproj_ellipticity {x : Vec d} {i : ℤ} {b : CoeffField d}
    (hb : IsUniformlyElliptic (rotCube 1 x i) b) {σ Z : ℝ} (hσ : 0 < σ)
    (hZ : 1 + homogErrorS (1 / 32) 1 x i b σ ≤ Z)
    {t q : ℝ} (ht : 0 < t) (hq : 1 ≤ q)
    (h : q = 2 ∧ 1 / 32 ≤ t ∨ q = 1 ∧ 2 * (1 / 32) ≤ t) :
    0 < lowerEllipticity t (.finite q) 1 x i b ∧
      0 ≤ upperEllipticity t (.finite q) 1 x i b ∧
      σ * (lowerEllipticity t (.finite q) 1 x i b)⁻¹ ≤ 4 * Z ^ 2 ∧
      σ⁻¹ * upperEllipticity t (.finite q) 1 x i b ≤ 4 * Z ^ 2 := by
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull (one_mem _) hb
  have hadm : (Book.Ch02.MultiscaleExponent.finite q).IsAdmissible := hq
  have hl : 0 < lowerEllipticity t (.finite q) 1 x i b := by
    rw [lowerEllipticity_eq hF]
    exact lambdaSq_pos _ _ ht hadm
  have hL : 0 ≤ upperEllipticity t (.finite q) 1 x i b := by
    rw [upperEllipticity_eq hF]
    exact LambdaSq_nonneg _ _ ht hadm
  have hE := homogErrorS_nonneg (by norm_num : (0 : ℝ) < 1 / 32) 1 x i b σ
  have hsq := pow_le_pow_left₀ (by linarith only [hE] : 0 ≤ 1 + homogErrorS (1 / 32) 1 x i b σ) hZ 2
  have hc := (LocalStability.ellipticity_le_of_homogErrorS (by norm_num) hσ h 1 x i b).trans
    (mul_le_mul_of_nonneg_left hsq (by norm_num))
  exact ⟨hl, hL, (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hσ.le) hL)).trans hc,
    (le_add_of_nonneg_right (mul_nonneg hσ.le (inv_nonneg.mpr hl.le))).trans hc⟩

private theorem exproj_besov_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ (x : Vec d) (i : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (rotCube 1 x i) a →
      ∀ ν : ℝ, 0 < ν →
      (∀ᵐ p ∂volume.restrict (rotCube 1 x i), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ H : Mat d, matTranspose H = -H → ∀ σ Z : ℝ, 0 < σ →
      1 + homogErrorS (1 / 32) 1 x i (fun p ↦ a p - H) σ ≤ Z →
      ∀ u : H1Function (rotCube 1 x i), IsDivFormWeakSolutionOn a (rotCube 1 x i) u 0 →
      let D := ν * volumeAverage (rotCube 1 x i) fun p ↦ vecNormSq (u.grad p)
      besovNegSeminorm (1 / 4) 1 x i u.grad ≤
          ENNReal.ofReal ((3 : ℝ) ^ ((1 / 4 : ℝ) * i) * (K * Z * Real.sqrt (σ⁻¹ * D))) ∧
        besovNegSeminorm (1 / 4) 1 x i (fun p ↦ matVecMul (a p - H) (u.grad p)) ≤
          ENNReal.ofReal ((3 : ℝ) ^ ((1 / 4 : ℝ) * i) * (K * Z * Real.sqrt (σ * D))) := by
  obtain ⟨C, hC, HC⟩ := exists_coarsePoincare_forced_rotCube d
  refine ⟨16 * C, by positivity, fun x i a ha ν hν hs H hH σ Z hσ hZ u hu ↦ ?_⟩
  let D := ν * volumeAverage (rotCube 1 x i) fun p ↦ vecNormSq (u.grad p)
  change _ ≤ ENNReal.ofReal (_ * (_ * Real.sqrt (σ⁻¹ * D))) ∧
    _ ≤ ENNReal.ofReal (_ * (_ * Real.sqrt (σ * D)))
  have hD : 0 ≤ D := mul_nonneg hν.le (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ vecNormSq_nonneg _))
  have hb := exproj_shift_elliptic ha hH
  have hv := (localBase_solution_sub_skew hH u).2 hu
  have hZ₁ := (exproj_error_caps hb hσ hZ).1
  have ⟨hl, hL, hlcap, hLcap⟩ := exproj_ellipticity hb hσ hZ
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 : ℝ) ≤ 2) (Or.inl ⟨rfl, by norm_num⟩)
  have he := HC 1 (one_mem _) x i (fun p ↦ a p - H) hb (1 / 4)
    (by norm_num) (by norm_num) 0 MemLp.zero
    (by rw [FirstOrder.foGood_fracSeminorm_zero]; exact ENNReal.zero_ne_top) u hv
  rw [exproj_shift_energy hs hH] at he
  norm_num only [FirstOrder.foGood_fracSeminorm_zero, ENNReal.toReal_zero, mul_zero, add_zero,
    show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num] at he
  have bound {L S : ℝ} (hL₀ : 0 ≤ L) (_hS : 0 ≤ S) (hLS : L ≤ 4 * Z ^ 2 * S) :
      C * 8 * Real.sqrt L * Real.sqrt D ≤ 16 * C * Z * Real.sqrt (S * D) := by
    rw [mul_assoc (C * 8), ← Real.sqrt_mul hL₀]
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_right hLS hD)) (by positivity)).trans_eq ?_
    rw [mul_assoc (4 * Z ^ 2), Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      Real.sqrt_sq (by linarith only [hZ₁]), show Real.sqrt 4 = 2 by
        rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    ring
  have hlow : (lowerEllipticity (1 / 8) (.finite 2) 1 x i (fun p ↦ a p - H))⁻¹ ≤
      4 * Z ^ 2 * σ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hσ, mul_comm]
    exact hlcap
  have hup : upperEllipticity (1 / 8) (.finite 2) 1 x i (fun p ↦ a p - H) ≤
      4 * Z ^ 2 * σ := by
    rw [← div_le_iff₀ hσ, div_eq_mul_inv, mul_comm]
    exact hLcap
  constructor
  · refine he.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    rw [Real.rpow_neg hl.le, ← Real.inv_rpow hl.le, ← Real.sqrt_eq_rpow]
    exact bound (inv_nonneg.mpr hl.le) (inv_nonneg.mpr hσ.le) hlow
  · refine he.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    rw [← Real.sqrt_eq_rpow]
    exact bound hL hσ.le hup

/-- The weighted sum of squared gradient and flux projections in Lemma 8.2(b).
The factor on each squared Besov seminorm makes its weights relative to the parent scale. -/
theorem exproj_besov :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (rotCube 1 x i) a →
      ∀ ν : ℝ, 0 < ν →
      (∀ᵐ p ∂volume.restrict (rotCube 1 x i), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ H : Mat d, matTranspose H = -H → ∀ σ Z : ℝ, 0 < σ →
      1 + homogErrorS (1 / 32) 1 x i (fun p ↦ a p - H) σ ≤ Z →
      ∀ u : H1Function (rotCube 1 x i), IsDivFormWeakSolutionOn a (rotCube 1 x i) u 0 →
      ENNReal.ofReal ((3 : ℝ) ^ (-(1 / 2 : ℝ) * i)) *
        (ENNReal.ofReal σ * besovNegSeminorm (1 / 4) 1 x i u.grad ^ 2 +
          ENNReal.ofReal σ⁻¹ *
            besovNegSeminorm (1 / 4) 1 x i (fun p ↦ matVecMul (a p - H) (u.grad p)) ^ 2) ≤
      ENNReal.ofReal (C * Z ^ 2 *
        (ν * volumeAverage (rotCube 1 x i) fun p ↦ vecNormSq (u.grad p))) := by
  obtain ⟨K, hK, HK⟩ := exproj_besov_bounds (d := d)
  refine ⟨2 * K ^ 2, by positivity, fun x i a ha ν hν hs H hH σ Z hσ hZ u hu ↦ ?_⟩
  let D := ν * volumeAverage (rotCube 1 x i) fun p ↦ vecNormSq (u.grad p)
  let r := (3 : ℝ) ^ ((1 / 4 : ℝ) * i)
  have hr : 0 < r := Real.rpow_pos_of_pos three_pos _
  have hD : 0 ≤ D := mul_nonneg hν.le (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ vecNormSq_nonneg _))
  have hZ₀ : 0 ≤ Z := zero_le_one.trans (exproj_error_caps (exproj_shift_elliptic ha hH) hσ hZ).1
  obtain ⟨hg, hf⟩ := HK x i a ha ν hν hs H hH σ Z hσ hZ u hu
  have cap (S : ℝ) (hS : 0 ≤ S) (B : ℝ≥0∞)
      (hB : B ≤ ENNReal.ofReal (r * (K * Z * Real.sqrt (S * D)))) :
      B ^ 2 ≤ ENNReal.ofReal (r ^ 2 * (K ^ 2 * Z ^ 2 * (S * D))) := by
    refine (pow_le_pow_left' hB 2).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (mul_nonneg hS hD)]
  have scale : (3 : ℝ) ^ (-(1 / 2 : ℝ) * i) = (r ^ 2)⁻¹ := by
    rw [show -(1 / 2 : ℝ) * i = -(((1 / 4 : ℝ) * i) * 2) by ring,
      Real.rpow_neg three_pos.le, Real.rpow_mul three_pos.le, Real.rpow_two]
  refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (cap _ (inv_nonneg.mpr hσ.le) _ hg))
    (mul_le_mul' le_rfl (cap _ hσ.le _ hf)))).trans_eq ?_
  rw [← ENNReal.ofReal_mul hσ.le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [scale]
  field_simp [hr.ne', hσ.ne']
  ring

/-- The parent oscillation bound of Lemma 8.2(b). -/
theorem exproj_osc :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (rotCube 1 x i) a →
      ∀ ν : ℝ, 0 < ν →
      (∀ᵐ p ∂volume.restrict (rotCube 1 x i), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ H : Mat d, matTranspose H = -H → ∀ σ Z : ℝ, 0 < σ →
      1 + homogErrorS (1 / 32) 1 x i (fun p ↦ a p - H) σ ≤ Z →
      ∀ u : H1Function (rotCube 1 x i), IsDivFormWeakSolutionOn a (rotCube 1 x i) u 0 →
      σ * cubeOscillation (rotCube 1 x i) i u.toFun ^ 2 ≤
        C * Z ^ 2 * (ν * volumeAverage (rotCube 1 x i) fun p ↦ vecNormSq (u.grad p)) := by
  obtain ⟨K, hK, HK⟩ := exproj_besov_bounds (d := d)
  obtain ⟨B, hB, HB⟩ := exists_cubeOscillation_le_besovNegSeminorm d
  refine ⟨(B * (3 / 4 : ℝ)⁻¹ * K) ^ 2, by positivity, fun x i a ha ν hν hs H hH σ Z hσ hZ u hu ↦ ?_⟩
  let D := ν * volumeAverage (rotCube 1 x i) fun p ↦ vecNormSq (u.grad p)
  have hD : 0 ≤ D := mul_nonneg hν.le (mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg fun _ ↦ vecNormSq_nonneg _))
  have hZ₀ : 0 ≤ Z := zero_le_one.trans (exproj_error_caps (exproj_shift_elliptic ha hH) hσ hZ).1
  have hg := (HK x i a ha ν hν hs H hH σ Z hσ hZ u hu).1
  have ho := HB 1 (one_mem _) x i (3 / 4) (by norm_num) (by norm_num) u
  rw [show 1 - (3 / 4 : ℝ) = 1 / 4 by norm_num, show (3 / 4 : ℝ) - 1 = -(1 / 4) by norm_num] at ho
  have hprod := ho.trans (mul_le_mul' le_rfl hg)
  rw [← ENNReal.ofReal_mul (by positivity)] at hprod
  have heq : B * (3 / 4 : ℝ)⁻¹ * (3 : ℝ) ^ (-(1 / 4 : ℝ) * i) *
      ((3 : ℝ) ^ ((1 / 4 : ℝ) * i) * (K * Z * Real.sqrt (σ⁻¹ * D))) =
      B * (3 / 4 : ℝ)⁻¹ * K * Z * Real.sqrt (σ⁻¹ * D) := by
    rw [mul_assoc (B * _), ← mul_assoc ((3 : ℝ) ^ _), ← Real.rpow_add three_pos]
    have hr : -(1 / 4 : ℝ) * i + (1 / 4 : ℝ) * i = 0 := by ring
    rw [hr, Real.rpow_zero, one_mul]
    ring
  rw [heq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hprod
  have hosc : 0 ≤ cubeOscillation (rotCube 1 x i) i u.toFun :=
    mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  have hsq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hosc hprod 2) hσ.le
  refine hsq.trans_eq ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  change _ = _ * D
  field_simp [hσ.ne']

/-- Interior Caccioppoli on the displaced cube of scale two below the parent,
with the fourth power of the error budget as in Lemma 8.2(b). -/
theorem exproj_cacc :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (i : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (rotCube 1 x i) a →
      ∀ ν : ℝ, 0 < ν →
      (∀ᵐ p ∂volume.restrict (rotCube 1 x i), symmPart (a p) = ν • (1 : Mat d)) →
      ∀ H : Mat d, matTranspose H = -H → ∀ σ Z : ℝ, 0 < σ →
      1 + homogErrorS (1 / 32) 1 x i (fun p ↦ a p - H) σ ≤ Z →
      ∀ u : H1Function (rotCube 1 x i), IsDivFormWeakSolutionOn a (rotCube 1 x i) u 0 →
      ∀ y : Vec d, ‖y - x‖ ≤ (3 : ℝ) ^ i / 3 →
      ν * volumeAverage (rotCube 1 y (i - 2)) (fun p ↦ vecNormSq (u.grad p)) ≤
        C * Z ^ 4 * σ * cubeOscillation (rotCube 1 x i) i u.toFun ^ 2 := by
  obtain ⟨K, hK, HK⟩ := exists_caccioppoli_rotCube d
  refine ⟨16 * (2 * K) ^ 4, by positivity, fun x i a ha ν hν hs H hH σ Z hσ hZ u hu y hy ↦ ?_⟩
  let T := rotCube (1 : Mat d) x i
  let J := rotCube (1 : Mat d) y (i - 2)
  let b : CoeffField d := fun p ↦ a p - H
  let z := y - x
  have hxz : x + z = y := add_sub_cancel x y
  have h3 : 0 < (3 : ℝ) ^ i := zpow_pos three_pos _
  have hz : z ∈ openCubeSet (originCube d i) := by
    rw [← cube_zero_eq, mem_cube_iff_norm_sub_lt, sub_zero]
    exact hy.trans_lt (by linarith only [h3])
  have hpatch : cube z (i - 1) ⊆ cube 0 i := by
    intro p hp
    rw [mem_cube_iff_norm_sub_lt] at hp ⊢
    rw [sub_zero]
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_one] at hp
    have htriangle := norm_add_le (p - z) z
    rw [sub_add_cancel] at htriangle
    exact htriangle.trans_lt (by linarith only [hp, hy])
  have hJT : J ⊆ T := by
    change rotCube 1 y (i - 2) ⊆ rotCube 1 x i
    rw [compare_rotCube_one, compare_rotCube_one]
    intro p hp
    rw [mem_cube_iff_norm_sub_lt] at hp ⊢
    rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), show (3 : ℝ) ^ (2 : ℤ) = 9 by norm_num] at hp
    have htriangle := norm_add_le (p - y) (y - x)
    rw [sub_add_sub_cancel] at htriangle
    exact htriangle.trans_lt (by linarith only [hp, hy, h3])
  have hb : IsUniformlyElliptic T b := exproj_shift_elliptic ha hH
  have : IsFiniteMeasure (volumeMeasureOn (rotCube (1 : Mat d) x i)) :=
    isFiniteMeasure_restrict.2 (rotCube_isDomain (one_mem _) x i).2.1.measure_lt_top.ne
  let v := u.addConst (-volumeAverage T u.toFun)
  have hgrad : v.grad = u.grad := funext fun p ↦ H1Function.grad_addConst _ _ p
  have hv : IsDivFormWeakSolutionOn b T v 0 := fun φ ↦ by
    rw [hgrad]
    exact (localBase_solution_sub_skew hH u).2 hu φ
  have ht := localizedZeroTraceFunctionOn_rotCube (R := (1 : Mat d)) (one_mem _)
    x hpatch v
  have he := HK 1 (one_mem _) x i b hb (1 / 4) (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) z hz v hv ht
  change volumeAverage (T ∩ rotCube 1 (x + z) (i - 2)) _ ≤ _ at he
  rw [hxz, Set.inter_eq_right.mpr hJT, hgrad,
    exproj_shift_energy (ae_restrict_of_ae_restrict_of_subset hJT hs) hH] at he
  have hosc : cubeOscillation T i u.toFun ^ 2 =
      (3 : ℝ) ^ (-2 * (i : ℝ)) * volumeAverage T (fun p ↦ v.toFun p ^ 2) := by
    rw [cubeOscillation, normalizedL2On, mul_pow, Real.sq_sqrt (volumeAverage_sq_nonneg _ _)]
    congr 1
    · rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast three_pos.le]
      push_cast
      congr 1
      ring
  have ⟨hl, hL, hlcap, hLcap⟩ := exproj_ellipticity hb hσ hZ
    (by norm_num : (0 : ℝ) < 1 / 4) (le_refl (1 : ℝ)) (Or.inr ⟨rfl, by norm_num⟩)
  let L := upperEllipticity (1 / 4) (.finite 1) 1 x i b
  let l := lowerEllipticity (1 / 4) (.finite 1) 1 x i b
  have hratio : L / l ≤ (4 * Z ^ 2) ^ 2 := by
    have hp := mul_le_mul hLcap hlcap (by positivity) (by positivity)
    have heq : (σ⁻¹ * L) * (σ * l⁻¹) = L / l := by
      rw [div_eq_mul_inv]
      field_simp [hσ.ne']
    rw [← heq, pow_two]
    exact hp
  have hL' : L ≤ 4 * Z ^ 2 * σ := by
    rw [← div_le_iff₀ hσ, div_eq_mul_inv, mul_comm]
    exact hLcap
  have hZ₀ : 0 ≤ Z := zero_le_one.trans (exproj_error_caps hb hσ hZ).1
  have hroot : (L / l) ^ (1 / 2 : ℝ) ≤ 4 * Z ^ 2 := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt hratio).trans_eq (Real.sqrt_sq (by positivity))
  norm_num only at he
  have hc : K / (1 / 2 : ℝ) = 2 * K := by ring
  change _ ≤ (K / (1 / 2 : ℝ)) ^ (4 : ℝ) * (L / l) ^ (1 / 2 : ℝ) * L *
    (3 : ℝ) ^ (-2 * (i : ℝ)) * volumeAverage T (fun p ↦ v.toFun p ^ 2) at he
  rw [hc, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
    mul_assoc ((2 * K) ^ 4 * _ * _), ← hosc] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hbnd := mul_le_mul (mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ (2 * K) ^ 4))
    hL' hL (by positivity : 0 ≤ (2 * K) ^ 4 * (4 * Z ^ 2))
  exact hbnd.trans_eq (by ring)

end IntermittentField
