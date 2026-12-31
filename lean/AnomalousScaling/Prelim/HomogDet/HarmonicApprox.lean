module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.HomogDet.Transport
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Prelim.HomogDet.ErrorSubcube
import AnomalousScaling.Prelim.HomogDet.Forcing
import AnomalousScaling.Prelim.HomogDet.HarmonicReplacement
import Algsuperdiff.Section3.Provider.ErrorComparison.CubeMonotonicity
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdasUpper
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorPrefactor
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseBoundaryClause
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseGrainingEnvelope
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseGrainingL2Interior
import Algsuperdiff.Section4.Provider.ExcessDecay.InteriorGlue
import Algsuperdiff.Section4.Provider.ExcessDecay.ReplacementDatum
import Algsuperdiff.Section4.Provider.ExcessDecay.ReplacementDatumHarmonic

/-!
# Harmonic approximation on one cube

The interior case of ABK26 Lemma 4.10, (4.45), for a field which is uniformly elliptic on
`R(x + □_n)`, without the good event: the hypothesis is `𝓔_{s/8,∞,2} ≤ s^4`. The pulled-back
solution is compared on `□_{n-2}` with the harmonic function having its boundary values.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch03
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section3.Provider.ErrorComparison
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ}

private theorem fracSeminorm_mono_set (s : ℝ) {U V : Set (Vec d)} (h : V ⊆ U) {c : ℝ≥0∞}
    (hc : volume U ≤ c * volume V) (hV : volume V ≠ 0) (hV' : volume V ≠ ∞)
    (hc' : c ≠ ∞) (hU : volume U ≠ 0) (g : Vec d → Vec d) :
    fracSeminorm s V g ≤ c ^ (1 / 2 : ℝ) * fracSeminorm s U g := by
  unfold fracSeminorm
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hUtop : volume U ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hc' hV') hc
  have hinv : (volume V)⁻¹ ≤ c * (volume U)⁻¹ :=
    calc (volume V)⁻¹ = volume U * (volume V)⁻¹ * (volume U)⁻¹ := by
          rw [mul_comm (volume U), mul_assoc, ENNReal.mul_inv_cancel hU hUtop, mul_one]
      _ ≤ c * volume V * (volume V)⁻¹ * (volume U)⁻¹ := by gcongr
      _ = c * (volume U)⁻¹ := by rw [mul_assoc c, ENNReal.mul_inv_cancel hV hV', mul_one]
  rw [← mul_assoc]
  exact mul_le_mul' hinv (le_trans (lintegral_mono fun _ ↦ lintegral_mono_set h)
    (lintegral_mono_set h))

private theorem volume_openCubeSet_originCube_eq (m : ℤ) :
    volume (openCubeSet (originCube d m)) = ENNReal.ofReal (((3 : ℝ) ^ m) ^ d) := by
  rw [← ENNReal.ofReal_toReal (volume_openCubeSet_lt_top _).ne, volume_openCubeSet_toReal]
  simp [cubeVolume, cubeScaleFactor, originCube]

/-- `𝔥_s(g; □_{n-2}) ≤ 3^d 𝔥_s(g; □_n)`. -/
private theorem fracSeminorm_central_le (s : ℝ) (n : ℤ) (g : Vec d → Vec d)
    (hsub : openCubeSet (originCube d (n - 2)) ⊆ openCubeSet (originCube d n)) :
    fracSeminorm s (openCubeSet (originCube d (n - 2))) g ≤
      ENNReal.ofReal ((3 : ℝ) ^ d) * fracSeminorm s (openCubeSet (originCube d n)) g := by
  have hne : ∀ m : ℤ, volume (openCubeSet (originCube d m)) ≠ 0 := fun m ↦ by
    rw [volume_openCubeSet_originCube_eq]
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h9 : ENNReal.ofReal (((3 : ℝ) ^ d) ^ 2) ^ (1 / 2 : ℝ) = ENNReal.ofReal ((3 : ℝ) ^ d) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by positivity)]
  rw [← h9]
  refine fracSeminorm_mono_set s hsub (le_of_eq ?_) (hne _) (volume_openCubeSet_lt_top _).ne
    ENNReal.ofReal_ne_top (hne _) g
  rw [volume_openCubeSet_originCube_eq, volume_openCubeSet_originCube_eq,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  rw [← pow_mul, mul_comm d 2, pow_mul, ← mul_pow]
  congr 1
  rw [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0)]
  norm_num
  ring

/-- The energy of a solution on the central subcube, from (2.91) and `𝓔_{s/8,∞,2} ≤ 1`. -/
private theorem exists_energy_central_le (d : ℕ) [NeZero d] :
    ∃ K : ℝ, 0 < K ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (n : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x n) a →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 0 < s → s ≤ 1 / 4 → ∀ g : Vec d → Vec d,
        MemVectorL2 (rotCube R x n) g → fracSeminorm s (rotCube R x n) g ≠ ∞ →
      ∀ u : H1Function (rotCube R x n), IsDivFormWeakSolutionOn a (rotCube R x n) u g →
        homogError (s / 8) .infinity (.finite 2) R x n a σ ≤ 1 →
        volumeAverage (rotCube R x (n - 2))
            (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) ≤
          K * (σ * ((3 : ℝ) ^ (-n) * normalizedL2On (rotCube R x n) u.toFun) ^ 2 +
            s ^ (-11 : ℝ) * σ⁻¹ *
              ((3 : ℝ) ^ (s * n) * (fracSeminorm s (rotCube R x n) g).toReal) ^ 2) := by
  obtain ⟨C, hC, H⟩ := exists_caccioppoli_forced_rotCube d
  set C0 : ℝ := max 1 (2 * C) with hC0
  have hC01 : 1 ≤ C0 := le_max_left _ _
  refine ⟨C0 ^ 3 * 625 * 20480, by positivity,
    fun R hR x n a ha σ hσ s hs hs4 g hg hfin u hu hE ↦ ?_⟩
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  set Q := originCube d n with hQ
  have h8 : 0 < s / 8 := by linarith
  have h1adm : (Ch02.MultiscaleExponent.finite 1).IsAdmissible := by
    norm_num [Ch02.MultiscaleExponent.IsAdmissible]
  have h2adm : (Ch02.MultiscaleExponent.finite 2).IsAdmissible := by
    norm_num [Ch02.MultiscaleExponent.IsAdmissible]
  rw [homogError_eq hF] at hE
  have hE0 : 0 ≤ Ch02.HomogenizationErrorOnCube Q (s / 8) .infinity (.finite 2) F
      (σ • (1 : Mat d)) := by
    have h := homogenizationErrorOnCube_one_le_two_half F Q (σ • (1 : Mat d))
      (s := s / 4) (by linarith)
    rw [show s / 4 / 2 = s / 8 by ring] at h
    exact (Ch02.HomogenizationErrorOnCube_infinity_one_nonneg Q F _
      (by linarith : 0 < s / 4)).trans h
  have h5 : max (σ⁻¹ * Ch02.LambdaSq Q (s / 8) (.finite 2) F)
      (σ * (Ch02.lambdaSq Q (s / 8) (.finite 2) F)⁻¹) ≤ 5 := by
    refine (max_weightedEllipticity_le_one_add_two_mul_sq_add_sqrt_two_mul Q F h8 hσ).trans ?_
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    change 1 + 2 * Ch02.HomogenizationErrorOnCube Q (s / 8) .infinity (.finite 2) F
        (σ • (1 : Mat d)) ^ 2 + Real.sqrt 2 *
        Ch02.HomogenizationErrorOnCube Q (s / 8) .infinity (.finite 2) F (σ • (1 : Mat d)) ≤ 5
    nlinarith only [hE, hE0, hsqrt2, Real.sqrt_nonneg 2]
  set Lam := upperEllipticity (s / 4) (.finite 1) R x n a with hLamdef
  set lam := lowerEllipticity (s / 2) (.finite 1) R x n a with hlamdef
  have hLam1 : Lam ≤ 5 * σ := by
    have h : Ch02.LambdaSq Q (s / 4) (.finite 1) F ≤ Ch02.LambdaSq Q (s / 8) (.finite 2) F := by
      have h := LambdaSq_finite_one_le_finite_two_half Q F (u := s / 4) (by linarith)
      rwa [show s / 4 / 2 = s / 8 by ring] at h
    have h' := (le_max_left _ _).trans h5
    rw [inv_mul_eq_div, div_le_iff₀ hσ] at h'
    rw [hLamdef, upperEllipticity_eq hF]
    exact h.trans h'
  have hlampos : 0 < lam := by
    rw [hlamdef, lowerEllipticity_eq hF]
    exact Ch02.lambdaSq_pos _ _ (by linarith) h1adm
  have hlaminv : lam⁻¹ ≤ 5 * σ⁻¹ := by
    have h1 : Ch02.lambdaSq Q (s / 4) (.finite 1) F ≤ Ch02.lambdaSq Q (s / 2) (.finite 1) F :=
      Ch02.lambdaSq_mono _ _ (by linarith) (by linarith) h1adm
    have h2 : (Ch02.lambdaSq Q (s / 4) (.finite 1) F)⁻¹ ≤
        (Ch02.lambdaSq Q (s / 8) (.finite 2) F)⁻¹ := by
      have h := lambdaSq_finite_one_inv_le_finite_two_half Q F (u := s / 4) (by linarith)
      rwa [show s / 4 / 2 = s / 8 by ring] at h
    have h3 : (Ch02.lambdaSq Q (s / 8) (.finite 2) F)⁻¹ ≤ 5 * σ⁻¹ := by
      have h := (le_max_right _ _).trans h5
      rw [← div_eq_mul_inv, le_div_iff₀ hσ, mul_comm]
      exact h
    rw [hlamdef, lowerEllipticity_eq hF]
    exact (inv_anti₀ (Ch02.lambdaSq_pos _ _ (by linarith) h1adm) h1).trans (h2.trans h3)
  have hlamLam : lam ≤ Lam := by
    rw [hlamdef, hLamdef, lowerEllipticity_eq hF, upperEllipticity_eq hF]
    exact lambdaS_le_LambdaS Q F (s := s / 4) (t := s / 2) (by linarith) (by linarith)
  have hLampos : 0 ≤ Lam := hlampos.le.trans hlamLam
  have hlamle : lam ≤ 5 * σ := hlamLam.trans hLam1
  have h0Q : (0 : Vec d) ∈ openCubeSet Q := zero_mem_openCubeSet_originCube d n
  have htr := localizedZeroTraceFunctionOn_rotCube hR x (z := 0) (l := n)
    (by
      rw [cube_zero_eq, cube_zero_eq]
      exact openCubeSet_subset_of_mem_descendantsAtScale (by
        change n - 1 ≤ n
        omega) (by
        rw [descendantsAtScale_eq_descendantsAtDepth (originCube d n) (by
          change n - 1 ≤ n
          omega), show ((originCube d n).scale - (n - 1)).toNat = 1 by
          change (n - (n - 1)).toNat = 1
          omega]
        exact_mod_cast originCube_mem_descendantsAtDepth d n 1)) u
  have h := H R hR x n a ha (s / 4) (s / 2) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) g hg (by rwa [show 2 * (s / 2) = s by ring]) 0 h0Q u hu htr
  have hinter : rotCube R x n ∩ rotCube R (x + 0) (n - 2) = rotCube R x (n - 2) := by
    rw [add_zero]
    refine Set.inter_eq_right.2 (Set.image_mono (Set.vadd_set_mono ?_))
    refine openCubeSet_subset_of_mem_descendantsAtScale (Q := originCube d n) (k := n - 2)
      (by
        change n - 2 ≤ n
        omega) ?_
    rw [descendantsAtScale_eq_descendantsAtDepth (originCube d n) (by
      change n - 2 ≤ n
      omega), show ((originCube d n).scale - (n - 2)).toNat = 2 by
      change (n - (n - 2)).toNat = 2
      omega]
    exact_mod_cast originCube_mem_descendantsAtDepth d n 2
  rw [hinter, ← hLamdef, ← hlamdef, show 2 * (s / 2) = s by ring] at h
  have hsq : volumeAverage (rotCube R x n) (fun y ↦ u.toFun y ^ 2) =
      normalizedL2On (rotCube R x n) u.toFun ^ 2 := by
    refine (Real.sq_sqrt ?_).symm
    exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [hsq] at h
  set M := normalizedL2On (rotCube R x n) u.toFun
  set H0 := (fracSeminorm s (rotCube R x n) g).toReal
  have h13 : 13 / 16 ≤ 1 - s / 4 - s / 2 := by linarith
  have hden : 0 < 1 - s / 4 - s / 2 := by linarith
  have hexp : 2 + 4 * (s / 4) / (1 - s / 4 - s / 2) ≤ 3 := by
    have : 4 * (s / 4) / (1 - s / 4 - s / 2) ≤ 1 := by
      rw [div_le_one hden]
      linarith
    linarith
  have hexp0 : 0 ≤ 2 + 4 * (s / 4) / (1 - s / 4 - s / 2) :=
    add_nonneg zero_le_two (div_nonneg (by linarith) hden.le)
  have hA : (C / (1 - s / 4 - s / 2)) ^ (2 + 4 * (s / 4) / (1 - s / 4 - s / 2)) ≤ C0 ^ 3 := by
    have hbase : C / (1 - s / 4 - s / 2) ≤ C0 := by
      refine le_trans ?_ (le_max_right _ _)
      rw [div_le_iff₀ hden]
      nlinarith only [hC, h13]
    refine (Real.rpow_le_rpow (div_nonneg hC.le hden.le) hbase hexp0).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le hC01 hexp).trans_eq ?_
    exact_mod_cast Real.rpow_natCast C0 3
  have hB : (Lam / lam) ^ ((1 - s / 2) / (1 - s / 4 - s / 2)) ≤ 625 := by
    have hratio : Lam / lam ≤ 25 := by
      rw [div_eq_mul_inv]
      refine (mul_le_mul hLam1 hlaminv (inv_nonneg.2 hlampos.le) (by positivity)).trans_eq ?_
      field_simp
      ring
    have hp : (1 - s / 2) / (1 - s / 4 - s / 2) ≤ 2 := by
      rw [div_le_iff₀ hden]
      linarith
    have hp0 : 0 ≤ (1 - s / 2) / (1 - s / 4 - s / 2) := div_nonneg (by linarith) hden.le
    refine (Real.rpow_le_rpow (div_nonneg hLampos hlampos.le) hratio hp0).trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp).trans_eq ?_
    rw [Real.rpow_two]
    norm_num
  have h11 : (s / 2) ^ (-11 : ℝ) = 2048 * s ^ (-11 : ℝ) := by
    rw [Real.div_rpow hs.le zero_le_two, Real.rpow_neg zero_le_two,
      show (11 : ℝ) = (11 : ℕ) by norm_num, Real.rpow_natCast]
    norm_num
    ring
  have h3n : (3 : ℝ) ^ (-2 * (n : ℝ)) = ((3 : ℝ) ^ (-n)) ^ 2 := by
    rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast three_pos.le]
    congr 1
    push_cast
    ring
  have hinv : (1 - s)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  have hinv0 : 0 ≤ (1 - s)⁻¹ := inv_nonneg.2 (by linarith)
  have hs11 : 0 ≤ s ^ (-11 : ℝ) := Real.rpow_nonneg hs.le _
  set X := σ * ((3 : ℝ) ^ (-n) * M) ^ 2 with hX
  set Y := s ^ (-11 : ℝ) * σ⁻¹ * ((3 : ℝ) ^ (s * n) * H0) ^ 2 with hY
  have hX0 : 0 ≤ X := mul_nonneg hσ.le (sq_nonneg _)
  have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg hs11 (inv_nonneg.2 hσ.le)) (sq_nonneg _)
  have hT : lam * (3 : ℝ) ^ (-2 * (n : ℝ)) * M ^ 2 +
        (1 - s)⁻¹ * (s / 2) ^ (-11 : ℝ) * lam⁻¹ * ((3 : ℝ) ^ (s * n) * H0) ^ 2 ≤
      20480 * (X + Y) := by
    have h1 : lam * (3 : ℝ) ^ (-2 * (n : ℝ)) * M ^ 2 ≤ 5 * X := by
      rw [h3n, hX, mul_assoc, ← mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hlamle (sq_nonneg _)
    have h2 : (1 - s)⁻¹ * (s / 2) ^ (-11 : ℝ) * lam⁻¹ *
        ((3 : ℝ) ^ (s * n) * H0) ^ 2 ≤ 20480 * Y := by
      rw [h11]
      have h := mul_le_mul (mul_le_mul_of_nonneg_right hinv
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2048) hs11)) hlaminv (inv_nonneg.2 hlampos.le)
        (mul_nonneg zero_le_two (mul_nonneg (by norm_num) hs11))
      refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
      rw [hY]
      ring
    linarith only [h1, h2, hX0]
  have hT0 : 0 ≤ lam * (3 : ℝ) ^ (-2 * (n : ℝ)) * M ^ 2 +
      (1 - s)⁻¹ * (s / 2) ^ (-11 : ℝ) * lam⁻¹ * ((3 : ℝ) ^ (s * n) * H0) ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg hlampos.le (Real.rpow_nonneg three_pos.le _))
      (sq_nonneg _)) (mul_nonneg (mul_nonneg (mul_nonneg hinv0 (Real.rpow_nonneg
      (by linarith) _)) (inv_nonneg.2 hlampos.le)) (sq_nonneg _))
  refine h.trans ((mul_le_mul (mul_le_mul hA hB (Real.rpow_nonneg (div_nonneg hLampos hlampos.le) _)
    (by positivity)) hT hT0 (by positivity)).trans_eq ?_)
  ring

private theorem error_central_le [NeZero d] (F : Ch02.TriadicCoeffFamily d) (n : ℤ)
    (a0 : Mat d) {s : ℝ} (hs : 0 < s) (hs4 : s ≤ 1 / 4)
    (hQ : originCube d (n - 2) ∈ descendantsAtScale (originCube d n)
      ((originCube d n).scale - (2 : ℕ))) :
    0 ≤ Ch02.HomogenizationErrorOnCube (originCube d n) (s / 8) .infinity (.finite 2) F a0 ∧
      Ch02.HomogenizationErrorOnCube (originCube d (n - 2)) (s / 8) .infinity (.finite 2) F a0 ≤
        3 * Ch02.HomogenizationErrorOnCube (originCube d n) (s / 8) .infinity (.finite 2) F a0 := by
  have h0 : 0 ≤ Ch02.HomogenizationErrorOnCube (originCube d n) (s / 8) .infinity (.finite 2)
      F a0 := by
    have h := homogenizationErrorOnCube_one_le_two_half F (originCube d n) a0
      (s := s / 4) (by linarith)
    rw [show s / 4 / 2 = s / 8 by ring] at h
    exact (Ch02.HomogenizationErrorOnCube_infinity_one_nonneg _ F _
      (by linarith : 0 < s / 4)).trans h
  refine ⟨h0, ?_⟩
  refine (homogenizationErrorOnCube_le_of_mem_descendants F (j := 2) hQ a0
    (by linarith : 0 < s / 8) two_pos).trans (mul_le_mul_of_nonneg_right ?_ h0)
  have : s / 8 * ((2 : ℕ) : ℝ) ≤ 1 := by
    push_cast
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) this).trans_eq
    (Real.rpow_one 3)

/-- ABK26 Lemma 4.10 in the interior case, (4.45), on `R(x + □_n)`, without the good event: if
`𝓔_{s/8,∞,2} ≤ s^4`, the pulled-back solution is close on `□_{n-2}` to a harmonic function. -/
theorem exists_harmonicApprox_rotCube (d : ℕ) [NeZero d] :
    ∃ K : ℝ, 0 < K ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (n : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x n) a →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 0 < s → s ≤ 1 / 4 → ∀ g : Vec d → Vec d,
        MemVectorL2 (rotCube R x n) g → fracSeminorm s (rotCube R x n) g ≠ ∞ →
      ∀ u : H1Function (rotCube R x n), IsDivFormWeakSolutionOn a (rotCube R x n) u g →
        homogError (s / 8) .infinity (.finite 2) R x n a σ ≤ s ^ 4 →
      ∃ v : H1Function (openCubeSet (originCube d (n - 2))),
        IsWeaklyHarmonicOn (openCubeSet (originCube d (n - 2))) v ∧
        ∀ c : ℝ, (3 : ℝ) ^ (-n) * normalizedL2On (openCubeSet (originCube d (n - 2)))
            (fun y ↦ u.toFun (matVecMul R (y + x)) - v.toFun y) ≤
          K * (s ^ (-4 : ℝ) * homogError (s / 8) .infinity (.finite 2) R x n a σ *
              ((3 : ℝ) ^ (-n) * normalizedL2On (rotCube R x n) (fun y ↦ u.toFun y - c)) +
            s ^ (-6 : ℝ) * σ⁻¹ *
              ((3 : ℝ) ^ (s * n) * (fracSeminorm s (rotCube R x n) g).toReal)) := by
  obtain ⟨Kc, hKc, Hc⟩ := exists_energy_central_le d
  obtain ⟨CF, hCF, HF⟩ := exists_forceBesov_le_fracSeminorm d
  obtain ⟨Kr, hKr, Hr⟩ := exists_harmonicReplacement_bound d
  obtain ⟨CB, hCB⟩ : ∃ C, C = CF * (3 : ℝ) ^ d := ⟨_, rfl⟩
  have hCB0 : 0 < CB := hCB ▸ by positivity
  obtain ⟨K3, hK3⟩ : ∃ K, K = Kr * (3 * Real.sqrt Kc + CB) := ⟨_, rfl⟩
  have hK30 : 0 < K3 := hK3 ▸ by positivity
  refine ⟨K3, hK30, fun R hR x n a ha σ hσ s hs hs4 g hg hfin u hu hE ↦ ?_⟩
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  have hs1 : s ≤ 1 := by linarith
  have hn2 : n - 2 ≤ (originCube d n).scale := by
    change n - 2 ≤ n
    omega
  have hQ : originCube d (n - 2) ∈ descendantsAtScale (originCube d n) (n - 2) := by
    rw [descendantsAtScale_eq_descendantsAtDepth (originCube d n) hn2,
      show ((originCube d n).scale - (n - 2)).toNat = 2 by
        change (n - (n - 2)).toNat = 2
        omega]
    exact_mod_cast originCube_mem_descendantsAtDepth d n 2
  have hsub : openCubeSet (originCube d (n - 2)) ⊆ openCubeSet (originCube d n) :=
    openCubeSet_subset_of_mem_descendantsAtScale hn2 hQ
  have hcQ : (F.coeffOn (originCube d (n - 2))).toCoeffField
      =ᵐ[volume.restrict (openCubeSet (originCube d (n - 2)))] rigidPull R x a :=
    hF.coeffOn_aeeq (show n - 2 ≤ n by omega) hQ
  have herr := error_central_le F n (σ • (1 : Mat d)) hs hs4
    (show originCube d (n - 2) ∈ descendantsAtScale (originCube d n)
      ((originCube d n).scale - (2 : ℕ)) from hQ)
  rw [← homogError_eq hF] at herr
  obtain ⟨E, hEdef⟩ : ∃ E, E = homogError (s / 8) .infinity (.finite 2) R x n a σ := ⟨_, rfl⟩
  rw [← hEdef] at hE herr ⊢
  obtain ⟨hE0, hEsub⟩ := herr
  have hE1 : E ≤ 1 := hE.trans (pow_le_one₀ hs.le hs1)
  obtain ⟨uQ, huQ⟩ : ∃ v, v = (H1Function.rigidPull hR x n u).restrict
      (isOpen_openCubeSet (originCube d (n - 2))) hsub := ⟨_, rfl⟩
  have huQfun : ∀ y, uQ.toFun y = u.toFun (matVecMul R (y + x)) := fun y ↦ by
    rw [huQ]
    exact H1Function.rigidPull_toFun hR x n u y
  have huQgrad : ∀ y, uQ.grad y = rigidPullVec R x u.grad y := fun y ↦ by
    rw [huQ]
    exact H1Function.rigidPull_grad hR x n u y
  have hg'Q : MemVectorL2 (openCubeSet (originCube d (n - 2))) (rigidPullVec R x g) :=
    (memVectorL2_rigidPullVec hR hg).mono_measure (Measure.restrict_mono hsub le_rfl)
  obtain ⟨gc, hgc⟩ : ∃ h : Vec d → Vec d, h = fun y ↦ -rigidPullVec R x g y := ⟨_, rfl⟩
  have hgcQ : MemVectorL2 (openCubeSet (originCube d (n - 2))) gc := hgc ▸ hg'Q.neg
  have hfrn : fracSeminorm s (openCubeSet (originCube d n)) (rigidPullVec R x g) =
      fracSeminorm s (rotCube R x n) g := by
    have h := fracSeminorm_rigidPullVec hR s x 0 n g
    rwa [add_zero, cube_zero_eq] at h
  have hfrQ : fracSeminorm s (openCubeSet (originCube d (n - 2))) gc ≤
      ENNReal.ofReal ((3 : ℝ) ^ d) * fracSeminorm s (rotCube R x n) g := by
    rw [hgc, fracSeminorm_neg, ← hfrn]
    exact fracSeminorm_central_le s n _ hsub
  have hfrQtop : fracSeminorm s (openCubeSet (originCube d (n - 2))) gc ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hfrQ
  obtain ⟨hreg, hsemi⟩ := HF (n - 2) s hs (by linarith) gc hgcQ hfrQtop
  obtain ⟨H0, hH0⟩ : ∃ H, H = (fracSeminorm s (rotCube R x n) g).toReal := ⟨_, rfl⟩
  have hH00 : 0 ≤ H0 := hH0 ▸ ENNReal.toReal_nonneg
  rw [← hH0]
  obtain ⟨Hn, hHn⟩ : ∃ H, H = (3 : ℝ) ^ (s * n) * H0 := ⟨_, rfl⟩
  have hHn0 : 0 ≤ Hn := hHn ▸ mul_nonneg (Real.rpow_nonneg three_pos.le _) hH00
  rw [← hHn]
  have hB : scaleNormalizedPositiveBesovVectorSeminormTwo (originCube d (n - 2)) s gc ≤
      CB * Hn := by
    have h3 : (3 : ℝ) ^ (s * ((n - 2 : ℤ) : ℝ)) ≤ (3 : ℝ) ^ (s * n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_left (by push_cast; linarith) hs.le)
    have hfr : (fracSeminorm s (openCubeSet (originCube d (n - 2))) gc).toReal ≤
        (3 : ℝ) ^ d * H0 := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hfrQ
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← hH0] at h
    refine hsemi.trans ((mul_le_mul (mul_le_mul_of_nonneg_left h3 hCF.le) hfr
      ENNReal.toReal_nonneg (mul_nonneg hCF.le (Real.rpow_nonneg three_pos.le _))).trans_eq ?_)
    rw [hCB, hHn]
    ring
  have huQ' : IsDivFormWeakSolutionOn (F.coeffOn (originCube d (n - 2))).toCoeffField
      (openCubeSet (originCube d (n - 2))) uQ (rigidPullVec R x g) := by
    have h := isDivFormWeakSolutionOn_restrict (isOpen_openCubeSet (originCube d (n - 2))) hsub
      (isDivFormWeakSolutionOn_rigidPull hR hu)
    rw [← huQ] at h
    intro φ
    refine Eq.trans (integral_congr_ae ?_) (h φ)
    filter_upwards [hcQ] with y hy
    rw [hy]
  have huCG : Ch03.IsForcedEquation (originCube d (n - 2)) F uQ gc :=
    hgc ▸ isForcedEquation_neg_of_isDivFormWeakSolutionOn huQ'
  obtain ⟨v, hvharm, hv⟩ := Hr (originCube d (n - 2)) F σ hσ s hs hs4 uQ gc huCG hgcQ hreg
    (3 * E) (by
      refine le_trans hEsub (le_of_eq ?_)
      rfl) (by linarith)
  refine ⟨v, hvharm, fun c ↦ ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, M = normalizedL2On (rotCube R x n) (fun y ↦ u.toFun y - c) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ normalizedL2On_nonneg _ _
  rw [← hM]
  obtain ⟨En, hEn⟩ : ∃ E, E = h1EnergyNormOnCube (originCube d (n - 2)) F uQ := ⟨_, rfl⟩
  rw [← hEn] at hv
  have hEnc : En ≤ Real.sqrt (volumeAverage (rotCube R x (n - 2))
      (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y)))) := by
    rw [hEn]
    refine le_of_eq (congrArg Real.sqrt ?_)
    rw [← volumeAverage_energy_rigidPull hR x (n - 2) a u.grad]
    unfold localizedCoeffEnergyValue normalizedSetAverage volumeAverage
    refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [hcQ] with y hy
    change vecDot (uQ.grad y) (matVecMul (symmPart
      ((F.coeffOn (originCube d (n - 2))).toCoeffField y)) (uQ.grad y)) = _
    rw [vecDot_matVecMul_symmPart, hy, huQgrad]
  have hEnM : En ≤ Real.sqrt Kc * (Real.sqrt σ * ((3 : ℝ) ^ (-n) * M) +
      s ^ (-(11 / 2) : ℝ) * (Real.sqrt σ)⁻¹ * Hn) := by
    have : IsFiniteMeasure (volumeMeasureOn (rotCube R x n)) :=
      isFiniteMeasure_restrict.2 (rotCube_isDomain hR x n).2.1.measure_lt_top.ne
    obtain ⟨uc, hucfun, hucgrad⟩ : ∃ w : H1Function (rotCube R x n),
        w.toFun = (fun y ↦ u.toFun y - c) ∧ w.grad = u.grad :=
      ⟨u.addConst (-c), funext fun y ↦ (sub_eq_add_neg (u.toFun y) c).symm,
        funext fun y ↦ H1Function.grad_addConst u (-c) y⟩
    have huc' : IsDivFormWeakSolutionOn a (rotCube R x n) uc g := fun φ ↦ by
      rw [hucgrad]
      exact hu φ
    have h := Hc R hR x n a ha σ hσ s hs hs4 g hg hfin uc huc' (hEdef ▸ hE1)
    rw [hucgrad, hucfun, ← hM, ← hH0, ← hHn] at h
    refine hEnc.trans ?_
    have hX : 0 ≤ Real.sqrt σ * ((3 : ℝ) ^ (-n) * M) :=
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (zpow_nonneg three_pos.le _) hM0)
    have hY : 0 ≤ s ^ (-(11 / 2) : ℝ) * (Real.sqrt σ)⁻¹ * Hn :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (inv_nonneg.2 (Real.sqrt_nonneg _))) hHn0
    rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg hX hY)), mul_pow,
      Real.sq_sqrt hKc.le]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hKc.le)
    have hXsq : (Real.sqrt σ * ((3 : ℝ) ^ (-n) * M)) ^ 2 = σ * ((3 : ℝ) ^ (-n) * M) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hσ.le]
    have hYsq : (s ^ (-(11 / 2) : ℝ) * (Real.sqrt σ)⁻¹ * Hn) ^ 2 =
        s ^ (-11 : ℝ) * σ⁻¹ * Hn ^ 2 := by
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hσ.le, ← Real.rpow_mul_natCast hs.le]
      norm_num
    rw [← hXsq, ← hYsq]
    nlinarith only [mul_nonneg hX hY]
  have hfun : (fun y ↦ u.toFun (matVecMul R (y + x)) - v.toFun y) =
      fun y ↦ uQ.toFun y - v.toFun y := funext fun y ↦ by rw [huQfun]
  rw [hfun]
  obtain ⟨L, hL⟩ : ∃ L, L = normalizedL2On (openCubeSet (originCube d (n - 2)))
      (fun y ↦ uQ.toFun y - v.toFun y) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ normalizedL2On_nonneg _ _
  rw [← hL] at hv ⊢
  have hw1 : cubeBesovScaleWeight (1 : ℝ) (originCube d (n - 2)) = 9 * (3 : ℝ) ^ (-n) := by
    rw [cubeBesovScaleWeight, cubeScaleFactor,
      show (originCube d (n - 2)).scale = n - 2 from rfl, Real.rpow_neg_one,
      zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_neg, inv_div]
    norm_num
    ring
  rw [hw1] at hv
  obtain ⟨B, hBdef⟩ : ∃ B, B = scaleNormalizedPositiveBesovVectorSeminormTwo
      (originCube d (n - 2)) s gc := ⟨_, rfl⟩
  rw [← hBdef] at hv hB
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (3 : ℝ) ^ (-n) := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := hT ▸ zpow_nonneg three_pos.le _
  rw [← hT] at hv hEnM ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = s ^ (-4 : ℝ) * E * (T * M) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = s ^ (-6 : ℝ) * σ⁻¹ * Hn := ⟨_, rfl⟩
  have hs4n : 0 ≤ s ^ (-4 : ℝ) := Real.rpow_nonneg hs.le _
  have hs6n : 0 ≤ s ^ (-6 : ℝ) := Real.rpow_nonneg hs.le _
  have hW0 : 0 ≤ W := hW ▸ mul_nonneg (mul_nonneg hs4n hE0) (mul_nonneg hT0 hM0)
  have hZ0 : 0 ≤ Z := hZ ▸ mul_nonneg (mul_nonneg hs6n (inv_nonneg.2 hσ.le)) hHn0
  have hσZ : σ * Z = s ^ (-6 : ℝ) * Hn := by
    rw [hZ]
    field_simp
  rw [show s ^ (-6 : ℝ) * σ⁻¹ * Hn = Z from hZ.symm, show s ^ (-4 : ℝ) * E * (T * M) = W from
    hW.symm]
  have h3E : 0 ≤ Real.sqrt σ * (3 * E) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hE0)
  have hen : s ^ (-4 : ℝ) * (Real.sqrt σ * (3 * E) * En) ≤
      3 * Real.sqrt Kc * (σ * W + σ * Z) := by
    have h2 : s ^ (-4 : ℝ) * (Real.sqrt σ * (3 * E) * (Real.sqrt Kc *
          (Real.sqrt σ * (T * M) + s ^ (-(11 / 2) : ℝ) * (Real.sqrt σ)⁻¹ * Hn))) =
        3 * Real.sqrt Kc * (σ * W + (s ^ (-4 : ℝ) * E * s ^ (-(11 / 2) : ℝ)) * Hn) := by
      have hsq0 : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
      have hsq : Real.sqrt σ * Real.sqrt σ = σ := Real.mul_self_sqrt hσ.le
      have hcancel : Real.sqrt σ * (Real.sqrt σ)⁻¹ = 1 := mul_inv_cancel₀ hsq0
      rw [hW]
      linear_combination (3 * Real.sqrt Kc * (s ^ (-4 : ℝ) * E * (T * M))) * hsq +
        (3 * Real.sqrt Kc * (s ^ (-4 : ℝ) * E * s ^ (-(11 / 2) : ℝ) * Hn)) * hcancel
    have h3 : s ^ (-4 : ℝ) * E * s ^ (-(11 / 2) : ℝ) ≤ s ^ (-6 : ℝ) := by
      have h4 : s ^ (-4 : ℝ) * E ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left hE hs4n).trans_eq ?_
        rw [Real.rpow_neg hs.le, show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
        exact inv_mul_cancel₀ (pow_ne_zero _ hs.ne')
      refine (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hs.le _)).trans ?_
      rw [one_mul]
      exact Real.rpow_le_rpow_of_exponent_ge hs hs1 (by norm_num)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEnM h3E) hs4n).trans
      (h2.le.trans (mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))))
    rw [hσZ]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h3 hHn0)
  have hsB : s ^ (-6 : ℝ) * B ≤ CB * (σ * Z) := by
    rw [hσZ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hB hs6n
  have hfinal : σ * (T * L) ≤ σ * (K3 * (W + Z)) := by
    have hstep : σ * (T * L) ≤ σ * (9 * T * L) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left hT0 (by norm_num)) hL0) hσ.le
    refine hstep.trans (hv.trans ((mul_le_mul_of_nonneg_left (add_le_add hen hsB) hKr.le).trans ?_))
    have hx : 0 ≤ Kr * CB * (σ * W) :=
      mul_nonneg (mul_nonneg hKr.le hCB0.le) (mul_nonneg hσ.le hW0)
    rw [hK3]
    linear_combination hx
  exact le_of_mul_le_mul_left hfinal hσ

end AnomalousScaling
