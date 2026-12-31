module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Seminorms
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.Section4.Support.NormalizedL2
import AnomalousScaling.Prelim.Shared.Ellipticity
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.FaceTools
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Compare.Pairing
import AnomalousScaling.Prelim.HomogDet.Caccioppoli
import AnomalousScaling.Prelim.HomogDet.CompareLaplacian
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Prelim.HomogDet2.FracFromGrad
import AnomalousScaling.Prelim.HomogDet2.ZeroTrace
import AnomalousScaling.Prelim.HomogJ.Flux
import AnomalousScaling.Prelim.Pullback.Solution

/-!
# The estimates on one cube of a chain

The inputs of AZ Lemma `l.loc.chain` (`sections/12-local-stability.tex:208-224`) on one cube
`y + □_l`, for a bounded field `a` with positive symmetric part and `e = ℰ_{1/32}(y+□_l; a, σ)`:
the two inequalities of part (a), the Dirichlet problem with the forcing, and the comparison of a
solution without forcing with a harmonic function. The cube is written `rotCube 1 y l`, the form
of the estimates of ABK26 in `AnomalousScaling.Prelim`. The energy `‖s^{1/2}∇u‖²` is the average of
`∇u · a∇u`.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (vecNorm)
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn IsWeaklyHarmonicOn normalizedL2On)
open scoped ENNReal

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

private theorem chain_ellipticity [NeZero d] {y : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube 1 y l) a) {σ τ q : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (h : q = 2 ∧ 1 / 32 ≤ τ ∨ q = 1 ∧ 2 * (1 / 32) ≤ τ) :
    0 < lowerEllipticity τ (.finite q) 1 y l a ∧ 0 ≤ upperEllipticity τ (.finite q) 1 y l a ∧
      upperEllipticity τ (.finite q) 1 y l a ≤
        4 * (1 + homogErrorS (1 / 32) 1 y l a σ) ^ 2 * σ ∧
      (lowerEllipticity τ (.finite q) 1 y l a)⁻¹ ≤
        4 * (1 + homogErrorS (1 / 32) 1 y l a σ) ^ 2 * σ⁻¹ ∧
      lowerEllipticity τ (.finite q) 1 y l a ^ (-(1 / 2) : ℝ) ≤
        2 * (1 + homogErrorS (1 / 32) 1 y l a σ) * (Real.sqrt σ)⁻¹ := by
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull (one_mem _) ha
  have hq : (Homogenization.Book.Ch02.MultiscaleExponent.finite q).IsAdmissible := by
    rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;>
      norm_num [Homogenization.Book.Ch02.MultiscaleExponent.IsAdmissible]
  have hlam : 0 < lowerEllipticity τ (.finite q) 1 y l a := by
    rw [lowerEllipticity_eq hF]
    exact Homogenization.Book.Ch02.lambdaSq_pos _ _ hτ hq
  have hLam : 0 ≤ upperEllipticity τ (.finite q) 1 y l a := by
    rw [upperEllipticity_eq hF]
    exact Homogenization.Book.Ch02.LambdaSq_nonneg _ _ hτ hq
  have hsum := ellipticity_le_of_homogErrorS (r := 1 / 32) (by norm_num) hσ h 1 y l a
  have h1 := mul_nonneg (inv_nonneg.2 hσ.le) hLam
  have h2 := mul_nonneg hσ.le (inv_nonneg.2 hlam.le)
  have hinv : (lowerEllipticity τ (.finite q) 1 y l a)⁻¹ ≤
      4 * (1 + homogErrorS (1 / 32) 1 y l a σ) ^ 2 * σ⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀' hσ]
    linarith only [hsum, h1]
  refine ⟨hlam, hLam, ?_, hinv, ?_⟩
  · rw [← div_le_iff₀ hσ, div_eq_inv_mul]
    linarith only [hsum, h2]
  have he : 0 ≤ homogErrorS (1 / 32) 1 y l a σ := homogErrorS_nonneg (by norm_num) ..
  rw [Real.rpow_neg hlam.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
  refine (Real.sqrt_le_sqrt hinv).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, show ∀ t : ℝ, 4 * t ^ 2 = (2 * t) ^ 2 from
    fun t ↦ by ring, Real.sqrt_sq (by linarith only [he])]

/-- ABK26 (2.79) at the index `1/8`:
`3^{-l/8} [∇u]_{B^{-1/8}_{2,2}} ≤ C (1+e)² (σ^{-1/2} ‖s^{1/2}∇u‖ + σ^{-1} 3^{l/8} 𝔥_{1/8}(g))`. -/
private theorem chain_poincare (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (l : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (rotCube 1 y l) a → ∀ σ : ℝ, 0 < σ → ∀ g : Vec d → Vec d,
      MemVectorL2 (rotCube 1 y l) g → fracSeminorm (1 / 8) (rotCube 1 y l) g ≠ ∞ →
      ∀ u : H1Function (rotCube 1 y l), IsDivFormWeakSolutionOn a (rotCube 1 y l) u g →
        besovNegSeminorm (1 / 8) 1 y l u.grad ≤ ENNReal.ofReal ((3 : ℝ) ^ ((1 / 8 : ℝ) * l) *
          (C * (1 + homogErrorS (1 / 32) 1 y l a σ) ^ 2 *
            ((Real.sqrt σ)⁻¹ * Real.sqrt (volumeAverage (rotCube 1 y l)
                fun x ↦ vecDot (u.grad x) (matVecMul (a x) (u.grad x))) +
              σ⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * l) *
                (fracSeminorm (1 / 8) (rotCube 1 y l) g).toReal)))) := by
  obtain ⟨C, hC, H⟩ := exists_coarsePoincare_forced_rotCube d
  set A : ℝ := C * (1 / 8 : ℝ) ^ (-(3 / 2) : ℝ) * 2 with hA
  set B : ℝ := C * (1 / 8 : ℝ) ^ (-3 : ℝ) * 4 with hB
  have hA0 : 0 < A := mul_pos (mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)) two_pos
  have hB0 : 0 < B := mul_pos (mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _)) four_pos
  refine ⟨A + B, add_pos hA0 hB0, fun y l a ha σ hσ g hg hfin u hu ↦ ?_⟩
  refine (H 1 (one_mem _) y l a ha (1 / 8) (by norm_num) (by norm_num) g hg hfin u hu).1.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg three_pos.le _)))
  obtain ⟨hlam, -, -, hinv, hsqrt⟩ := chain_ellipticity ha (τ := 1 / 8 / 2) (q := 2) hσ
    (by norm_num) (.inl ⟨rfl, by norm_num⟩)
  set e := homogErrorS (1 / 32) 1 y l a σ with he
  have he0 : 0 ≤ e := homogErrorS_nonneg (by norm_num) ..
  set lam := lowerEllipticity (1 / 8 / 2) (.finite 2) 1 y l a
  set E := Real.sqrt (volumeAverage (rotCube 1 y l)
    fun x ↦ vecDot (u.grad x) (matVecMul (a x) (u.grad x)))
  set G := (3 : ℝ) ^ ((1 / 8 : ℝ) * l) * (fracSeminorm (1 / 8) (rotCube 1 y l) g).toReal
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hG : 0 ≤ G := mul_nonneg (Real.rpow_nonneg three_pos.le _) ENNReal.toReal_nonneg
  have h1 : C * (1 / 8 : ℝ) ^ (-(3 / 2) : ℝ) * lam ^ (-(1 / 2) : ℝ) * E ≤
      A * (1 + e) ^ 2 * ((Real.sqrt σ)⁻¹ * E) := by
    have hle : 1 + e ≤ (1 + e) ^ 2 := le_self_pow₀ (by linarith only [he0]) two_ne_zero
    calc _ ≤ C * (1 / 8 : ℝ) ^ (-(3 / 2) : ℝ) * (2 * (1 + e) ^ 2 * (Real.sqrt σ)⁻¹) * E := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsqrt.trans ?_)
            (mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _))) hE
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle zero_le_two)
            (inv_nonneg.2 (Real.sqrt_nonneg _))
      _ = _ := by rw [hA]; ring
  have h2 : C * (1 / 8 : ℝ) ^ (-3 : ℝ) * lam⁻¹ * G ≤ B * (1 + e) ^ 2 * (σ⁻¹ * G) := by
    calc _ ≤ C * (1 / 8 : ℝ) ^ (-3 : ℝ) * (4 * (1 + e) ^ 2 * σ⁻¹) * G :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv
            (mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _))) hG
      _ = _ := by rw [hB]; ring
  have h3 : 0 ≤ (Real.sqrt σ)⁻¹ * E := mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) hE
  have h4 : 0 ≤ σ⁻¹ * G := mul_nonneg (inv_nonneg.2 hσ.le) hG
  refine (add_le_add h1 h2).trans ?_
  nlinarith only [mul_nonneg (mul_nonneg hA0.le (sq_nonneg (1 + e))) h4,
    mul_nonneg (mul_nonneg hB0.le (sq_nonneg (1 + e))) h3]

/-- The first inequality of `l.loc.chain`(a) (`12:202`). The scalar `𝔥_{1/8}(u)` is `fracSeminorm`
of the field `u e₀`. -/
theorem exists_chain_oscillation_le_energy (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (l : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (rotCube 1 y l) a → ∀ σ : ℝ, 0 < σ → ∀ g : Vec d → Vec d,
      MemVectorL2 (rotCube 1 y l) g → fracSeminorm (1 / 8) (rotCube 1 y l) g ≠ ∞ →
      ∀ u : H1Function (rotCube 1 y l), IsDivFormWeakSolutionOn a (rotCube 1 y l) u g →
        ENNReal.ofReal (cubeOscillation (rotCube 1 y l) l u.toFun) +
            ENNReal.ofReal ((3 : ℝ) ^ (-(7 / 8 : ℝ) * l)) *
              fracSeminorm (1 / 8) (rotCube 1 y l) (fun x ↦ Pi.single 0 (u.toFun x)) ≤
          ENNReal.ofReal (C * (1 + homogErrorS (1 / 32) 1 y l a σ) ^ 2 *
            ((Real.sqrt σ)⁻¹ * Real.sqrt (volumeAverage (rotCube 1 y l)
                fun x ↦ vecDot (u.grad x) (matVecMul (a x) (u.grad x))) +
              σ⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * l) *
                (fracSeminorm (1 / 8) (rotCube 1 y l) g).toReal))) := by
  obtain ⟨CP, hCP, HP⟩ := chain_poincare d
  obtain ⟨CM, hCM, HM⟩ := exists_cubeOscillation_le_besovNegSeminorm d
  obtain ⟨CF, hCF, HF⟩ := exists_fracSeminorm_le_besovNegSeminorm_grad d
    (t := 1 / 8) (σ := 7 / 8) (by norm_num) (by norm_num) (by norm_num)
  set K : ℝ := CM * (7 / 8 : ℝ)⁻¹ + CF with hK
  have hK0 : 0 < K := add_pos (mul_pos hCM (by norm_num)) hCF
  refine ⟨K * CP, mul_pos hK0 hCP, fun y l a ha σ hσ g hg hfin u hu ↦ ?_⟩
  have hB := HP y l a ha σ hσ g hg hfin u hu
  set X := (Real.sqrt σ)⁻¹ * Real.sqrt (volumeAverage (rotCube 1 y l)
      fun x ↦ vecDot (u.grad x) (matVecMul (a x) (u.grad x))) +
    σ⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * l) * (fracSeminorm (1 / 8) (rotCube 1 y l) g).toReal) with hX
  set P := CP * (1 + homogErrorS (1 / 32) 1 y l a σ) ^ 2 with hP
  have h1 := HM 1 (one_mem _) y l (7 / 8) (by norm_num) (by norm_num) u
  have h2 := HF 1 (one_mem _) y l u
  rw [show (1 : ℝ) - 7 / 8 = 1 / 8 by norm_num] at h1 h2
  rw [show (7 / 8 : ℝ) - 1 = -(1 / 8) by norm_num] at h1
  have h3 : (3 : ℝ) ^ (-(7 / 8 : ℝ) * l) * (CF * (3 : ℝ) ^ ((7 / 8 - 1 / 8 : ℝ) * l)) =
      CF * (3 : ℝ) ^ (-(1 / 8 : ℝ) * l) := by
    rw [mul_left_comm, ← Real.rpow_add three_pos]
    congr 2
    ring
  have h4 := mul_le_mul_right h2 (ENNReal.ofReal ((3 : ℝ) ^ (-(7 / 8 : ℝ) * l)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg three_pos.le _), h3] at h4
  refine (add_le_add h1 h4).trans ?_
  rw [← add_mul, ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hCM.le (by norm_num))
    (Real.rpow_nonneg three_pos.le _)) (mul_nonneg hCF.le (Real.rpow_nonneg three_pos.le _)),
    ← add_mul, ← hK]
  refine (mul_le_mul_right hB _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hK0.le (Real.rpow_nonneg three_pos.le _))]
  have h5 : (3 : ℝ) ^ (-(1 / 8 : ℝ) * l) * (3 : ℝ) ^ ((1 / 8 : ℝ) * l) = 1 := by
    rw [← Real.rpow_add three_pos, neg_mul, neg_add_cancel, Real.rpow_zero]
  congr 1
  linear_combination (K * (P * X)) * h5

/-- The second inequality of `l.loc.chain`(a) (`12:203`), the interior Caccioppoli inequality
ABK26 (2.91) with the indices `(1/2, 1/16)`. -/
theorem exists_chain_energy_le_oscillation (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (l : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (rotCube 1 y l) a → ∀ σ : ℝ, 0 < σ → ∀ g : Vec d → Vec d,
      MemVectorL2 (rotCube 1 y l) g → fracSeminorm (1 / 8) (rotCube 1 y l) g ≠ ∞ →
      ∀ u : H1Function (rotCube 1 y l), IsDivFormWeakSolutionOn a (rotCube 1 y l) u g →
        Real.sqrt (volumeAverage (cube y (l - 2))
            fun x ↦ vecDot (u.grad x) (matVecMul (a x) (u.grad x))) ≤
          C * (1 + homogErrorS (1 / 32) 1 y l a σ) ^ 6 * Real.sqrt σ *
            (cubeOscillation (rotCube 1 y l) l u.toFun +
              σ⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * l) *
                (fracSeminorm (1 / 8) (rotCube 1 y l) g).toReal)) := by
  obtain ⟨C₁, hC₁, Hc⟩ := exists_caccioppoli_forced_rotCube d
  set A : ℝ := (C₁ / (1 - 1 / 2 - 1 / 16)) ^
    (2 + 4 * (1 / 2) / (1 - 1 / 2 - 1 / 16) : ℝ) with hA
  set K : ℝ := (1 - 1 / 8)⁻¹ * (1 / 16 : ℝ) ^ (-11 : ℝ) with hK
  have hA0 : 0 < A := Real.rpow_pos_of_pos (div_pos hC₁ (by norm_num)) _
  have hK0 : 0 < K := mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨Real.sqrt (A * 4 ^ 6 * (1 + K)), Real.sqrt_pos.2 (by positivity),
    fun y l a ha σ hσ g hg hfin ↦ ?_⟩
  set V := rotCube (1 : Mat d) y l with hV
  intro u hu
  have : IsFiniteMeasure (volumeMeasureOn V) :=
    isFiniteMeasure_restrict.2 (rotCube_isDomain (one_mem _) y l).2.1.measure_lt_top.ne
  set e := homogErrorS (1 / 32) 1 y l a σ with he
  have he0 : 0 ≤ e := homogErrorS_nonneg (by norm_num) ..
  set M := cubeOscillation V l u.toFun with hM
  have hM0 : 0 ≤ M := mul_nonneg (zpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  set G := (3 : ℝ) ^ ((1 / 8 : ℝ) * l) * (fracSeminorm (1 / 8) V g).toReal with hG
  have hG0 : 0 ≤ G := mul_nonneg (Real.rpow_nonneg three_pos.le _) ENNReal.toReal_nonneg
  -- the interior patch
  have hinter : V ∩ rotCube 1 (y + 0) (l - 2) = cube y (l - 2) := by
    rw [add_zero, hV, compare_rotCube_one, compare_rotCube_one]
    exact Set.inter_eq_right.2 (compare_cube_mono y (by lia))
  set u' := u.addConst (-volumeAverage V u.toFun) with hu'
  have hgrad : u'.grad = u.grad := funext fun p ↦ H1Function.grad_addConst _ _ p
  have hsol : IsDivFormWeakSolutionOn a V u' g := fun φ ↦ by
    rw [hgrad]
    exact hu φ
  have htr := localizedZeroTraceFunctionOn_rotCube (one_mem _) y (z := 0) (l := l)
    (compare_cube_mono (0 : Vec d) (by lia : l - 1 ≤ l)) u'
  have h18 : (2 * (1 / 16) : ℝ) = 1 / 8 := by norm_num
  have h0 : (0 : Vec d) ∈ openCubeSet (originCube d l) := by
    refine compare_mem_originCube.2 fun i ↦ ?_
    rw [Pi.zero_apply, abs_zero]
    exact div_pos (zpow_pos three_pos _) two_pos
  have h := Hc 1 (one_mem _) y l a ha (1 / 2) (1 / 16) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) g hg (by rw [h18]; exact hfin) 0 h0 u' hsol htr
  rw [hinter, hgrad, h18, ← hG, ← hA,
    show (1 - 1 / 16 : ℝ) / (1 - 1 / 2 - 1 / 16) = 15 / 7 by norm_num] at h
  have hsq : (3 : ℝ) ^ (-2 * (l : ℝ)) * volumeAverage V (fun p ↦ u'.toFun p ^ 2) = M ^ 2 := by
    have h0 : 0 ≤ volumeAverage V fun p ↦ (u.toFun p - volumeAverage V u.toFun) ^ 2 :=
      mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _)
    have h1 : (fun p ↦ u'.toFun p ^ 2) =
        fun p ↦ (u.toFun p - volumeAverage V u.toFun) ^ 2 := funext fun p ↦ by
      rw [sub_eq_add_neg]
      rfl
    have h2 : (3 : ℝ) ^ (-2 * (l : ℝ)) = ((3 : ℝ) ^ (-l)) ^ 2 := by
      rw [← Real.rpow_intCast, ← Real.rpow_mul_natCast three_pos.le]
      push_cast
      ring_nf
    rw [h1, h2, hM, cubeOscillation, normalizedL2On, mul_pow, Real.sq_sqrt h0]
  obtain ⟨hlam, -, -, hinv, -⟩ := chain_ellipticity ha (τ := 1 / 16) (q := 1) hσ (by norm_num)
    (.inr ⟨rfl, by norm_num⟩)
  obtain ⟨-, hLam, hup, -, -⟩ := chain_ellipticity ha (τ := 1 / 2) (q := 1) hσ (by norm_num)
    (.inr ⟨rfl, by norm_num⟩)
  rw [← he] at hinv hup
  set lam := lowerEllipticity (1 / 16) (.finite 1) 1 y l a
  set Lam := upperEllipticity (1 / 2) (.finite 1) 1 y l a
  set P : ℝ := 4 * (1 + e) ^ 2 with hPdef
  have hP : 1 ≤ P := by
    rw [hPdef]
    nlinarith only [he0]
  have hP0 : 0 < P := one_pos.trans_le hP
  set r := Lam / lam with hr
  have hr0 : 0 ≤ r := div_nonneg hLam hlam.le
  have hrP : r ≤ P ^ 2 := by
    refine (mul_le_mul hup hinv (inv_nonneg.2 hlam.le) (by positivity)).trans_eq ?_
    field_simp
  have hrpow : ∀ β : ℝ, 0 ≤ β → r ^ β ≤ P ^ (2 * β) := fun β hβ ↦ by
    refine (Real.rpow_le_rpow hr0 hrP hβ).trans_eq ?_
    rw [Real.rpow_mul hP0.le, Real.rpow_two]
  have h6 : ∀ β : ℝ, β ≤ 6 → P ^ β ≤ P ^ 6 := fun β hβ ↦ by
    rw [← Real.rpow_natCast P 6]
    exact Real.rpow_le_rpow_of_exponent_le hP (by exact_mod_cast hβ)
  have hX : r ^ (15 / 7 : ℝ) * lam ≤ P ^ 6 * σ := by
    have h1 : r ^ (15 / 7 : ℝ) * lam = r ^ (8 / 7 : ℝ) * Lam := by
      rw [show (15 / 7 : ℝ) = 8 / 7 + 1 by norm_num, Real.rpow_add_of_nonneg hr0 (by norm_num)
        zero_le_one, Real.rpow_one, mul_assoc, hr, div_mul_cancel₀ _ hlam.ne']
    rw [h1]
    refine (mul_le_mul (hrpow _ (by norm_num)) hup hLam (Real.rpow_nonneg hP0.le _)).trans ?_
    rw [← mul_assoc, ← Real.rpow_add_one hP0.ne']
    exact mul_le_mul_of_nonneg_right (h6 _ (by norm_num)) hσ.le
  have hY : r ^ (15 / 7 : ℝ) * lam⁻¹ ≤ P ^ 6 * σ⁻¹ := by
    refine (mul_le_mul (hrpow _ (by norm_num)) hinv (inv_nonneg.2 hlam.le)
      (Real.rpow_nonneg hP0.le _)).trans ?_
    rw [← mul_assoc, ← Real.rpow_add_one hP0.ne']
    exact mul_le_mul_of_nonneg_right (h6 _ (by norm_num)) (inv_nonneg.2 hσ.le)
  have hE : volumeAverage (cube y (l - 2))
        (fun x ↦ vecDot (u.grad x) (matVecMul (a x) (u.grad x))) ≤
      A * 4 ^ 6 * (1 + K) * ((1 + e) ^ 6) ^ 2 * σ * (M + σ⁻¹ * G) ^ 2 := by
    refine h.trans ?_
    have hrw : A * r ^ (15 / 7 : ℝ) * (lam * (3 : ℝ) ^ (-2 * (l : ℝ)) *
          volumeAverage V (fun p ↦ u'.toFun p ^ 2) +
          (1 - 1 / 8)⁻¹ * (1 / 16 : ℝ) ^ (-11 : ℝ) * lam⁻¹ * G ^ 2) =
        A * ((r ^ (15 / 7 : ℝ) * lam) * M ^ 2 + K * ((r ^ (15 / 7 : ℝ) * lam⁻¹) * G ^ 2)) := by
      rw [← hsq, hK]
      ring
    refine le_of_eq_of_le hrw ?_
    have hG2 : σ⁻¹ * G ^ 2 = σ * (σ⁻¹ * G) ^ 2 := by
      field_simp
    have h1 := mul_le_mul_of_nonneg_right hX (sq_nonneg M)
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY (sq_nonneg G)) hK0.le
    rw [mul_assoc (P ^ 6) σ⁻¹, hG2] at h2
    refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hA0.le).trans ?_
    set H := σ⁻¹ * G
    have hH : 0 ≤ H := mul_nonneg (inv_nonneg.2 hσ.le) hG0
    have h3 : M ^ 2 + K * H ^ 2 ≤ (1 + K) * (M + H) ^ 2 := by
      nlinarith only [mul_nonneg hM0 hH, mul_nonneg hK0.le (mul_nonneg hM0 hH),
        mul_nonneg hK0.le (sq_nonneg M), sq_nonneg H]
    have h4 : (0 : ℝ) ≤ A * (P ^ 6 * σ) := by positivity
    refine le_of_eq_of_le (show _ = A * (P ^ 6 * σ) * (M ^ 2 + K * H ^ 2) by ring) ?_
    refine (mul_le_mul_of_nonneg_left h3 h4).trans_eq ?_
    rw [hPdef]
    ring
  have hMG : 0 ≤ M + σ⁻¹ * G := add_nonneg hM0 (mul_nonneg (inv_nonneg.2 hσ.le) hG0)
  refine (Real.sqrt_le_sqrt hE).trans_eq ?_
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hMG, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

/-- The Dirichlet problem with the forcing on `y + □_l` (`12:218`): ABK26 (2.82), (C.8) and
(2.79). -/
theorem exists_chain_dirichlet (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (l : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (rotCube 1 y l) a → ∀ σ : ℝ, 0 < σ → ∀ g : Vec d → Vec d,
      MemVectorL2 (rotCube 1 y l) g → fracSeminorm (1 / 8) (rotCube 1 y l) g ≠ ∞ →
      ∃ z : H10Function (rotCube 1 y l),
        IsDivFormWeakSolutionOn a (rotCube 1 y l) z.toH1Function g ∧
        Real.sqrt (volumeAverage (rotCube 1 y l) fun x ↦
            vecDot (z.toH1Function.grad x) (matVecMul (a x) (z.toH1Function.grad x))) ≤
          C * (1 + homogErrorS (1 / 32) 1 y l a σ) * Real.sqrt σ *
            (σ⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * l) *
              (fracSeminorm (1 / 8) (rotCube 1 y l) g).toReal)) ∧
        (3 : ℝ) ^ (-l) * normalizedL2On (rotCube 1 y l) z.toH1Function.toFun ≤
          C * (1 + homogErrorS (1 / 32) 1 y l a σ) ^ 3 *
            (σ⁻¹ * ((3 : ℝ) ^ ((1 / 8 : ℝ) * l) *
              (fracSeminorm (1 / 8) (rotCube 1 y l) g).toReal)) := by
  obtain ⟨CE, hCE, HE⟩ := exists_energy_forced_rotCube d
  obtain ⟨CP, hCP, HP⟩ := chain_poincare d
  obtain ⟨CZ, hCZ, HZ⟩ := exists_l2_le_besovNegSeminorm_rotCube d
  set K : ℝ := CE * (1 / 8 : ℝ) ^ (-3 : ℝ) * 2 with hK
  have hK0 : 0 < K := mul_pos (mul_pos hCE (Real.rpow_pos_of_pos (by norm_num) _)) two_pos
  refine ⟨K + CZ * CP * (K + 1), by positivity, fun y l a ha σ hσ g hg hfin ↦ ?_⟩
  have hdom := rotCube_isDomain (one_mem (Matrix.orthogonalGroup (Fin d) ℝ)) y l
  have : IsFiniteMeasure (volumeMeasureOn (rotCube (1 : Mat d) y l)) :=
    isFiniteMeasure_restrict.2 hdom.2.1.measure_lt_top.ne
  obtain ⟨z, hz⟩ := compare_exists_dirichlet
    (isOpenBoundedConvexDomain_rotCube (one_mem _) y l) hdom.2.2 ha hg
  set e := homogErrorS (1 / 32) 1 y l a σ with he
  have he0 : 0 ≤ e := homogErrorS_nonneg (by norm_num) ..
  set G := (3 : ℝ) ^ ((1 / 8 : ℝ) * l) *
    (fracSeminorm (1 / 8) (rotCube 1 y l) g).toReal with hG
  have hG0 : 0 ≤ G := mul_nonneg (Real.rpow_nonneg three_pos.le _) ENNReal.toReal_nonneg
  set D := σ⁻¹ * G with hD
  have hD0 : 0 ≤ D := mul_nonneg (inv_nonneg.2 hσ.le) hG0
  set E := Real.sqrt (volumeAverage (rotCube 1 y l) fun x ↦
    vecDot (z.toH1Function.grad x) (matVecMul (a x) (z.toH1Function.grad x))) with hEdef
  -- the energy
  have hzero : fracSeminorm (1 / 8) (rotCube 1 y l)
      (0 : H1Function (rotCube (1 : Mat d) y l)).grad = 0 := by
    simp [fracSeminorm, vecNormSq, vecDot]
  have henergy : E ≤ K * (1 + e) * Real.sqrt σ * D := by
    have h := (HE 1 (one_mem _) y l a ha (1 / 8) (by norm_num) (by norm_num) g hg hfin).1
      z.toH1Function 0 hz (hzero ▸ ENNReal.zero_ne_top)
      ⟨z, .of_forall fun x ↦ by simp⟩
    have havg : vecNorm (volumeAverageVec (rotCube 1 y l)
        (0 : H1Function (rotCube (1 : Mat d) y l)).grad) = 0 := by
      have h0 : volumeAverageVec (rotCube 1 y l)
          (0 : H1Function (rotCube (1 : Mat d) y l)).grad = 0 := by
        funext i
        simp [volumeAverageVec, volumeAverage]
      rw [h0]
      simp [Homogenization.Book.Ch02.vecNorm]
    rw [havg, hzero, ENNReal.toReal_zero, mul_zero, add_zero, mul_zero, add_zero, ← hEdef,
      ← hG] at h
    obtain ⟨-, -, -, -, hsqrt⟩ := chain_ellipticity ha (τ := 1 / 8 / 2) (q := 2) hσ (by norm_num)
      (.inl ⟨rfl, by norm_num⟩)
    rw [← he] at hsqrt
    set lam := lowerEllipticity (1 / 8 / 2) (.finite 2) 1 y l a
    refine h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt
      (mul_nonneg hCE.le (Real.rpow_nonneg (by norm_num) _))) hG0).trans_eq ?_)
    have hs : (Real.sqrt σ)⁻¹ * G = Real.sqrt σ * D := by
      have h1 : Real.sqrt σ * σ⁻¹ = (Real.sqrt σ)⁻¹ := by
        rw [← div_eq_mul_inv, Real.sqrt_div_self]
      rw [hD, ← mul_assoc (Real.sqrt σ), h1]
    rw [hK]
    linear_combination (CE * (1 / 8 : ℝ) ^ (-3 : ℝ) * 2 * (1 + e)) * hs
  refine ⟨z, hz, henergy.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by linarith only [he0]))
      (Real.sqrt_nonneg _)) hD0
  -- the function, by (C.8) and (2.79)
  have h1 := HZ 1 (one_mem _) y l (1 / 8) (by norm_num) (by norm_num) z
  have h2 := HP y l a ha σ hσ g hg hfin z.toH1Function hz
  rw [← he, ← hG, ← hD, ← hEdef] at h2
  have h3 := h1.trans (mul_le_mul_right h2 _)
  rw [← ENNReal.ofReal_mul (mul_nonneg hCZ.le (Real.rpow_nonneg three_pos.le _))] at h3
  have h4 : (3 : ℝ) ^ (-((1 / 8 : ℝ) * l)) * (3 : ℝ) ^ ((1 / 8 : ℝ) * l) = 1 := by
    rw [← Real.rpow_add three_pos, neg_add_cancel, Real.rpow_zero]
  have hX : 0 ≤ (Real.sqrt σ)⁻¹ * E + D :=
    add_nonneg (mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hD0
  rw [show ∀ p X : ℝ, CZ * (3 : ℝ) ^ (-((1 / 8 : ℝ) * l)) * (p * X) =
      CZ * ((3 : ℝ) ^ (-((1 / 8 : ℝ) * l)) * p) * X from fun _ _ ↦ by ring, h4, mul_one,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCZ.le (mul_nonneg (by positivity) hX))] at h3
  have h5 : (Real.sqrt σ)⁻¹ * E + D ≤ (K + 1) * (1 + e) * D := by
    have h6 := mul_le_mul_of_nonneg_left henergy (inv_nonneg.2 (Real.sqrt_nonneg σ))
    have h7 : (Real.sqrt σ)⁻¹ * (K * (1 + e) * Real.sqrt σ * D) = K * (1 + e) * D := by
      have : Real.sqrt σ ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
      field_simp
    rw [h7] at h6
    nlinarith only [h6, mul_nonneg he0 hD0]
  refine h3.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5
    (by positivity)) hCZ.le).trans ?_)
  have h8 : 0 ≤ K * ((1 + e) ^ 3 * D) :=
    mul_nonneg hK0.le (mul_nonneg (pow_nonneg (by linarith only [he0]) _) hD0)
  refine le_of_eq_of_le (show _ = CZ * CP * (K + 1) * ((1 + e) ^ 3 * D) by ring) ?_
  refine le_of_le_of_eq (le_add_of_nonneg_left h8) ?_
  ring

/-- Harmonic replacement for a solution without forcing (`12:216`): ABK26 (2.121) at the index
`1/8` and (C.7). -/
theorem exists_chain_harmonic (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : Vec d) (l : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (rotCube 1 y l) a → ∀ σ : ℝ, 0 < σ →
      ∀ u : H1Function (rotCube 1 y l), IsDivFormWeakSolutionOn a (rotCube 1 y l) u 0 →
      ∃ v : H1Function (rotCube 1 y l), IsWeaklyHarmonicOn (rotCube 1 y l) v ∧
        (3 : ℝ) ^ (-l) * normalizedL2On (rotCube 1 y l) (fun x ↦ u.toFun x - v.toFun x) ≤
          C * homogErrorS (1 / 32) 1 y l a σ * (Real.sqrt σ)⁻¹ *
            Real.sqrt (volumeAverage (rotCube 1 y l)
              fun x ↦ vecDot (u.grad x) (matVecMul (a x) (u.grad x))) := by
  obtain ⟨CC, hCC, HC⟩ := exists_comparison_rotCube d hd
  obtain ⟨CL, hCL, HL⟩ := exists_l2_le_dualPairing_rotCube d
  set K : ℝ := CC * (1 / 8 : ℝ) ^ (-(3 / 2) : ℝ) with hK
  have hK0 : 0 < K := mul_pos hCC (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨CL * K, mul_pos hCL hK0, fun y l a ha σ hσ u hu ↦ ?_⟩
  have hharm : ∀ w : H1Function (rotCube (1 : Mat d) y l),
      ∃ h : H1Function (rotCube (1 : Mat d) y l),
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (rotCube 1 y l) h 0 ∧
        ∃ z : H10Function (rotCube (1 : Mat d) y l),
          (∀ x, h.toFun x = w.toFun x + z.toH1Function.toFun x) ∧
          ∀ x, h.grad x = w.grad x + z.toH1Function.grad x := by
    rw [compare_rotCube_one]
    exact compare_exists_harmonic hσ
  obtain ⟨v, hv, z, hzf, hzg⟩ := hharm u
  have hweak : IsWeaklyHarmonicOn (rotCube 1 y l) v := fun φ ↦ by
    have h := hv φ
    have hmat : ∀ x, vecDot (matVecMul (σ • (1 : Mat d)) (v.grad x)) (φ.toH1Function.grad x) =
        σ * vecDot (v.grad x) (φ.toH1Function.grad x) := fun x ↦ by
      rw [matVecMul_scalarMatrix σ (v.grad x), vecDot_smul_left]
    have h0 : ∫ x in rotCube 1 y l,
        vecDot ((0 : Vec d → Vec d) x) (φ.toH1Function.grad x) = 0 :=
      integral_eq_zero_of_ae (.of_forall fun x ↦ by simp [vecDot])
    simp only [hmat] at h
    rw [h0, neg_zero, integral_const_mul] at h
    exact (mul_eq_zero.1 h).resolve_left hσ.ne'
  refine ⟨v, hweak, ?_⟩
  have htrace : ∃ w : H10Function (rotCube (1 : Mat d) y l), w.toH1Function.toFun
      =ᵐ[volume.restrict (rotCube 1 y l)] fun x ↦ u.toFun x - v.toFun x := by
    refine ⟨-z, .of_forall fun x ↦ ?_⟩
    change (-z.toH1Function).toFun x = u.toFun x - v.toFun x
    rw [H1Function.neg_toFun]
    change -z.toH1Function.toFun x = u.toFun x - v.toFun x
    rw [hzf x]
    ring
  set e := homogErrorS (1 / 32) 1 y l a σ with he
  have he0 : 0 ≤ e := homogErrorS_nonneg (by norm_num) ..
  set E := Real.sqrt (volumeAverage (rotCube 1 y l)
    fun x ↦ vecDot (u.grad x) (matVecMul (a x) (u.grad x))) with hE
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have hE1 : homogError (1 / 8 / 2) .infinity (.finite 1) 1 y l a σ ≤ e := by
    rw [he, show (1 / 32 : ℝ) = 1 / 8 / 2 / 2 by norm_num]
    exact homogError_one_le_homogErrorS_half (by norm_num) ..
  set B := K * e * (Real.sqrt σ)⁻¹ * E * (3 : ℝ) ^ ((1 / 8 : ℝ) * l) with hB
  have hB0 : 0 ≤ B := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK0.le he0)
    (inv_nonneg.2 (Real.sqrt_nonneg _))) hE0) (Real.rpow_nonneg three_pos.le _)
  have hdual : ∀ ψ : Vec d → Vec d, MemVectorL2 (rotCube 1 y l) ψ →
      fracSeminorm (1 / 8) (rotCube 1 y l) ψ ≠ ∞ →
      |volumeAverage (rotCube 1 y l) (fun x ↦ vecDot (z.toH1Function.grad x) (ψ x))| ≤
        B * fracFullNorm (1 / 8) l (rotCube 1 y l) ψ := by
    intro ψ hψ hψfin
    have h := HC 1 (one_mem _) y l a ha σ hσ (1 / 8) (by norm_num) (by norm_num) u v hu hv
      htrace ψ hψ hψfin
    rw [← hE] at h
    have hneg : volumeAverage (rotCube 1 y l) (fun x ↦ vecDot (z.toH1Function.grad x) (ψ x)) =
        -volumeAverage (rotCube 1 y l) (fun x ↦ vecDot (u.grad x - v.grad x) (ψ x)) := by
      unfold volumeAverage
      rw [← mul_neg, ← integral_neg]
      refine congrArg _ (integral_congr_ae (.of_forall fun x ↦ ?_))
      change vecDot (z.toH1Function.grad x) (ψ x) = -vecDot (u.grad x - v.grad x) (ψ x)
      rw [hzg x, sub_add_cancel_left]
      exact (neg_eq_iff_eq_neg.1 (neg_dotProduct _ _).symm)
    rw [hneg, abs_neg]
    refine le_of_mul_le_mul_left ((le_add_of_nonneg_right (abs_nonneg _)).trans (h.trans ?_)) hσ
    have hF := fracFullNorm_nonneg (1 / 8) l (rotCube 1 y l) ψ
    have hs : σ * (Real.sqrt σ)⁻¹ = Real.sqrt σ := by
      rw [← div_eq_mul_inv, Real.div_sqrt]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hE1 (mul_nonneg (mul_nonneg hCC.le
        (Real.rpow_nonneg (by norm_num) _)) (Real.sqrt_nonneg _))) hE0)
      (Real.rpow_nonneg three_pos.le _)) hF).trans_eq ?_
    rw [hB, hK]
    linear_combination (-(CC * (1 / 8 : ℝ) ^ (-(3 / 2) : ℝ) * e * E *
      (3 : ℝ) ^ ((1 / 8 : ℝ) * l) * fracFullNorm (1 / 8) l (rotCube 1 y l) ψ)) * hs
  have h := HL 1 (one_mem _) y l (1 / 8) (by norm_num) (by norm_num) z B hB0 hdual
  have hnorm : normalizedL2On (rotCube 1 y l) z.toH1Function.toFun =
      normalizedL2On (rotCube 1 y l) (fun x ↦ u.toFun x - v.toFun x) := by
    unfold normalizedL2On volumeAverage
    refine congrArg Real.sqrt (congrArg _ (integral_congr_ae (.of_forall fun x ↦ ?_)))
    change z.toH1Function.toFun x ^ 2 = (u.toFun x - v.toFun x) ^ 2
    rw [hzf x]
    ring
  rw [hnorm] at h
  refine h.trans_eq ?_
  have h3 : (3 : ℝ) ^ (-((1 / 8 : ℝ) * l)) * (3 : ℝ) ^ ((1 / 8 : ℝ) * l) = 1 := by
    rw [← Real.rpow_add three_pos, neg_add_cancel, Real.rpow_zero]
  rw [hB]
  linear_combination (CL * K * e * (Real.sqrt σ)⁻¹ * E) * h3

end AnomalousScaling.LocalStability
