module

public import AZCondensed.Local.OneCube.Partition
public import AZCondensed.Prelim.Fractional.Besov
public import AZCondensed.Prelim.Fractional.Norms
public import Algsuperdiff.Section4.Support.Dirichlet
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.Carrier
public import Homogenization.PDE.Harmonic
public import Homogenization.Sobolev.Fractional.EuclideanWspLocalization
import AZCondensed.Local.OneCube.HarmonicFlux
import AZCondensed.Local.OneCube.PoissonDefect
import AZCondensed.Local.OneCube.Adjoint
import AZCondensed.Model.Basic.Domains
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Homogenization.Book.Ch01.Theorems.NormScaling
import Homogenization.PDE.DirichletRHS
import Homogenization.Ambient.BlockMatrix

/-! # Forcing paired with the harmonic replacement defect -/

public section

open MeasureTheory Homogenization AZCondensed.Prelim AZCondensed.DirichletMap
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.Annular
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local.OneCube

/-- Equation (3.41). The forcing paired with a harmonic replacement defect is bounded by the
partition error, the mixed forcing norm and the harmonic gradient energy. -/
theorem exists_harmonic_defect_forcing_pair_le_of_inputs (d : ℕ) [NeZero d]
    (e_J_var : ∀ (z : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube z n) a →
      ∀ ν σ : ℝ, 0 < ν → 0 < σ →
      (∀ᵐ x ∂volume.restrict (cube z n), symmPart (a x) = ν • (1 : Mat d)) →
      ∀ (b : CoeffField d), (b = a ∨ b = fun x ↦ matTranspose (a x)) →
      ∀ f : AHarmonicFunction b (cube z n),
      vecNormSq (volumeAverageVec (cube z n) (fun x ↦
        matVecMul (b x - σ • (1 : Mat d)) (f.toH1.grad x))) ≤
        2 * σ * ν * homogenizationAtom (cube z n) a σ *
          volumeAverage (cube z n) (fun x ↦ vecNormSq (f.toH1.grad x)))
    (e_app_error : ∀ (y : Vec d) (n : ℤ) (a : CoeffField d),
      IsUniformlyElliptic (cube y n) a →
      ∀ ν σ t : ℝ, 0 < ν → 0 < σ → 0 < t →
      (∀ᵐ x ∂volume.restrict (cube y n), symmPart (a x) = ν • (1 : Mat d)) →
      HasSum (fun j : ℕ ↦ (1 - (3 : ℝ) ^ (-2 * t)) *
        (3 : ℝ) ^ (-2 * t * (j : ℝ)) *
          ⨆ i : {i // i ∈ cellIndex d (n - (j : ℤ)) n},
            homogenizationAtom
              (cube (y + (3 : ℝ) ^ (n - (j : ℤ)) • fun k ↦ (i.1 k : ℝ))
                (n - (j : ℤ))) a σ)
        (homogenizationError y n t a σ ^ 2))
    (e_full_pair : ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (k L : ℤ), L ≤ k →
      ∀ (F φ : Vec d → Vec d) (v : H10Function (cube z k)),
        MemVectorL2 (cube z k) F → MemVectorL2 (cube z k) φ →
        fracSeminorm (1 / 4) (cube z k) φ ≠ ∞ →
        (∀ w : H10Function (cube z k),
          (∫ x in cube z k, vecDot (v.grad x) (w.grad x)) =
            ∫ x in cube z k, vecDot (F x) (w.grad x)) →
        ENNReal.ofReal |volumeAverage (cube z k) (fun x ↦ vecDot (v.grad x) (φ x))| ≤
          ENNReal.ofReal C * fracFullNorm L (cube z k) (fun x ↦ φ x - volumeAverageVec (cube z k) φ) *
            (descendantsENNAverage (originCube d k) (k - L).toNat (fun R ↦
              (ENNReal.ofReal ((3 : ℝ) ^ (-(L : ℝ) / 4)) *
                besovNegNorm (1 / 4) (triadicCubeShift R + z) L F) ^ 2)) ^ (1 / 2 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : Vec d) (n c : ℤ) (hc : c ≤ n)
      (a b : CoeffField d) (ν : ℝ), 0 < ν →
      IsUniformlyElliptic (cube z n) a →
      (∀ᵐ x ∂volume.restrict (cube z n), a x + matTranspose (a x) = (2 * ν) • (1 : Mat d)) →
      (b = a ∨ b = fun x ↦ matTranspose (a x)) →
      ∀ (f f₀ : H1Function (cube z n)) (g : Vec d → Vec d),
        IsDivFormWeakSolutionOn b (cube z n) f 0 →
        IsWeaklyHarmonicOn (cube z n) f₀ →
        HasZeroTraceDifferenceOn (cube z n) f f₀ →
        MemVectorL2 (cube z n) g → fracSeminorm (1 / 4) (cube z n) g ≠ ∞ →
        volumeAverageVec (cube z n) g = 0 →
        |volumeAverage (cube z n) (fun x ↦ vecDot (g x) (f.grad x - f₀.grad x))| ≤
          C * partitionErrorMax z n c hc a 1 *
            (fracFullNorm c (cube z n) g).toReal * Real.sqrt ν *
              vectorNormalizedL2On (cube z n) f.grad := by
  obtain ⟨C, hC, hflux⟩ := harmonic_flux_besov_bound_of_inputs d e_J_var e_app_error
  obtain ⟨D, hD, hpair⟩ := e_full_pair
  refine ⟨D * Real.sqrt C, by positivity, ?_⟩
  intro z n c hc a b ν hν ha hs hab f f₀ g hf hf₀ htr hg hgf hmean
  let Q := originCube d n
  let U := cube z n
  let j := (n - c).toNat
  let B := partitionErrorMax z n c hc a 1
  let F : Vec d → Vec d := fun x ↦ matVecMul (b x - 1) (f.grad x)
  let A : Vec d → ℝ := fun x ↦ vecNormSq (f.grad x)
  have hB : 0 ≤ B := by
    have hcard : (cellIndex d c n).ncard ≠ 0 := by rw [ncard_cellIndex hc]; positivity
    obtain ⟨i, hi⟩ := Set.nonempty_of_ncard_ne_zero hcard
    exact (Real.sqrt_nonneg _).trans (partitionError_ge hc z a 1 i hi)
  have hb : IsUniformlyElliptic U b := by
    rcases hab with rfl | rfl
    · exact ha
    · exact isUniformlyElliptic_transpose ha
  have hf₀' : IsDivFormWeakSolutionOn (fun _ ↦ (1 : ℝ) • (1 : Mat d)) U f₀ 0 := by
    intro w
    simpa only [one_smul, show ∀ v : Vec d, matVecMul 1 v = v from Matrix.one_mulVec,
      Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hf₀ w
  obtain ⟨hF, p, _, hp, hP⟩ :=
    exists_poisson_replacement_defect hb one_pos f f₀ 0 0 MemLp.zero MemLp.zero hf hf₀' htr
  simp only [inv_one, one_smul, Pi.zero_apply, sub_zero, add_zero] at hF hP
  have h := hpair z n c hc F g p hF hg hgf hP
  have heq : volumeAverage U (fun x ↦ vecDot (p.grad x) (g x)) =
      -volumeAverage U (fun x ↦ vecDot (g x) (f.grad x - f₀.grad x)) := by
    unfold volumeAverage
    rw [← mul_neg, ← integral_neg]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun x ↦ by
      change vecDot (p.grad x) (g x) = _
      rw [hp x, ← neg_sub, vecDot_neg_left, vecDot_comm]
  rw [hmean] at h
  simp only [sub_zero] at h
  change ENNReal.ofReal |volumeAverage U (fun x ↦ vecDot (p.grad x) (g x))| ≤ _ at h
  rw [heq, abs_neg] at h
  have hj : descendantsAtScale Q c = descendantsAtDepth Q j :=
    descendantsAtScale_eq_descendantsAtDepth Q hc
  have hsquare (R : TriadicCube d) (hR : R ∈ descendantsAtDepth Q j) :
      (ENNReal.ofReal ((3 : ℝ) ^ (-(c : ℝ) / 4)) *
          besovNegNorm (1 / 4) (triadicCubeShift R + z) c F) ^ 2 ≤
        ENNReal.ofReal ((C * B ^ 2 * ν) * cubeAverage R (fun x ↦ A (x + z))) := by
    have hRs := (mem_descendantsAtScale_originCube_iff hc R).1 (hj.symm ▸ hR)
    have hindex : R.index ∈ cellIndex d c n := hRs.2
    let y := triadicCubeShift R + z
    let V := cube y c
    have hV : V = translateSet z (openCubeSet R) := by
      rw [translated_openCubeSet_eq_cube, hRs.1]
    have hU : U = translateSet z (openCubeSet Q) := by
      ext x
      simp [U, Q, cube, mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem,
        vadd_eq_add, sub_eq_neg_add]
    have hsub : V ⊆ U := by
      rw [hV, hU]
      rintro x ⟨w, hw, rfl⟩
      exact ⟨w, openCubeSet_subset_of_mem_descendantsAtDepth hR hw, rfl⟩
    have hμ : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono hsub le_rfl
    let : IsFiniteMeasure (volumeMeasureOn V) :=
      isFiniteMeasure_restrict.2 (AZCondensed.Model.cube_isDomain y c).2.1.measure_lt_top.ne
    let f' : AHarmonicFunction b U := ⟨f, f.isPotentialOn, fun φ ↦ by
      simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using hf φ⟩
    have hUo : IsOpen U := (AZCondensed.Model.cube_isDomain z n).1
    have hVo : IsOpen V := (AZCondensed.Model.cube_isDomain y c).1
    let fR := f'.restrictOfMemVectorL2 hUo hVo hsub
      ((memVectorL2_coeff_mul hb f.grad_memVectorL2).mono_measure hμ)
    have hgrad : fR.toH1.grad = f.grad := rfl
    have hsol : IsDivFormWeakSolutionOn b V fR.toH1 0 := by
      intro φ
      simpa only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] using fR.isHarmonic.2 φ
    have hlocal := hflux y c ν hν a b (fun i j ↦ (ha.1 i j).mono_measure hμ)
      (ae_mono hμ hs) hab fR.toH1 hsol
    have hl := hlocal.1.trans hlocal.2
    rw [hgrad] at hl
    have hcen : y = z + triadicLatticePoint c R.index := by
      rw [show y = triadicCubeShift R + z from rfl, add_comm]
      congr 1
      ext i
      simp [triadicCubeShift, triadicLatticePoint, cubeScaleFactor, hRs.1, mul_comm]
    have herr : homogenizationError y c (1 / 16) a 1 ≤ B := by
      rw [hcen]
      exact partitionError_ge hc z a 1 R.index hindex
    have havg : vectorNormalizedL2On V f.grad ^ 2 = cubeAverage R (fun x ↦ A (x + z)) := by
      rw [translated_cubeAverage_eq z R A, hRs.1, vectorNormalizedL2On, normalizedL2On]
      simp only [euclideanNorm_sq]
      exact Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg fun x ↦ vecNormSq_nonneg _))
    have hA₀ : 0 ≤ cubeAverage R (fun x ↦ A (x + z)) := havg ▸ sq_nonneg _
    have hscale : ((3 : ℝ) ^ (-(c : ℝ) / 4)) ^ 2 = (3 : ℝ) ^ (-(c : ℝ) / 2) := by
      rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1
      norm_num
      ring
    rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), hscale]
    refine hl.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [havg]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) herr 2) hC.le) hν.le) hA₀
  let P := fun R : TriadicCube d ↦ cubeAverage R (fun x ↦ A (x + z))
  have hP₀ (R : TriadicCube d) : 0 ≤ P R :=
    cubeAverage_nonneg_of_nonneg_on fun x _ ↦ vecNormSq_nonneg _
  have hG : IntegrableOn (fun x ↦ A (x + z)) (cubeSet Q) := by
    have hU : U = translateSet z (openCubeSet Q) := by
      ext x
      simp [U, Q, cube, mem_translateSet_iff_sub_mem, Set.mem_vadd_set_iff_neg_vadd_mem,
        vadd_eq_add, sub_eq_neg_add]
    have hA : IntegrableOn A U := integrableOn_vecNormSq_h1Grad f
    rw [hU, IntegrableOn,
      ← (measurePreserving_addRight_restrict_translateSet z (openCubeSet Q)).map_eq] at hA
    rw [IntegrableOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact hA.comp_aemeasurable (measurable_add_const z).aemeasurable
  have hpart : descendantsAverage Q j P = vectorNormalizedL2On U f.grad ^ 2 := by
    rw [← cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn _ _ _ hG,
      translated_cubeAverage_eq z Q A]
    have hz : triadicCubeShift Q = 0 := by ext i; simp [Q, triadicCubeShift, originCube]
    rw [hz, zero_add, vectorNormalizedL2On, normalizedL2On]
    simp only [euclideanNorm_sq]
    exact (Real.sq_sqrt (mul_nonneg (by positivity)
      (integral_nonneg fun x ↦ vecNormSq_nonneg _))).symm
  let L := fun R : TriadicCube d ↦ (ENNReal.ofReal ((3 : ℝ) ^ (-(c : ℝ) / 4)) *
    besovNegNorm (1 / 4) (triadicCubeShift R + z) c F) ^ 2
  let K := C * B ^ 2 * ν
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hbudget : descendantsENNAverage Q j L ≤
      ENNReal.ofReal (K * vectorNormalizedL2On U f.grad ^ 2) := by
    have hcard : (0 : ℝ) < (descendantsAtDepth Q j).card :=
      Nat.cast_pos.2 (Finset.card_pos.2 (descendantsAtDepth_nonempty _ _))
    rw [← hpart, ← descendantsAverage_mul_left]
    unfold descendantsENNAverage descendantsAverage
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hcard,
      ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun R _ ↦ mul_nonneg hK (hP₀ R))]
    exact mul_le_mul' le_rfl (Finset.sum_le_sum hsquare)
  have hN : fracFullNorm c U g ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgf⟩
  have hhalf := ENNReal.rpow_le_rpow hbudget (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hK (sq_nonneg _)) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.sqrt_mul hK,
    Real.sqrt_sq (show 0 ≤ vectorNormalizedL2On U f.grad from normalizedL2On_nonneg _ _),
    show K = C * B ^ 2 * ν from rfl, Real.sqrt_mul (mul_nonneg hC.le (sq_nonneg _)),
    Real.sqrt_mul hC.le, Real.sqrt_sq hB] at hhalf
  have hfinal := h.trans (mul_le_mul' le_rfl hhalf)
  rw [← ENNReal.ofReal_toReal hN, ← ENNReal.ofReal_mul hD.le,
    ← ENNReal.ofReal_mul (mul_nonneg hD.le ENNReal.toReal_nonneg)] at hfinal
  have hnon : 0 ≤ (D * (fracFullNorm c U g).toReal) *
      (Real.sqrt C * B * Real.sqrt ν * vectorNormalizedL2On U f.grad) := by
    exact mul_nonneg (mul_nonneg hD.le ENNReal.toReal_nonneg)
      (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hB) (Real.sqrt_nonneg _))
        (normalizedL2On_nonneg _ _))
  have hr := (ENNReal.ofReal_le_ofReal_iff hnon).1 hfinal
  change _ ≤ D * Real.sqrt C * B * (fracFullNorm c U g).toReal * Real.sqrt ν *
    vectorNormalizedL2On U f.grad
  convert hr using 1
  ring

end AZCondensed.Local.OneCube
