module

public import AnomalousScaling.FirstOrder.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.Compare.Caccioppoli
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.Perturb.ConstantSkew
import AnomalousScaling.TwoLevel.Defs.Skew
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdasUpper
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Homogenization.Besov.Localization

/-!
# The ellipticity, energy and Caccioppoli bounds of a cube

AZ §13, displays `(e.fo.ell)`, `(e.fo.affine)` and `(e.fo.cacc)`
(`sections/13-first-order.tex:35-49`): the consequences of ABK26 (2.63) and of
Lemma `l.pre.compare`(a) for the infimum over the constant antisymmetric matrices `H` of the
errors of `η - H`, whose solutions are those of `η` (`13:35`, `13:40`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On)
open Algsuperdiff.Section3.Provider.ErrorComparison
  (max_weightedEllipticity_le_one_add_two_mul_sq_add_sqrt_two_mul)
open Algsuperdiff.Section4.Provider.Annular (mem_descendantsAtScale_originCube_iff)
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {d : ℕ}

theorem foSymmPart_sub {A H : Mat d} (hH : matTranspose H = -H) :
    symmPart (A - H) = symmPart A := by
  have h : ∀ i j, H j i = -H i j := fun i j ↦ congrFun (congrFun hH i) j
  ext i j
  simp only [symmPart, Matrix.sub_apply, h i j]
  ring

private theorem foElliptic_sub {x : Vec d} {l : ℤ} {η : CoeffField d}
    (hη : IsUniformlyElliptic (cube x l) η) {H : Mat d} (hH : matTranspose H = -H) :
    IsUniformlyElliptic (cube x l) fun y ↦ η y - H := by
  have : IsFiniteMeasure (volume.restrict (cube x l)) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top x l).ne
  have hH' : matTranspose (-H) = -(-H) :=
    (Matrix.transpose_neg H).trans (congrArg Neg.neg hH)
  simpa only [sub_eq_add_neg] using hη.add_constant_skew hH'

/-- **`13:35`**: subtracting a constant antisymmetric matrix does not change the solutions. -/
theorem isDivFormWeakSolutionOn_sub_const_skew {U : Set (Vec d)}
    (hU : IsOpenBoundedConvexDomain U) {η : CoeffField d} (hη : IsUniformlyElliptic U η)
    {H : Mat d} (hH : matTranspose H = -H) {v : H1Function U} {g : Vec d → Vec d}
    (hv : IsDivFormWeakSolutionOn η U v g) :
    IsDivFormWeakSolutionOn (fun y ↦ η y - H) U v g := by
  intro φ
  have : IsFiniteMeasure (volume.restrict U) :=
    hU.isSobolevRegularDomain.2.isFiniteMeasure_restrict_volume
  have hflux : ∀ A : CoeffField d, (∀ i j, MemLp (fun y ↦ A y i j) ⊤ (volume.restrict U)) →
      Integrable (fun y ↦ vecDot (matVecMul (A y) (v.grad y)) (φ.toH1Function.grad y))
        (volume.restrict U) := by
    intro A hA
    refine integrable_finsetSum _ fun i _ ↦ MemLp.integrable_mul (p := 2) (q := 2) ?_
      (φ.toH1Function.gradMemL2 i)
    exact memLp_finsetSum _ fun j _ ↦ (hA i j).fun_mul (r := 2) (v.gradMemL2 j)
  have h0 : ∫ y in U, vecDot (matVecMul H (v.grad y)) (φ.toH1Function.grad y) = 0 := by
    rw [AnomalousScaling.TwoLevel.two_skew hU (K := fun _ ↦ H) (fun _ _ ↦ contDiff_const) (fun _ ↦ hH) v 0 φ]
    have hdiv : ∀ y : Vec d,
        DivergenceFormProcess.Decay.skewFieldDiv (fun _ : Vec d ↦ H) y = 0 := fun y ↦ by
      funext j
      simp [DivergenceFormProcess.Decay.skewFieldDiv, euclideanCoordDeriv]
    simp [hdiv, vecDot]
  have hsub : (fun y ↦ vecDot (matVecMul (η y - H) (v.grad y)) (φ.toH1Function.grad y)) =
      fun y ↦ vecDot (matVecMul (η y) (v.grad y)) (φ.toH1Function.grad y) -
        vecDot (matVecMul H (v.grad y)) (φ.toH1Function.grad y) := funext fun y ↦ by
    have h : matVecMul (η y - H) (v.grad y) =
        matVecMul (η y) (v.grad y) - matVecMul H (v.grad y) := Matrix.sub_mulVec _ _ _
    rw [h]
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hsub, integral_sub (hflux η hη.1) (hflux (fun _ ↦ H) fun _ _ ↦ memLp_const _), h0, sub_zero]
  exact hv φ

/-- **`(e.fo.ell)`** (`13:36-39`): `σ λ⁻¹_{s/2,2}(U;η) ≤ 2 (1 + ε(U;η))²`. -/
theorem fo_ell [NeZero d] {x : Vec d} {l : ℤ} {η : CoeffField d}
    (hη : IsUniformlyElliptic (cube x l) η) {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) :
    σ * (lowerEllipticity (s / 2) (.finite 2) 1 x l η)⁻¹ ≤
      2 * (1 + foError (s / 8) σ x l η) ^ 2 := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have h8 : 0 < s / 8 := by linarith only [hs]
  have hrot : IsUniformlyElliptic (rotCube 1 x l) η := by rwa [compare_rotCube_one]
  set L := σ * (lowerEllipticity (s / 2) (.finite 2) 1 x l η)⁻¹ with hL
  have key : ∀ H : Mat d, matTranspose H = -H →
      L ≤ 2 * (1 + homogErrorS (s / 8) 1 x l (fun y ↦ η y - H) σ) ^ 2 := by
    intro H hH
    have hηH : IsUniformlyElliptic (rotCube 1 x l) fun y ↦ η y - H := by
      rw [compare_rotCube_one]
      exact foElliptic_sub hη hH
    have hH' : matTranspose (-H) = -(-H) :=
      (Matrix.transpose_neg H).trans (congrArg Neg.neg hH)
    have hlam : lowerEllipticity (s / 2) (.finite 2) 1 x l (fun y ↦ η y - H) =
        lowerEllipticity (s / 2) (.finite 2) 1 x l η := by
      simp only [sub_eq_add_neg]
      exact lowerEllipticity_add_constant_skew h1 hrot hH' _
    obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull h1 hηH
    have h2adm : (Book.Ch02.MultiscaleExponent.finite 2).IsAdmissible := by
      norm_num [Book.Ch02.MultiscaleExponent.IsAdmissible]
    have hcap := (le_max_right _ _).trans
      (max_weightedEllipticity_le_one_add_two_mul_sq_add_sqrt_two_mul (originCube d l) F h8 hσ)
    have hE : HomogenizationErrorOnCube (originCube d l) (s / 8) .infinity (.finite 2) F
        (scalarMatrix (d := d) σ) =
          homogErrorS (s / 8) 1 x l (fun y ↦ η y - H) σ := by
      rw [homogErrorS, homogError_eq hF]
    rw [hE] at hcap
    have hmono : (lambdaSq (originCube d l) (s / 2) (.finite 2) F)⁻¹ ≤
        (lambdaSq (originCube d l) (s / 8) (.finite 2) F)⁻¹ :=
      inv_anti₀ (lambdaSq_pos _ _ h8 h2adm)
        (lambdaSq_mono _ _ h8 (by linarith only [hs]) h2adm)
    rw [hL, ← hlam, lowerEllipticity_eq hF]
    refine (mul_le_mul_of_nonneg_left hmono hσ.le).trans (hcap.trans ?_)
    have hE0 := homogErrorS_nonneg (d := d) h8 1 x l (fun y ↦ η y - H) σ
    have h2 : Real.sqrt 2 ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    nlinarith only [mul_le_mul_of_nonneg_right h2 hE0]
  have hL0 : 0 ≤ L := by
    obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull h1 hrot
    rw [hL, lowerEllipticity_eq hF]
    exact mul_nonneg hσ.le (inv_nonneg.2 (lambdaSq_pos _ _ (by linarith only [hs])
      (by norm_num [Book.Ch02.MultiscaleExponent.IsAdmissible])).le)
  have hle : Real.sqrt (L / 2) - 1 ≤ foError (s / 8) σ x l η := by
    refine le_foError fun H hH ↦ ?_
    have hE0 := homogErrorS_nonneg (d := d) h8 1 x l (fun y ↦ η y - H) σ
    rw [sub_le_iff_le_add', Real.sqrt_le_left (by linarith only [hE0])]
    linarith only [key H hH]
  have hε := foError_nonneg (d := d) h8 σ x l η
  rw [sub_le_iff_le_add', Real.sqrt_le_left (by linarith only [hε])] at hle
  linarith only [hle]

/-- **`(e.fo.affine)`** (`13:40-44`): if `w = F(U,ξ,0;η)`, then
`𝖾(U;w) ≤ (1 + 2 ε(U;η)) |ξ|`. -/
theorem fo_affine [NeZero d] {x : Vec d} {l : ℤ} {η : CoeffField d}
    (hη : IsUniformlyElliptic (cube x l) η) {ν : ℝ} (hν : 0 ≤ ν)
    (hsymm : ∀ᵐ y ∂volume.restrict (cube x l), symmPart (η y) = ν • (1 : Mat d))
    {σ s : ℝ} (hσ : 0 < σ) (hs : 0 < s) (ξ : Vec d) (w : H1Function (cube x l))
    (hw : IsDivFormWeakSolutionOn η (cube x l) w 0)
    (hbc : ∃ z : H10Function (cube x l), z.toH1Function.toFun
      =ᵐ[volume.restrict (cube x l)] fun y ↦ w.toFun y - vecDot ξ y) :
    foEnergy σ ν (cube x l) w.grad ≤ (1 + 2 * foError (s / 8) σ x l η) * vecNorm ξ := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have h8 : 0 < s / 8 := by linarith only [hs]
  have hdom : IsOpenBoundedConvexDomain (cube x l) := (compare_cube_domain x l).1
  have key : ∀ H : Mat d, matTranspose H = -H → foEnergy σ ν (cube x l) w.grad ≤
      (1 + 2 * homogErrorS (s / 8) 1 x l (fun y ↦ η y - H) σ) * vecNorm ξ := by
    intro H hH
    have h := compare_energy_affine_le h1 (x := x) (l := l) (a := fun y ↦ η y - H)
    rw [compare_rotCube_one] at h
    have hE := h (foElliptic_sub hη hH) hσ ξ w
      (isDivFormWeakSolutionOn_sub_const_skew hdom hη hH hw) hbc h8
    have hsymm' : ∀ᵐ y ∂volume.restrict (cube x l), symmPart (η y - H) = ν • (1 : Mat d) :=
      hsymm.mono fun y hy ↦ (foSymmPart_sub hH).trans hy
    rw [compare_sqrt_energy hν hsymm'] at hE
    simp only [foEnergy, normalizedL2On, vecNorm_sq_eq_vecNormSq]
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hσ)]
    exact hE.trans_eq (by ring)
  have hξ : 0 ≤ vecNorm ξ := vecNorm_nonneg ξ
  rcases hξ.eq_or_lt with h0 | h0
  · have h := key 0 (by rw [neg_zero]; exact Matrix.transpose_zero)
    rw [← h0, mul_zero] at h ⊢
    exact h
  have hle : (foEnergy σ ν (cube x l) w.grad / vecNorm ξ - 1) / 2 ≤
      foError (s / 8) σ x l η := by
    refine le_foError fun H hH ↦ ?_
    have h := (div_le_iff₀ h0).2 (key H hH)
    linarith only [h]
  exact (div_le_iff₀ h0).1 (by linarith only [hle])

/-- The energy of a cube of scale `t - 1` is bounded once the energies of its triadic
subcubes of scale `t - 2` are. -/
private theorem foEnergyAverage_le {x : Vec d} {t : ℤ} {f : Vec d → ℝ}
    (hf : IntegrableOn f (cube x (t - 1))) {B : ℝ}
    (hB : ∀ x' : Vec d, (∀ i, |x' i - x i| ≤ 1 / 3 * (3 : ℝ) ^ t) →
      volumeAverage (cube x' (t - 2)) f ≤ B) :
    volumeAverage (cube x (t - 1)) f ≤ B := by
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have he : ∀ y : Vec d, matVecMul (1 : Mat d) (y + x) = y + x := fun y ↦ Matrix.one_mulVec _
  have hshift : ∀ (w : Vec d) (k : ℤ), volumeAverage (cube w k) (fun y ↦ f (y + x)) =
      volumeAverage (cube (x + w) k) f := fun w k ↦ by
    have h := volumeAverage_comp_rigid h1 x (cube (x + w) k) f
    have hpre := preimage_rigid_rotCube h1 x w k
    rw [compare_rotCube_one] at hpre
    rw [hpre] at h
    simpa only [he] using h
  set Q := originCube d (t - 1) with hQ
  have hcube : ∀ R : TriadicCube d, ∀ g : Vec d → ℝ,
      cubeAverage R g = volumeAverage (openCubeSet R) g := fun R g ↦ by
    rw [cubeAverage, volumeAverage, volume_openCubeSet_toReal,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  have hQ0 : openCubeSet Q = cube (0 : Vec d) (t - 1) := (cube_zero_eq _).symm
  have hint : IntegrableOn (fun y ↦ f (y + x)) (cubeSet Q) := by
    have hpre := preimage_rigid_rotCube h1 x 0 (t - 1)
    rw [add_zero, compare_rotCube_one] at hpre
    have hmp : MeasurePreserving (fun y : Vec d ↦ y + x) volume volume :=
      measurePreserving_add_right volume x
    have hfun : (fun y : Vec d ↦ matVecMul (1 : Mat d) (y + x)) = fun y ↦ y + x := funext he
    rw [hfun] at hpre
    have h := (hmp.integrableOn_comp_preimage
      (MeasurableEquiv.addRight x).measurableEmbedding).2 hf
    rw [hpre, ← hQ0] at h
    rw [IntegrableOn, volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact h
  have hsplit := cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q 1 _ hint
  rw [hcube, hQ0, hshift, add_zero] at hsplit
  have hne : (0 : ℝ) < (descendantsAtDepth Q 1).card :=
    Nat.cast_pos.2 (Finset.card_pos.2 (descendantsAtDepth_nonempty _ _))
  rw [hsplit]
  change ((descendantsAtDepth Q 1).card : ℝ)⁻¹ *
    ∑ R ∈ descendantsAtDepth Q 1, cubeAverage R (fun y ↦ f (y + x)) ≤ B
  rw [inv_mul_le_iff₀ hne, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun R hR ↦ ?_
  have hR' : R ∈ descendantsAtScale Q (t - 2) := by
    rw [descendantsAtScale_eq_descendantsAtDepth Q (show t - 2 ≤ Q.scale by
        change t - 2 ≤ t - 1; lia),
      show (Q.scale - (t - 2)).toNat = 1 by change (t - 1 - (t - 2)).toNat = 1; lia]
    exact hR
  obtain ⟨hs, hz⟩ := (mem_descendantsAtScale_originCube_iff (by lia) _).1 hR'
  rw [hcube, openCubeSet_eq_cube, hshift, hs]
  refine hB _ fun i ↦ ?_
  have hz' : R.index ∈ cellIndex d (t - 2) (t - 1) := hz
  have hi := (mem_openCubeSet_originCube_iff.1 hz') i
  have h3 : (3 : ℝ) ^ (t - 1) = (3 : ℝ) ^ t / 3 := zpow_sub_one₀ (three_ne_zero' ℝ) t
  have h3t : (0 : ℝ) < (3 : ℝ) ^ t := zpow_pos three_pos _
  simp only [Pi.add_apply, add_sub_cancel_left]
  rw [abs_le]
  simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
  constructor <;> linarith only [hi.1, hi.2, h3, h3t]

/-- **`(e.fo.cacc)`** (`13:45-49`): if `-∇·η∇v = ∇·g` in `U` with `g ∈ H^s(U)` and
`ε(U;η) ≤ 1`, and `U'` is the concentric cube of scale `t - 1`, then
`𝖾(U';v) ≤ C (M(U;v) + 𝖿(U;g))`. -/
theorem fo_cacc (d : ℕ) [NeZero d] {s : ℝ} (hs : 0 < s) (hs8 : s ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : Vec d) (t : ℤ) (η : CoeffField d),
      IsUniformlyElliptic (cube x t) η →
      ∀ ν : ℝ, 0 < ν → (∀ᵐ y ∂volume.restrict (cube x t), symmPart (η y) = ν • (1 : Mat d)) →
      ∀ σ : ℝ, 0 < σ → ∀ g : Vec d → Vec d, MemVectorL2 (cube x t) g →
        fracSeminorm s (cube x t) g ≠ ∞ →
      ∀ v : H1Function (cube x t), IsDivFormWeakSolutionOn η (cube x t) v g →
        foError (s / 8) σ x t η ≤ 1 →
        foEnergy σ ν (cube x (t - 1)) v.grad ≤
          C * (cubeOscillation (cube x t) t v.toFun + foForcing σ s x t g) := by
  obtain ⟨C, hC, hcacc⟩ := exists_compare_caccioppoli d hs hs8
  refine ⟨C * 3 ^ 6, by positivity, fun x t η hη ν hν hsymm σ hσ g hg hfin v hv hε ↦ ?_⟩
  have h1 : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have h8 : 0 < s / 8 := by linarith only [hs]
  have hdom : IsOpenBoundedConvexDomain (cube x t) := (compare_cube_domain x t).1
  obtain ⟨H, hH, hE⟩ := exists_homogErrorS_lt_of_foError_lt
    (hε.trans_lt (one_lt_two : (1 : ℝ) < 2))
  set M := cubeOscillation (cube x t) t v.toFun + foForcing σ s x t g with hM
  have hM0 : 0 ≤ M := add_nonneg (mul_nonneg (zpow_nonneg zero_le_three _) (Real.sqrt_nonneg _))
    (foForcing_nonneg hσ.le ..)
  set K := C * 3 ^ 6 * M with hK
  have hK0 : 0 ≤ K := mul_nonneg (by positivity) hM0
  have hsub : cube x (t - 1) ⊆ cube x t := fun y hy ↦ by
    have h3 : (3 : ℝ) ^ (t - 1) ≤ (3 : ℝ) ^ t := zpow_le_zpow_right₀ (by norm_num) (by lia)
    rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff] at hy ⊢
    exact fun i ↦ ⟨by linarith only [(hy i).1, h3], by linarith only [(hy i).2, h3]⟩
  -- the energy of each subcube
  have hpiece : ∀ x' : Vec d, (∀ i, |x' i - x i| ≤ 1 / 3 * (3 : ℝ) ^ t) →
      volumeAverage (cube x' (t - 2)) (fun y ↦ vecNormSq (v.grad y)) ≤
        (Real.sqrt σ * K / Real.sqrt ν) ^ 2 := by
    intro x' hx'
    have h := hcacc 1 h1 x t fun y ↦ η y - H
    rw [compare_rotCube_one] at h
    have h' := h (foElliptic_sub hη hH) ν hν
      (hsymm.mono fun y hy ↦ (foSymmPart_sub hH).trans hy) σ hσ g hg hfin v
      (isDivFormWeakSolutionOn_sub_const_skew hdom hη hH hv) x' hx'
    rw [compare_rotCube_one] at h'
    have hV0 : 0 ≤ volumeAverage (cube x' (t - 2)) fun y ↦ vecNormSq (v.grad y) :=
      mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (integral_nonneg fun _ ↦ vecNormSq_nonneg _)
    have hE0 := homogErrorS_nonneg (d := d) h8 1 x t (fun y ↦ η y - H) σ
    have hpow : (1 + homogErrorS (s / 8) 1 x t (fun y ↦ η y - H) σ) ^ 6 ≤ 3 ^ 6 :=
      pow_le_pow_left₀ (by linarith only [hE0]) (by linarith only [hE]) 6
    have h2 : (Real.sqrt σ)⁻¹ * (Real.sqrt ν *
        Real.sqrt (volumeAverage (cube x' (t - 2)) fun y ↦ vecNormSq (v.grad y))) ≤ K := by
      refine h'.trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) hM0
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hσ), ← le_div_iff₀' (Real.sqrt_pos.2 hν)] at h2
    exact (Real.sqrt_le_left (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK0)
      (Real.sqrt_nonneg _))).1 h2
  have hint : IntegrableOn (fun y ↦ vecNormSq (v.grad y)) (cube x (t - 1)) := by
    refine IntegrableOn.mono_set ?_ hsub
    exact integrable_finsetSum Finset.univ fun i _ ↦
      (v.gradMemL2 i).integrable_mul (v.gradMemL2 i)
  have hall := foEnergyAverage_le hint hpiece
  simp only [foEnergy, normalizedL2On, vecNorm_sq_eq_vecNormSq]
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hσ), ← le_div_iff₀' (Real.sqrt_pos.2 hν)]
  exact (Real.sqrt_le_left (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hK0)
    (Real.sqrt_nonneg _))).2 hall

end AnomalousScaling.FirstOrder
