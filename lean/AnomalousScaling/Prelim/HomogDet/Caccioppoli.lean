module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.HomogDet.Transport
public import Algsuperdiff.Section4.Support.NormalizedL2
public import Homogenization.Book.Ch01.Definitions
public import Homogenization.Book.Ch03.Definitions
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Energy
import Homogenization.Book.Ch01.Theorems.MultiscalePoincare
import Homogenization.Book.Ch01.Theorems.PositiveBesovLocalize
import Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliDilationTransport
import Homogenization.Book.Ch03.Theorems.CoarseCaccioppoliRHS
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges
import Homogenization.Sobolev.H1.Algebra.Membership

/-!
# Caccioppoli inequalities and the Poincaré inequality on a rotated cube

AZ Lemma `l.pre.homog`(e) (`05:101`): ABK26 Proposition 2.9 and Lemma 2.12, (2.91) (with boundary
datum zero), and the top-cube case `p = 2` of Lemma C.2, (C.17), for a field which is uniformly
elliptic on `R(x + □_l)`. The boundary patch is `R(x + z + □_{l-1})` with `z ∈ □_l` and the
core is `R(x+□_l) ∩ R(x + z + □_{l-2})`. When `z + □_{l-1} ⊆ □_l` the boundary condition is
void (`localizedZeroTraceFunctionOn_rotCube`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch03
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn normalizedL2On)
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ} {R : Mat d}

/-- A boundary patch inside the cube imposes no condition (`05:441`). -/
theorem localizedZeroTraceFunctionOn_rotCube (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) {z : Vec d} {l : ℤ} (hz : cube z (l - 1) ⊆ cube 0 l)
    (u : H1Function (rotCube R x l)) :
    Ch01.LocalizedZeroTraceFunctionOn (rotCube R x l) (rotCube R (x + z) (l - 1)) u.toFun := by
  intro η hη hηc hsupp
  have hdom : IsOpenBoundedConvexDomain (rotCube R x l) := by
    obtain ⟨hopen, hbdd, -⟩ := rotCube_isDomain hR x l
    obtain ⟨C, hC⟩ := hbdd.exists_norm_le
    refine ⟨hopen, ⟨max C 1, lt_max_of_lt_right one_pos, fun y hy i ↦ ?_⟩,
      ((convex_openCubeSet _).vadd x).linear_image (Matrix.mulVecLin R)⟩
    exact (norm_le_pi_norm y i).trans ((hC y hy).trans (le_max_left _ _))
  have hsub : rotCube R (x + z) (l - 1) ⊆ rotCube R x l := by
    refine Set.image_mono ?_
    change (x + z) +ᵥ openCubeSet (originCube d (l - 1)) ⊆ x +ᵥ openCubeSet (originCube d l)
    rw [add_vadd, ← cube_zero_eq l]
    exact Set.vadd_set_mono hz
  exact memH10_mul_of_contDiff_hasCompactSupport hdom hη hηc (hsupp.trans hsub) ⟨u, rfl⟩

private theorem openCubeAtScale_eq_cube (z : Vec d) (k : ℤ) : openCubeAtScale z k = cube z k := by
  ext y
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_eq_sub,
    mem_openCubeSet_originCube_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Real.rpow_eq_pow, Real.rpow_intCast, abs_lt, Pi.sub_apply]
  refine and_congr ?_ ?_ <;> constructor <;> intro h <;> linarith

private theorem localizedZeroTrace_rigidPull (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x z : Vec d} {l k : ℤ} {u : H1Function (rotCube R x l)}
    (h : Ch01.LocalizedZeroTraceFunctionOn (rotCube R x l) (rotCube R (x + z) k) u.toFun) :
    Ch01.LocalizedZeroTraceFunctionOn (openCubeSet (originCube d l)) (openCubeAtScale z k)
      (H1Function.rigidPull hR x l u).toFun := by
  intro η hη hηc hsupp
  have hc : ∀ A : Mat d, Continuous (matVecMul A) := fun A ↦
    (Matrix.mulVecLin A).continuous_of_finiteDimensional
  let e : Vec d ≃ₜ Vec d := (Homeomorph.mk ⟨matVecMul (matTranspose R), matVecMul R,
    matVecMul_matVecMul_transpose hR, matVecMul_transpose_matVecMul hR⟩ (hc _) (hc R)).trans
    (Homeomorph.addRight (-x))
  have he : ∀ y, e (matVecMul R (y + x)) = y := fun y ↦ by
    change matVecMul (matTranspose R) (matVecMul R (y + x)) + -x = y
    rw [matVecMul_transpose_matVecMul hR, add_neg_cancel_right]
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (η ∘ e) :=
    hη.comp ((Matrix.mulVecLin (matTranspose R)).toContinuousLinearMap.contDiff.add
      contDiff_const)
  obtain ⟨v, hv⟩ := h (η ∘ e) hsmooth (hηc.comp_homeomorph e) (by
    rw [tsupport_comp_eq_preimage]
    intro y hy
    have hT : matVecMul R (e y + x) = y := by
      change matVecMul R (matVecMul (matTranspose R) y + -x + x) = y
      rw [neg_add_cancel_right, matVecMul_matVecMul_transpose hR]
    have hmem : e y ∈ cube z k := openCubeAtScale_eq_cube z k ▸ hsupp hy
    rw [← preimage_rigid_rotCube hR x z k, Set.mem_preimage, hT] at hmem
    exact hmem)
  refine ⟨H10Function.rigidPull hR x l v, funext fun y ↦ ?_⟩
  rw [H10Function.rigidPull_toH1Function, H1Function.rigidPull_toFun,
    H1Function.rigidPull_toFun, hv]
  change η (e (matVecMul R (y + x))) * u.toFun (matVecMul R (y + x)) = _
  rw [he]

/-- `s^{-2s/(1-s-t)}`, which CoarseGraining carries and ABK26 does not, is absorbed into the
constant when `t ≤ 1/2`. -/
private theorem rpow_neg_le_of_le_half {s t : ℝ} (hs : 0 < s) (ht : t ≤ 1 / 2)
    (hst : s + t < 1) :
    s ^ (-(2 * s / (1 - s - t))) ≤ (81 : ℝ) ^ (2 + 4 * s / (1 - s - t)) := by
  have hσ : 0 < 1 - s - t := by linarith
  have hq : 0 ≤ 4 * s / (1 - s - t) := div_nonneg (by linarith) hσ.le
  rcases le_or_gt s (1 / 4) with h | h
  · have h1 : s ^ (-(2 * s / (1 - s - t))) ≤ Real.exp 8 := by
      rw [Real.rpow_def_of_pos hs, Real.exp_le_exp]
      have hlog : -(s * Real.log s) ≤ 1 := by
        have := Real.one_sub_inv_le_log_of_pos hs
        have h2 := mul_le_mul_of_nonneg_left this hs.le
        rw [mul_sub, mul_inv_cancel₀ hs.ne'] at h2
        linarith
      rw [show Real.log s * -(2 * s / (1 - s - t)) =
        2 * -(s * Real.log s) / (1 - s - t) by ring, div_le_iff₀ hσ]
      linarith
    refine h1.trans ?_
    have h81 : Real.exp 8 ≤ (81 : ℝ) ^ (2 : ℝ) := by
      have h3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
      have h4 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 8
      rw [← Real.exp_nat_mul] at h4
      norm_num at h4 ⊢
      exact h4
    exact h81.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  · rw [Real.rpow_neg hs.le, ← Real.inv_rpow hs.le]
    have h4 : s⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ hs (by norm_num)]
      linarith
    refine (Real.rpow_le_rpow (inv_nonneg.2 hs.le) h4 (by positivity)).trans ?_
    refine (Real.rpow_le_rpow (by norm_num) (by norm_num : (4 : ℝ) ≤ 81) (by positivity)).trans ?_
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have : 2 * s / (1 - s - t) ≤ 4 * s / (1 - s - t) :=
      div_le_div_of_nonneg_right (by linarith) hσ.le
    linarith

private theorem normalizedL2Sq_rigidPull (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x : Vec d) (l : ℤ) (f : Vec d → ℝ) :
    volumeAverage (openCubeSet (originCube d l)) (fun y ↦ f (matVecMul R (y + x))) =
      volumeAverage (rotCube R x l) f := by
  have h := preimage_rigid_rotCube hR x 0 l
  rw [add_zero, cube_zero_eq] at h
  rw [← h, volumeAverage_comp_rigid hR]

/-- The core of the Caccioppoli inequality in the coordinates of `□_l`. -/
theorem preimage_core (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (x z : Vec d) (l : ℤ) :
    (fun y ↦ matVecMul R (y + x)) ⁻¹' (rotCube R x l ∩ rotCube R (x + z) (l - 2)) =
      caccioppoliCoreSet (originCube d l) z := by
  have h := preimage_rigid_rotCube hR x 0 l
  rw [add_zero, cube_zero_eq] at h
  rw [Set.preimage_inter, h, preimage_rigid_rotCube hR, ← openCubeAtScale_eq_cube]
  rfl

/-- ABK26 Proposition 2.9 on `R(x + □_l)`, for `t ≤ 1/2`. -/
theorem exists_caccioppoli_rotCube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x l) a →
      ∀ s t : ℝ, 0 < s → 0 < t → t ≤ 1 / 2 → s + t < 1 →
      ∀ z ∈ openCubeSet (originCube d l), ∀ u : H1Function (rotCube R x l),
        IsDivFormWeakSolutionOn a (rotCube R x l) u 0 →
        Ch01.LocalizedZeroTraceFunctionOn (rotCube R x l) (rotCube R (x + z) (l - 1)) u.toFun →
        volumeAverage (rotCube R x l ∩ rotCube R (x + z) (l - 2))
            (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) ≤
          (C / (1 - s - t)) ^ (2 + 4 * s / (1 - s - t)) *
            (upperEllipticity s (.finite 1) R x l a /
              lowerEllipticity t (.finite 1) R x l a) ^ (s / (1 - s - t)) *
            upperEllipticity s (.finite 1) R x l a * (3 : ℝ) ^ (-2 * (l : ℝ)) *
            volumeAverage (rotCube R x l) (fun y ↦ u.toFun y ^ 2) := by
  obtain ⟨C, hC, H, -⟩ := (coarseCaccioppoliTheory d).exists_constant
  refine ⟨81 * C, by positivity, fun R hR x l a ha s t hs ht ht2 hst z hz u hu htr ↦ ?_⟩
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  have hσ : 0 < 1 - s - t := by linarith
  let D : BoundaryCaccioppoliDatum (originCube d l) F z :=
    { toH1 := H1Function.rigidPull hR x l u
      isHarmonic := ⟨⟨H1Function.rigidPull hR x l u, rfl⟩, fun φ ↦ by
        refine ((forcedCubeSolutionRigidPull hR hF hu).weakSolution φ).trans ?_
        refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
        have h0 : rigidPullVec R x (0 : Vec d → Vec d) y = 0 := Matrix.mulVec_zero _
        simp [h0, vecDot]⟩
      zeroTraceOnBoundaryPatch := localizedZeroTrace_rigidPull hR htr }
  have h := H D hs ht hst hz
  have hE : boundaryCaccioppoliCoreEnergy D = volumeAverage
      (rotCube R x l ∩ rotCube R (x + z) (l - 2))
      (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) := by
    have := localizedCoeffEnergyValue_rigidPull hR hF u
      (V := rotCube R x l ∩ rotCube R (x + z) (l - 2))
      (by rw [preimage_core hR]; exact Set.inter_subset_left)
    rwa [preimage_core hR] at this
  have hL2 : boundaryCaccioppoliParentL2Sq D =
      volumeAverage (rotCube R x l) (fun y ↦ u.toFun y ^ 2) := by
    rw [← normalizedL2Sq_rigidPull hR]
    exact congrArg (volumeAverage _) (funext fun y ↦ by
      change (H1Function.rigidPull hR x l u).toFun y ^ 2 = _
      rw [H1Function.rigidPull_toFun])
  rw [hE, boundaryCaccioppoliRHS, hL2] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ ?_)
  swap
  · exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
      (integral_nonneg fun y ↦ sq_nonneg _)
  have h1adm : (Ch02.MultiscaleExponent.finite 1).IsAdmissible := by
    norm_num [Ch02.MultiscaleExponent.IsAdmissible]
  have hlam : 0 < Ch02.lambdaSq (originCube d l) t (.finite 1) F :=
    Ch02.lambdaSq_pos _ _ ht h1adm
  have hLam : 0 ≤ Ch02.LambdaSq (originCube d l) s (.finite 1) F :=
    Ch02.LambdaSq_nonneg _ _ hs h1adm
  rw [upperEllipticity_eq hF, lowerEllipticity_eq hF]
  unfold caccioppoliPrefactor Ch02.ThetaRatio Ch02.LambdaS Ch02.lambdaS
  simp only [Real.rpow_eq_pow]
  have hconst : (C / (1 - s - t)) ^ (2 + 4 * s / (1 - s - t)) *
        s ^ (-(2 * s / (1 - s - t))) ≤
      (81 * C / (1 - s - t)) ^ (2 + 4 * s / (1 - s - t)) := by
    rw [show 81 * C / (1 - s - t) = 81 * (C / (1 - s - t)) by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 81) (div_nonneg hC.le hσ.le),
      mul_comm ((81 : ℝ) ^ _)]
    exact mul_le_mul_of_nonneg_left (rpow_neg_le_of_le_half hs ht2 hst)
      (Real.rpow_nonneg (div_nonneg hC.le hσ.le) _)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    hconst (Real.rpow_nonneg (div_nonneg hLam hlam.le) _)) hLam)
    (Real.rpow_nonneg three_pos.le _)

/-- ABK26 Lemma 2.12, (2.91), with boundary datum zero, on `R(x + □_l)`. -/
theorem exists_caccioppoli_forced_rotCube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x l) a →
      ∀ s t : ℝ, 0 < s → s < 1 → 0 < t → t < 1 / 2 → s + t < 1 →
      ∀ g : Vec d → Vec d, MemVectorL2 (rotCube R x l) g →
        fracSeminorm (2 * t) (rotCube R x l) g ≠ ∞ →
      ∀ z ∈ openCubeSet (originCube d l), ∀ u : H1Function (rotCube R x l),
        IsDivFormWeakSolutionOn a (rotCube R x l) u g →
        Ch01.LocalizedZeroTraceFunctionOn (rotCube R x l) (rotCube R (x + z) (l - 1)) u.toFun →
        volumeAverage (rotCube R x l ∩ rotCube R (x + z) (l - 2))
            (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) ≤
          (C / (1 - s - t)) ^ (2 + 4 * s / (1 - s - t)) *
            (upperEllipticity s (.finite 1) R x l a /
              lowerEllipticity t (.finite 1) R x l a) ^ ((1 - t) / (1 - s - t)) *
            (lowerEllipticity t (.finite 1) R x l a * (3 : ℝ) ^ (-2 * (l : ℝ)) *
                volumeAverage (rotCube R x l) (fun y ↦ u.toFun y ^ 2) +
              (1 - 2 * t)⁻¹ * t ^ (-11 : ℝ) * (lowerEllipticity t (.finite 1) R x l a)⁻¹ *
                ((3 : ℝ) ^ (2 * t * l) *
                  (fracSeminorm (2 * t) (rotCube R x l) g).toReal) ^ 2) := by
  obtain ⟨C, hC, H⟩ := (coarseCaccioppoliRHSTheory (d := d)).exists_constant
  obtain ⟨K, hK, HK⟩ := exists_forceBesov_rigidPull d
  refine ⟨81 * C * (1 + K), by positivity,
    fun R hR x l a ha s t hs hs1 ht ht2 hst g hg hfin z hz u hu htr ↦ ?_⟩
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  obtain ⟨hreg, hsemi⟩ := HK R hR x l (2 * t) (by linarith) (by linarith) g hg hfin _ (.inr rfl)
  have hσ : 0 < 1 - s - t := by linarith
  let D : BoundaryForcedCaccioppoliDatum (originCube d l) F z (fun y ↦ -rigidPullVec R x g y) :=
    { toH1 := H1Function.rigidPull hR x l u
      weakSolution := (forcedCubeSolutionRigidPull hR hF hu).weakSolution
      zeroTraceOnBoundaryPatch := localizedZeroTrace_rigidPull hR htr }
  have h := H D hs hs1 ht ht2 hst hz hreg
  have hE : boundaryForcedCaccioppoliCoreEnergy D = volumeAverage
      (rotCube R x l ∩ rotCube R (x + z) (l - 2))
      (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) := by
    have := localizedCoeffEnergyValue_rigidPull hR hF u
      (V := rotCube R x l ∩ rotCube R (x + z) (l - 2))
      (by rw [preimage_core hR]; exact Set.inter_subset_left)
    rwa [preimage_core hR] at this
  have hL2 : boundaryForcedCaccioppoliParentL2Sq D =
      volumeAverage (rotCube R x l) (fun y ↦ u.toFun y ^ 2) := by
    rw [← normalizedL2Sq_rigidPull hR]
    exact congrArg (volumeAverage _) (funext fun y ↦ by
      change (H1Function.rigidPull hR x l u).toFun y ^ 2 = _
      rw [H1Function.rigidPull_toFun])
  rw [hE, boundaryCaccioppoliWithRHSRHS, hL2] at h
  have h1adm : (Ch02.MultiscaleExponent.finite 1).IsAdmissible := by
    norm_num [Ch02.MultiscaleExponent.IsAdmissible]
  have hlam : 0 < Ch02.lambdaSq (originCube d l) t (.finite 1) F :=
    Ch02.lambdaSq_pos _ _ ht h1adm
  have hLam : 0 ≤ Ch02.LambdaSq (originCube d l) s (.finite 1) F :=
    Ch02.LambdaSq_nonneg _ _ hs h1adm
  have hL0 : 0 ≤ volumeAverage (rotCube R x l) (fun y ↦ u.toFun y ^ 2) :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun y ↦ sq_nonneg _)
  have hsemi0 : 0 ≤ scaleNormalizedPositiveBesovVectorSeminormTwo (originCube d l) (2 * t)
      (fun y ↦ -rigidPullVec R x g y) :=
    cubeBesovPositiveVectorSeminormTwo_nonneg_of_bddAbove _ _ _ hreg.partialSeminorms_bddAbove
  refine h.trans ?_
  rw [upperEllipticity_eq hF, lowerEllipticity_eq hF]
  unfold caccioppoliWithRHSPrefactor Ch02.ThetaRatio Ch02.LambdaS Ch02.lambdaS
  simp only [Real.rpow_eq_pow, Real.rpow_neg_one]
  set lam := Ch02.lambdaSq (originCube d l) t (.finite 1) F
  set Lam := Ch02.LambdaSq (originCube d l) s (.finite 1) F
  set L := volumeAverage (rotCube R x l) (fun y ↦ u.toFun y ^ 2)
  set S := scaleNormalizedPositiveBesovVectorSeminormTwo (originCube d l) (2 * t)
    (fun y ↦ -rigidPullVec R x g y)
  set G := (3 : ℝ) ^ (2 * t * l) * (fracSeminorm (2 * t) (rotCube R x l) g).toReal
  clear_value lam Lam L S G
  set e := 2 + 4 * s / (1 - s - t) with he
  have he2 : 2 ≤ e := le_add_of_nonneg_right (div_nonneg (by linarith) hσ.le)
  have hconst : (C / (1 - s - t)) ^ e * s ^ (-(2 * s / (1 - s - t))) * (1 + K) ^ 2 ≤
      (81 * C * (1 + K) / (1 - s - t)) ^ e := by
    have h1 : (1 + K) ^ 2 ≤ (1 + K) ^ e := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) he2
    rw [show 81 * C * (1 + K) / (1 - s - t) = 81 * (C / (1 - s - t)) * (1 + K) by ring,
      Real.mul_rpow (mul_nonneg (by norm_num) (div_nonneg hC.le hσ.le)) (by positivity),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 81) (div_nonneg hC.le hσ.le),
      mul_comm ((81 : ℝ) ^ e)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (rpow_neg_le_of_le_half hs ht2.le hst) (Real.rpow_nonneg (div_nonneg hC.le hσ.le) _)) h1
      (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg (div_nonneg hC.le hσ.le) _)
        (Real.rpow_nonneg (by norm_num) _))
  have h2t : 0 < 1 - 2 * t := by linarith
  have ht8 : t ^ (-8 : ℝ) ≤ t ^ (-11 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ht (by linarith) (by norm_num)
  have h3 : 0 ≤ (3 : ℝ) ^ (-2 * (((originCube d l).scale : ℤ) : ℝ)) :=
    Real.rpow_nonneg three_pos.le _
  have hmain : lam * (3 : ℝ) ^ (-2 * (l : ℝ)) * L +
        t ^ (-8 : ℝ) / (1 - 2 * t) * lam⁻¹ * S ^ 2 ≤
      (1 + K) ^ 2 * (lam * (3 : ℝ) ^ (-2 * (l : ℝ)) * L +
        (1 - 2 * t)⁻¹ * t ^ (-11 : ℝ) * lam⁻¹ * G ^ 2) := by
    have hA : 0 ≤ lam * (3 : ℝ) ^ (-2 * (l : ℝ)) * L :=
      mul_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg three_pos.le _)) hL0
    have hB : 0 ≤ (1 - 2 * t)⁻¹ * t ^ (-11 : ℝ) * lam⁻¹ * G ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 h2t.le) (Real.rpow_nonneg ht.le _))
        (inv_nonneg.2 hlam.le)) (sq_nonneg _)
    rw [mul_add]
    refine add_le_add (le_mul_of_one_le_left hA (one_le_pow₀ (by linarith))) ?_
    have hS : S ^ 2 ≤ (1 + K) ^ 2 * G ^ 2 := by
      have hG : 0 ≤ K * G := le_trans hsemi0 hsemi
      have hG0 : 0 ≤ G := nonneg_of_mul_nonneg_right hG hK
      rw [← mul_pow]
      exact pow_le_pow_left₀ hsemi0 (hsemi.trans
        (mul_le_mul_of_nonneg_right (by linarith) hG0)) 2
    calc t ^ (-8 : ℝ) / (1 - 2 * t) * lam⁻¹ * S ^ 2
        ≤ t ^ (-11 : ℝ) / (1 - 2 * t) * lam⁻¹ * ((1 + K) ^ 2 * G ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht8 h2t.le)
            (inv_nonneg.2 hlam.le)) hS (sq_nonneg _)
            (mul_nonneg (div_nonneg (Real.rpow_nonneg ht.le _) h2t.le) (inv_nonneg.2 hlam.le))
      _ = (1 + K) ^ 2 * ((1 - 2 * t)⁻¹ * t ^ (-11 : ℝ) * lam⁻¹ * G ^ 2) := by ring
  have hscale : (((originCube d l).scale : ℤ) : ℝ) = (l : ℝ) := rfl
  rw [hscale]
  have hΘ : 0 ≤ (Lam / lam) ^ ((1 - t) / (1 - s - t)) :=
    Real.rpow_nonneg (div_nonneg hLam hlam.le) _
  have hP : 0 ≤ (C / (1 - s - t)) ^ e * s ^ (-(2 * s / (1 - s - t))) :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg hC.le hσ.le) _) (Real.rpow_nonneg hs.le _)
  have hX : 0 ≤ lam * (3 : ℝ) ^ (-2 * (l : ℝ)) * L +
      (1 - 2 * t)⁻¹ * t ^ (-11 : ℝ) * lam⁻¹ * G ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg hlam.le (Real.rpow_nonneg three_pos.le _)) hL0)
      (mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 h2t.le) (Real.rpow_nonneg ht.le _))
        (inv_nonneg.2 hlam.le)) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left hmain (mul_nonneg hP hΘ)).trans ?_
  refine le_of_eq_of_le (show _ = ((C / (1 - s - t)) ^ e * s ^ (-(2 * s / (1 - s - t))) *
    (1 + K) ^ 2) * (Lam / lam) ^ ((1 - t) / (1 - s - t)) *
    (lam * (3 : ℝ) ^ (-2 * (l : ℝ)) * L +
      (1 - 2 * t)⁻¹ * t ^ (-11 : ℝ) * lam⁻¹ * G ^ 2) by ring) ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hΘ) hX

private theorem sqrt_inv_one_sub_rpow_le {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    Real.sqrt (1 - (3 : ℝ) ^ (-s))⁻¹ ≤ 2 * s⁻¹ := by
  have h3 : (3 : ℝ) ^ (-s) ≤ 1 - 2 / 3 * s := by
    have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 hs1.le) hs.le zero_le_one
      (by norm_num : (0 : ℝ) ≤ 3⁻¹) (sub_add_cancel 1 s)
    rw [Real.one_rpow, one_mul, Real.inv_rpow three_pos.le, ← Real.rpow_neg three_pos.le] at h
    linarith
  have hpos : 0 < 2 / 3 * s := by positivity
  rw [Real.sqrt_le_left (by positivity)]
  refine (inv_anti₀ hpos (by linarith)).trans ?_
  have hs2 : s⁻¹ ≤ s⁻¹ ^ 2 := le_self_pow₀ ((one_le_inv₀ hs).2 hs1.le) two_ne_zero
  have h0 : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
  rw [mul_inv, mul_pow]
  norm_num
  rw [inv_pow] at hs2
  nlinarith

private theorem cubeLpNorm_two_eq (Q : TriadicCube d) {f : Vec d → ℝ}
    (hf : MemLp f 2 (volume.restrict (openCubeSet Q))) :
    cubeLpNorm Q 2 f = Real.sqrt (volumeAverage (openCubeSet Q) fun x ↦ f x ^ 2) := by
  have hmem : MemLp f 2 (normalizedCubeMeasure Q) :=
    Ch01.Legacy.memLp_normalizedCubeMeasure_of_memScalarL2_cubeSet Q (by
      unfold MemScalarL2 volumeMeasureOn
      rwa [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet])
  have havg : ∀ h : Vec d → ℝ, volumeAverage (openCubeSet Q) h = cubeAverage Q h := fun h ↦ by
    rw [cubeAverage, volumeAverage, volume_openCubeSet_toReal,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  rw [cubeLpNorm, hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity), havg, cubeAverage_eq_integral_normalizedCubeMeasure,
    Real.sqrt_eq_rpow]
  norm_num

/-- ABK26 Lemma C.2, (C.17), for `p = 2` and the whole cube:
`M(Q;u) ≤ C s^{-1} 3^{(s-1)l} [∇u]_{B^{s-1}_{2,2}(Q)}`. -/
theorem exists_cubeOscillation_le_besovNegSeminorm (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (s : ℝ), 0 < s → s < 1 → ∀ u : H1Function (rotCube R x l),
        ENNReal.ofReal (cubeOscillation (rotCube R x l) l u.toFun) ≤
          ENNReal.ofReal (C * s⁻¹ * (3 : ℝ) ^ ((s - 1) * l)) *
            besovNegSeminorm (1 - s) R x l u.grad := by
  set K : ℝ := fullVectorPoincareCubeConstant (originCube d 0) with hKdef
  have hK : 0 ≤ K := fullVectorPoincareCubeConstant_nonneg _
  set D : ℝ := (K * (3 : ℝ) ^ ((d : ℝ) + 1)) * (d : ℝ) with hDdef
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hK (Real.rpow_nonneg three_pos.le _))
    (Nat.cast_nonneg _)
  refine ⟨2 * D + 1, by linarith, fun R hR x l s hs hs1 u ↦ ?_⟩
  have h3 : 0 < (3 : ℝ) ^ ((s - 1) * l) := Real.rpow_pos_of_pos three_pos _
  have hpos : 0 < (2 * D + 1) * s⁻¹ * (3 : ℝ) ^ ((s - 1) * l) :=
    mul_pos (mul_pos (by linarith) (inv_pos.2 hs)) h3
  rcases eq_or_ne (besovNegSeminorm (1 - s) R x l u.grad) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (by simpa using hpos)]
    exact le_top
  set B := (besovNegSeminorm (1 - s) R x l u.grad).toReal with hBdef
  set u' := H1Function.rigidPull hR x l u with hu'
  have hgrad : u'.grad = rigidPullVec R x u.grad :=
    funext fun y ↦ H1Function.rigidPull_grad hR x l u y
  have hpartial : cubeBesovNegativeVectorSeminormTwo (originCube d l) (1 - s) u'.grad ≤
      (3 : ℝ) ^ ((s - 1) * l) * B := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨N, rfl⟩
    have h := ofReal_partial_le_besovNegSeminorm (1 - s) l u'.grad N
    rw [hgrad, besovNegSeminorm_rigidPullVec hR (1 - s) x l u.grad_memVectorL2] at h
    have h' := ENNReal.toReal_mono htop h
    rw [ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg three_pos.le _)
      (show 0 ≤ cubeBesovNegativeVectorPartialSeminormTwo (originCube d l) (1 - s) N
        (rigidPullVec R x u.grad) from Real.sqrt_nonneg _)), ← hBdef, ← hgrad] at h'
    have hinv : (3 : ℝ) ^ ((s - 1) * l) = ((3 : ℝ) ^ ((1 - s) * l))⁻¹ := by
      rw [← Real.rpow_neg three_pos.le]
      congr 1
      ring
    rw [hinv, le_inv_mul_iff₀ (Real.rpow_pos_of_pos three_pos _)]
    exact h'
  have hmain := cubeBesovScaleWeight_one_mul_cubeLpNorm_fluctuation_le_grad_negativeBesovTwo
    (originCube d l) (t := (1 - s) / 2) u' (by linarith) (by linarith)
  have hconst : Ch01.Legacy.fullVectorPoincareConstant (originCube d l) = K := by
    rw [hKdef]
    change fullVectorPoincareCubeConstant (originCube d l) = _
    rw [fullVectorPoincareCubeConstant_eq_dimensionConstant,
      fullVectorPoincareCubeConstant_eq_dimensionConstant (originCube d 0)]
  have h2t : 2 * ((1 - s) / 2) = 1 - s := by ring
  have hexp : -2 * (1 / 2 - (1 - s) / 2) = -s := by ring
  rw [hconst, h2t, hexp, Real.rpow_eq_pow] at hmain
  have hweight : cubeBesovScaleWeight 1 (originCube d l) = (3 : ℝ) ^ (-l) := by
    rw [cubeBesovScaleWeight, cubeScaleFactor, Real.rpow_neg_one, zpow_neg]
    rfl
  have hfl : cubeLpNorm (originCube d l) 2 (cubeFluctuation (originCube d l) fun y ↦ u' y) =
      normalizedL2On (rotCube R x l) fun z ↦ u.toFun z - volumeAverage (rotCube R x l) u.toFun := by
    have havg : cubeAverage (originCube d l) (fun y ↦ u' y) =
        volumeAverage (rotCube R x l) u.toFun := by
      rw [← normalizedL2Sq_rigidPull hR, cubeAverage, volumeAverage, volume_openCubeSet_toReal,
        volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
      refine congrArg _ (integral_congr_ae (.of_forall fun y ↦ ?_))
      exact H1Function.rigidPull_toFun hR x l u y
    have hmem : MemLp (cubeFluctuation (originCube d l) fun y ↦ u' y) 2
        (volume.restrict (openCubeSet (originCube d l))) := by
      have : IsFiniteMeasure (volume.restrict (openCubeSet (originCube d l))) :=
        isFiniteMeasure_restrict.2 (volume_openCubeSet_lt_top _).ne
      exact u'.memL2.sub (memLp_const _)
    rw [cubeLpNorm_two_eq _ hmem, normalizedL2On,
      ← normalizedL2Sq_rigidPull hR x l fun z ↦
        (u.toFun z - volumeAverage (rotCube R x l) u.toFun) ^ 2]
    refine congrArg (fun f ↦ Real.sqrt (volumeAverage _ f)) (funext fun y ↦ ?_)
    rw [cubeFluctuation, havg]
    exact congrArg (fun w ↦ (w - _) ^ 2) (H1Function.rigidPull_toFun hR x l u y)
  rw [hweight, hfl] at hmain
  rw [← ENNReal.ofReal_toReal htop, ← hBdef, ← ENNReal.ofReal_mul hpos.le]
  refine ENNReal.ofReal_le_ofReal (hmain.trans ?_)
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hsq := sqrt_inv_one_sub_rpow_le hs hs1
  have hCconst : K * (3 : ℝ) ^ ((d : ℝ) + 1) *
        ((d : ℝ) * Real.sqrt (1 - (3 : ℝ) ^ (-s))⁻¹) ≤ (2 * D + 1) * s⁻¹ := by
    have h0 : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
    calc K * (3 : ℝ) ^ ((d : ℝ) + 1) * ((d : ℝ) * Real.sqrt (1 - (3 : ℝ) ^ (-s))⁻¹)
        = D * Real.sqrt (1 - (3 : ℝ) ^ (-s))⁻¹ := by rw [hDdef]; ring
      _ ≤ D * (2 * s⁻¹) := mul_le_mul_of_nonneg_left hsq hD
      _ ≤ (2 * D + 1) * s⁻¹ := by nlinarith only [h0]
  refine (mul_le_mul hCconst hpartial ?_ (mul_nonneg (by linarith) (inv_nonneg.2 hs.le))).trans_eq
    (by ring)
  exact (Real.sqrt_nonneg _).trans (le_csSup
    (cubeBesovNegativeVectorPartialSeminormTwo_bddAbove_of_memLp (originCube d l) (by linarith) _
      (memLp_normalizedCubeMeasure_of_memVectorL2_cubeSet _ (by
        have h := u'.grad_memVectorL2
        unfold MemVectorL2 volumeMeasureOn at h ⊢
        rwa [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet])))
    (Set.mem_range_self 0))

end AnomalousScaling
