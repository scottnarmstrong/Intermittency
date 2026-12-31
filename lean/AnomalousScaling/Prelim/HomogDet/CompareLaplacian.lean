module

public import AnomalousScaling.Prelim.HomogDet.CompareNorms
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Prelim.HomogDet.Compare
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.ErrorSubcube
import Algsuperdiff.Section3.Provider.ErrorComparison.Monotonicity
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Homogenization.Book.Ch02.Theorems.HomogenizationError
import Homogenization.Book.Ch03.ABK26.FluxComparisonCZ
import Homogenization.Book.Ch03.Theorems.FluxResponse
import Homogenization.Multiscale.NormalizedDomainCube
import Homogenization.Sobolev.Fractional.EuclideanWspSmoothDualBesovBound

/-!
# Comparison with the Laplacian on a rotated cube

AZ Lemma `l.pre.homog`(d) (`05:99`): ABK26 Proposition 2.21, (2.121), for a field which is
uniformly elliptic on `Q = R(x + □_l)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch03
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Section3.Provider.ErrorComparison
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ} {R : Mat d}

/-- The library's `B^{-s}_{2,2}` seminorm is at most `3^{sm}` times the scale-normalized
`B^{-s}_{2,1}` norm. -/
private theorem besovESeminorm_two_le_one {Q : TriadicCube d} (s : FractionalOrder)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) (hF : MemVectorL2 (openCubeSet Q) F.toField) :
    ABK26.cubeEuclideanNegativeBesovESeminorm Q s FiniteLpExponent.two F ≤
      ENNReal.ofReal ((3 : ℝ) ^ (s.1 * Q.scale) *
        scaleNormalizedNegativeBesovVectorNorm Q s.1 (.finite 1) F.toField) := by
  set D : ℕ → ℝ := fun j ↦ negativeBesovVectorDepthSeminorm Q s.1 F.toField j with hD
  have hav : ∀ j, 0 ≤ negativeBesovVectorDepthAverage Q F.toField j := fun j ↦
    descendantsAverage_nonneg _ _ _ fun P _ ↦ vecNormSq_nonneg _
  have hD0 : ∀ j, 0 ≤ D j := fun j ↦
    mul_nonneg (Real.rpow_nonneg three_pos.le _) (Real.sqrt_nonneg _)
  have hpartial : ∀ N, negativeBesovVectorPartialNormFinite Q s.1 1 N F.toField =
      ∑ j ∈ Finset.range (N + 1), D j := fun N ↦ by
    unfold negativeBesovVectorPartialNormFinite
    simp only [Real.rpow_eq_pow, Real.rpow_one, div_one, hD]
  have hbdd : BddAbove (Set.range fun N : ℕ ↦
      negativeBesovVectorPartialNormFinite Q s.1 1 N F.toField) := by
    have hs2 : 0 < s.1 / 2 := by linarith [s.2.1]
    obtain ⟨K, hK⟩ := cubeBesovNegativeVectorPartialSeminormTwo_bddAbove_of_memLp Q hs2 F.toField
      (memLp_normalizedCubeMeasure_of_memVectorL2_cubeSet _ (by
        unfold MemVectorL2 volumeMeasureOn at hF ⊢
        rwa [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]))
    set r : ℝ := (3 : ℝ) ^ (-(s.1 / 2)) with hr
    have hr0 : 0 ≤ r := Real.rpow_nonneg three_pos.le _
    have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hterm : ∀ j, D j ≤ r ^ j * K := fun j ↦ by
      have h1 : cubeBesovNegativeVectorDepthSeminorm Q (s.1 / 2) F.toField j ≤ K := by
        refine le_trans ?_ (hK ⟨j, rfl⟩)
        unfold cubeBesovNegativeVectorPartialSeminormTwo
        refine Real.le_sqrt_of_sq_le ?_
        exact Finset.single_le_sum (f := fun i ↦
          cubeBesovNegativeVectorDepthSeminorm Q (s.1 / 2) F.toField i ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.self_mem_range_succ j)
      have h2 : D j = r ^ j * cubeBesovNegativeVectorDepthSeminorm Q (s.1 / 2) F.toField j := by
        change (3 : ℝ) ^ (-s.1 * (j : ℝ)) * Real.sqrt _ =
          r ^ j * ((3 : ℝ) ^ (-(s.1 / 2) * (j : ℝ)) * Real.sqrt _)
        rw [hr, ← mul_assoc, ← Real.rpow_mul_natCast three_pos.le, ← Real.rpow_add three_pos]
        congr 2
        ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hr0 _)
    have hK0 : 0 ≤ K := (Real.sqrt_nonneg _).trans (hK ⟨0, rfl⟩)
    refine ⟨(1 - r)⁻¹ * K, ?_⟩
    rintro _ ⟨N, rfl⟩
    change negativeBesovVectorPartialNormFinite Q s.1 1 N F.toField ≤ _
    rw [hpartial]
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK0
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hr0 _
  set T := scaleNormalizedNegativeBesovVectorNorm Q s.1 (.finite 1) F.toField with hT
  have hTle : ∀ N, ∑ j ∈ Finset.range (N + 1), D j ≤ T := fun N ↦ by
    rw [← hpartial]
    exact le_csSup hbdd ⟨N, rfl⟩
  have hT0 : 0 ≤ T := le_trans (Finset.sum_nonneg fun j _ ↦ hD0 j) (hTle 0)
  have h3 : 0 ≤ (3 : ℝ) ^ (s.1 * Q.scale) := Real.rpow_nonneg three_pos.le _
  have hp : (FiniteLpExponent.two.exponent).toReal = 2 := by
    change (2 : ℝ≥0∞).toReal = 2
    exact ENNReal.toReal_ofNat 2
  rw [ABK26.cubeEuclideanNegativeBesovESeminorm_eq_tsum_depthEnergy, hp]
  have hsum : ∑' j, ABK26.cubeEuclideanNegativeBesovDepthEnergy Q s FiniteLpExponent.two F j ≤
      ENNReal.ofReal (((3 : ℝ) ^ (s.1 * Q.scale) * T) ^ 2) := by
    have hterm : ∀ j, ABK26.cubeEuclideanNegativeBesovDepthEnergy Q s FiniteLpExponent.two F j ≤
        ENNReal.ofReal (((3 : ℝ) ^ (s.1 * Q.scale) * D j) ^ 2) := by
      intro j
      have hk : Q.scale - (j : ℤ) ≤ Q.scale := by lia
      have hdesc : descendantsAtScale Q (Q.scale - (j : ℤ)) = descendantsAtDepth Q j := by
        rw [descendantsAtScale_eq_descendantsAtDepth Q hk]
        congr 1
        lia
      have hcard : (0 : ℝ) < (descendantsAtDepth Q j).card :=
        Nat.cast_pos.2 (Finset.card_pos.2 (descendantsAtDepth_nonempty _ _))
      have hweight : Real.rpow 3 (s.1 * 2 * (((Q.scale - (j : ℤ) : ℤ)) : ℝ)) =
          ((3 : ℝ) ^ (s.1 * Q.scale) * (3 : ℝ) ^ (-s.1 * (j : ℝ))) ^ 2 := by
        rw [Real.rpow_eq_pow, ← Real.rpow_add three_pos, ← Real.rpow_mul_natCast three_pos.le]
        congr 1
        push_cast
        ring
      have hnorm : ∀ P : TriadicCube d, ‖cubeAverageVec P F.toField‖ ^ 2 ≤
          vecNormSq (cubeAverageVec P F.toField) := fun P ↦ by
        have h : ‖cubeAverageVec P F.toField‖ ≤ Ch02.vecNorm (cubeAverageVec P F.toField) := by
          refine (pi_norm_le_iff_of_nonneg (Ch02.vecNorm_nonneg _)).2 fun i ↦ ?_
          rw [Real.norm_eq_abs]
          refine abs_le_of_sq_le_sq ?_ (Ch02.vecNorm_nonneg _)
          rw [Ch02.vecNorm_sq_eq_vecNormSq, sq]
          exact Finset.single_le_sum (f := fun i ↦
            cubeAverageVec P F.toField i * cubeAverageVec P F.toField i)
            (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
        rw [← Ch02.vecNorm_sq_eq_vecNormSq]
        exact pow_le_pow_left₀ (norm_nonneg _) h 2
      have hsumle : (descendantsAtScale Q (Q.scale - (j : ℤ))).attach.sum (fun P ↦
            ENNReal.ofReal ‖cubeAverageVec P.1 F.toField‖ ^
              (FiniteLpExponent.two.exponent).toReal) ≤
          ENNReal.ofReal (∑ P ∈ descendantsAtDepth Q j,
            vecNormSq (cubeAverageVec P F.toField)) := by
        rw [Finset.sum_attach (descendantsAtScale Q (Q.scale - (j : ℤ))) fun P ↦
          ENNReal.ofReal ‖cubeAverageVec P F.toField‖ ^
            (FiniteLpExponent.two.exponent).toReal, hdesc,
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ vecNormSq_nonneg _]
        refine Finset.sum_le_sum fun P _ ↦ ?_
        rw [hp, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hnorm P)
      unfold ABK26.cubeEuclideanNegativeBesovDepthEnergy
      refine (mul_le_mul_right hsumle _).trans_eq ?_
      have hDsq : D j ^ 2 = ((3 : ℝ) ^ (-s.1 * (j : ℝ))) ^ 2 *
          (((descendantsAtDepth Q j).card : ℝ)⁻¹ *
            ∑ P ∈ descendantsAtDepth Q j, vecNormSq (cubeAverageVec P F.toField)) := by
        change ((3 : ℝ) ^ (-s.1 * (j : ℝ)) *
          Real.sqrt (negativeBesovVectorDepthAverage Q F.toField j)) ^ 2 = _
        rw [mul_pow, Real.sq_sqrt (hav j)]
        rfl
      rw [hp, hweight, hdesc, ← ENNReal.ofReal_natCast (descendantsAtDepth Q j).card,
        ← ENNReal.ofReal_inv_of_pos hcard, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (inv_nonneg.2 hcard.le)), mul_pow _ (D j),
        hDsq]
      congr 1
      ring
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [mul_pow, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine le_trans (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hD0 j)
      (pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hD0 j) ?_ 2)
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono N.le_succ)
      fun j _ _ ↦ hD0 j) (hTle N)
  refine (ENNReal.rpow_le_rpow hsum (by norm_num)).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.rpow_two,
    ← Real.rpow_mul (mul_nonneg h3 hT0)]
  norm_num

/-- ABK26 Proposition 2.21, (2.121), on `R(x + □_l)`: comparison with `-σΔ`. -/
theorem exists_comparison_rotCube (d : ℕ) (hd : 2 ≤ d) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x l) a →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 0 < s → s < 1 → ∀ u v : H1Function (rotCube R x l),
        IsDivFormWeakSolutionOn a (rotCube R x l) u 0 →
        IsDivFormWeakSolutionOn (fun _ ↦ σ • (1 : Mat d)) (rotCube R x l) v 0 →
        (∃ w : H10Function (rotCube R x l), w.toH1Function.toFun
          =ᵐ[volume.restrict (rotCube R x l)] fun y ↦ u.toFun y - v.toFun y) →
      ∀ ψ : Vec d → Vec d, MemVectorL2 (rotCube R x l) ψ →
        fracSeminorm s (rotCube R x l) ψ ≠ ∞ →
        σ * |volumeAverage (rotCube R x l) (fun y ↦ vecDot (u.grad y - v.grad y) (ψ y))| +
            |volumeAverage (rotCube R x l)
              (fun y ↦ vecDot (matVecMul (a y) (u.grad y) - σ • v.grad y) (ψ y))| ≤
          C * s ^ (-(3 / 2) : ℝ) * Real.sqrt σ *
            homogError (s / 2) .infinity (.finite 1) R x l a σ *
            Real.sqrt (volumeAverage (rotCube R x l)
              fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) *
            (3 : ℝ) ^ (s * l) * fracFullNorm s l (rotCube R x l) ψ := by
  obtain ⟨Ccz, hCcz, Hcz⟩ := exists_fluxComparison_rotCube d hd
  set Cd := (cubeEuclideanNegativeWspSmoothDualBesovConstant d).toReal with hCd
  have hCd0 : 0 ≤ Cd := ENNReal.toReal_nonneg
  set K : ℝ := Cd * (10 * d) * 3 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨Ccz * K * 3 + 1, by positivity,
    fun R hR x l a ha σ hσ s hs hs1 u v hu hv hdiff ψ hψ hψfin ↦ ?_⟩
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  let S : FractionalOrder := ⟨s, hs, hs1⟩
  set a0 : Mat d := σ • (1 : Mat d) with ha0
  set u' := H1Function.rigidPull hR x l u with hu'
  have hugrad : u'.grad = rigidPullVec R x u.grad :=
    funext fun y ↦ H1Function.rigidPull_grad hR x l u y
  set E := Ch02.HomogenizationErrorOnCube (originCube d l) s .infinity (.finite 1) F a0 with hE
  set k : ℤ := l - 1 with hk
  have hkl : k < l := by lia
  set A0 : ConstantCoeffMatrix d :=
    { matrix := a0
      isSymm := Matrix.isSymm_one.smul σ
      lam := σ
      Lam := σ
      lam_pos := hσ
      lam_le_Lam := le_rfl
      elliptic := Homogenization.Internal.Ch02.BookCh02.isEllipticMatrix_smul_one hσ le_rfl }
    with hA0
  have hnormA0 : constantCoeffMatrixNormHalf A0 ≤ Real.sqrt σ := by
    have h : Ch02.matrixNorm A0.matrix ≤ σ := by
      change ‖Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (σ • (1 : Mat d))‖ ≤ σ
      rw [map_smul, map_one, norm_smul, Real.norm_of_nonneg hσ.le]
      exact mul_le_of_le_one_right hσ.le ContinuousLinearMap.norm_id_le
    unfold constantCoeffMatrixNormHalf
    rw [Real.rpow_eq_pow, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow (norm_nonneg _) h (by norm_num)
  -- energies and bounds on the children
  set e : Vec d → ℝ := fun y ↦
    vecDot (u'.grad y) (matVecMul (rigidPull R x a y) (u'.grad y)) with he
  set en : (Fin d → ℤ) → ℝ := fun z ↦ cubeAverage (⟨k, z⟩ : TriadicCube d) e with hen
  set B : (Fin d → ℤ) → ℝ := fun z ↦
    K * (3 : ℝ) ^ (s * k) * s⁻¹ * Real.sqrt σ * E * Real.sqrt (en z) with hB
  have hE0 : 0 ≤ E := by
    rw [hE]
    exact Ch02.HomogenizationErrorOnCube_infinity_one_nonneg _ _ _ hs
  have haver : ∀ (Q : TriadicCube d) (f : Vec d → ℝ),
      cubeAverage Q f = volumeAverage (openCubeSet Q) f := fun Q f ↦ by
    rw [cubeAverage, volumeAverage, volume_openCubeSet_toReal,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  have henergy0 : ∀ z ∈ cellIndex d k l, 0 ≤ en z := fun z hz ↦ by
    have hQ := mem_descendantsAtScale_of_cellIndex hkl.le hz
    set cQ := F.coeffOn (⟨k, z⟩ : TriadicCube d) with hcQ
    have hae : cQ.toCoeffField =ᵐ[volume.restrict (openCubeSet (⟨k, z⟩ : TriadicCube d))]
        rigidPull R x a := hF.coeffOn_aeeq hkl.le hQ
    rw [show en z = _ from haver _ _]
    refine mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae ?_)
    have hell : ∀ᵐ y ∂volume.restrict (openCubeSet (⟨k, z⟩ : TriadicCube d)),
        IsEllipticMatrix cQ.lam cQ.Lam (cQ.toCoeffField y) := cQ.aeElliptic
    filter_upwards [hae, hell] with y hy hell
    simp only [he, ← hy]
    exact le_trans (mul_nonneg hell.1.le (vecNormSq_nonneg _)) (hell.2.2.1 _)
  have hchild : ∀ z ∈ cellIndex d k l, ∀ φ : Vec d → Vec d,
      MemVectorL2 (rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) φ →
      fracSeminorm s (rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) φ ≠ ∞ →
      |volumeAverage (rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k)
          (fun y ↦ vecDot (matVecMul (a y) (u.grad y) - σ • u.grad y) (φ y))| ≤
        B z * fracFullNorm s k (rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) φ := by
    intro z hz φ hφ hφfin
    set Q : TriadicCube d := ⟨k, z⟩ with hQdef
    set w0 : Vec d := (3 : ℝ) ^ k • fun i ↦ (z i : ℝ) with hw0
    have hQ : Q ∈ descendantsAtScale (originCube d l) k :=
      mem_descendantsAtScale_of_cellIndex hkl.le hz
    have hsub : openCubeSet Q ⊆ openCubeSet (originCube d l) :=
      openCubeSet_subset_of_mem_descendantsAtScale hkl.le hQ
    have hQset : openCubeSet Q = cube w0 k := openCubeSet_eq_cube Q
    set cQ := F.coeffOn Q with hcQ
    have hcQae : cQ.toCoeffField =ᵐ[volume.restrict (openCubeSet Q)] rigidPull R x a :=
      hF.coeffOn_aeeq hkl.le hQ
    set uQ : H1Function (openCubeSet Q) := u'.restrict (isOpen_openCubeSet Q) hsub with huQ
    have huQgrad : uQ.grad = u'.grad := rfl
    have hfin : IsFiniteMeasure (volumeMeasureOn (openCubeSet Q)) :=
      isFiniteMeasure_restrict.2 (volume_openCubeSet_lt_top Q).ne
    have hfluxL2 : MemVectorL2 (openCubeSet Q)
        (fun y ↦ matVecMul (cQ.toCoeffField y) (uQ.grad y)) :=
      ABK26.memVectorL2_matVecMul_pointwiseCoeffOn_flux Q cQ uQ
    have hharmQ : IsAHarmonicGradient cQ.toCoeffField (openCubeSet Q) uQ.grad := by
      have hbig : IsAHarmonicGradient (rigidPull R x a) (openCubeSet (originCube d l))
          u'.grad := by
        refine ⟨⟨u', rfl⟩, fun φ0 ↦ ?_⟩
        refine (isDivFormWeakSolutionOn_rigidPull hR hu φ0).trans ?_
        rw [neg_eq_zero]
        refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
        have h0 : rigidPullVec R x (0 : Vec d → Vec d) y = 0 := Matrix.mulVec_zero _
        simp [h0, vecDot]
      have hflux' : MemVectorL2 (openCubeSet Q)
          (fun y ↦ matVecMul (rigidPull R x a y) (u'.grad y)) := by
        refine MemLp.ae_eq ?_ hfluxL2
        filter_upwards [hcQae] with y hy
        rw [hy, huQgrad]
      have h := hbig.restrict_of_isOpen_of_memVectorL2 (isOpen_openCubeSet _)
        (isOpen_openCubeSet Q) hsub hflux'
      exact h.of_ae_eq_coeff hcQae.symm
    let W : CubeSolution Q F := { toH1 := uQ, isHarmonic := hharmQ }
    have hfr := coarseFluxResponse_negativeBesov_le Q F A0 W hs hs1.le
    have hGmem : MemVectorL2 (openCubeSet Q) (solutionFluxDefectField Q F A0 W) := by
      refine MemLp.ae_eq (.of_forall fun y ↦ ?_)
        (hfluxL2.sub (uQ.grad_memVectorL2.const_smul σ))
      change matVecMul (cQ.toCoeffField y) (uQ.grad y) - σ • uQ.grad y =
        matVecMul (cQ.toCoeffField y - σ • (1 : Mat d)) (uQ.grad y)
      rw [sub_matVecMul]
      congr 1
      exact (congrFun (congrArg _ rfl) _).trans (matVecMul_scalarMatrix σ (uQ.grad y)).symm
    let G : CubeEuclideanLpField Q FiniteLpExponent.two :=
      { toField := solutionFluxDefectField Q F A0 W
        euclideanMemLp := ABK26.memLp_hilbertify_normalizedCube_of_memVectorL2_flux hGmem }
    set φ' := rigidPullVec R x φ with hφ'
    have hφ'mem : MemVectorL2 (openCubeSet Q) φ' := by
      refine MemLp.of_eval fun i ↦ ?_
      have h : ∀ j, MemLp (fun y ↦ φ (matVecMul R (y + x)) j) 2
          (volume.restrict (openCubeSet Q)) := fun j ↦ by
        rw [hQset]
        exact (MemLp.eval hφ j).comp_measurePreserving (measurePreserving_rigid_cube hR x w0 k)
      exact memLp_finsetSum Finset.univ fun j _ ↦ (h j).const_mul (R j i)
    have hsemi := fracSeminorm_rigidPullVec hR s x w0 k φ
    rw [← hQset] at hsemi
    have hfull := fracFullNorm_rigidPullVec hR s x w0 k φ
    rw [← hQset] at hfull
    have hpair := ofReal_abs_average_le_dualENorm (Q := Q) S G hφ'mem (hsemi ▸ hφfin)
    have hdual := cubeEuclideanNegativeWspSmoothDualENorm_le_cubeEuclideanNegativeBesovESeminorm
      d Q S FiniteLpExponent.two G
    have hbesov := besovESeminorm_two_le_one S G hGmem
    have hen0 : 0 ≤ en z := henergy0 z hz
    have havg : volumeAverage (openCubeSet Q) (fun y ↦ vecDot (G.toField y) (φ' y)) =
        volumeAverage (rotCube R (x + w0) k)
          (fun y ↦ vecDot (matVecMul (a y) (u.grad y) - σ • u.grad y) (φ y)) := by
      have e0 := volumeAverage_dot_rigidPullVec hR x w0 k
        (fun z ↦ matVecMul (a z) (u.grad z) - σ • u.grad z) φ
      rw [← hQset] at e0
      rw [← e0]
      unfold volumeAverage
      refine congrArg _ (integral_congr_ae ?_)
      filter_upwards [hcQae] with y hy
      change vecDot (matVecMul (cQ.toCoeffField y - σ • (1 : Mat d)) (uQ.grad y)) (φ' y) = _
      have h1 : matVecMul (cQ.toCoeffField y - σ • (1 : Mat d)) (uQ.grad y) =
          rigidPullVec R x (fun z ↦ matVecMul (a z) (u.grad z) - σ • u.grad z) y := by
        rw [sub_matVecMul, hy, huQgrad, hugrad]
        have h2 : matVecMul (σ • (1 : Mat d)) (rigidPullVec R x u.grad y) =
            σ • rigidPullVec R x u.grad y := matVecMul_scalarMatrix σ _
        rw [h2, matVecMul_rigidPull_rigidPullVec hR]
        change (matTranspose R).mulVec _ - σ • (matTranspose R).mulVec _ =
          (matTranspose R).mulVec _
        rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
      rw [h1]
    have henergy : solutionEnergyNorm Q F W = Real.sqrt (en z) := by
      unfold solutionEnergyNorm Ch02.variationEnergyValue
      refine congrArg Real.sqrt ?_
      change volumeAverage (openCubeSet Q) (Ch02.variationEnergyIntegrand
        (Ch02.cubeDomain Q) cQ W) = cubeAverage Q e
      rw [haver]
      unfold volumeAverage
      refine congrArg _ (integral_congr_ae ?_)
      filter_upwards [hcQae] with y hy
      change vecDot (uQ.grad y) (matVecMul (symmPart (cQ.toCoeffField y)) (uQ.grad y)) = _
      rw [vecDot_matVecMul_symmPart, hy, huQgrad]
    have hEQ : Ch02.HomogenizationErrorOnCube Q s .infinity (.finite 1) F a0 ≤ 3 * E := by
      have h := homogenizationErrorOnCube_le_of_mem_descendants F (Q := originCube d l)
        (j := 1) (show Q ∈ descendantsAtScale (originCube d l)
          ((originCube d l).scale - (1 : ℕ)) from hQ) a0 hs one_pos
      refine h.trans (mul_le_mul_of_nonneg_right ?_ hE0)
      rw [Nat.cast_one, mul_one]
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hs1.le
    have hEQ0 : 0 ≤ Ch02.HomogenizationErrorOnCube Q s .infinity (.finite 1) F a0 :=
      Ch02.HomogenizationErrorOnCube_infinity_one_nonneg _ _ _ hs
    have hT : scaleNormalizedNegativeBesovVectorNorm Q s (.finite 1) G.toField ≤
        (10 * d) * s⁻¹ * Real.sqrt σ * Real.sqrt (en z) * (3 * E) := by
      refine hfr.trans ?_
      unfold coarseFluxResponseRHS
      rw [henergy]
      have h10 : 0 ≤ (10 * (d : ℝ)) * s⁻¹ := mul_nonneg (by positivity) (inv_nonneg.2 hs.le)
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnormA0 h10)
        (Real.sqrt_nonneg _)) hEQ hEQ0
        (mul_nonneg (mul_nonneg h10 (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    have h3k : 0 ≤ (3 : ℝ) ^ (s * k) := Real.rpow_nonneg three_pos.le _
    have hchain : cubeEuclideanNegativeWspSmoothDualENorm Q S FiniteLpExponent.two G ≤
        ENNReal.ofReal (B z) := by
      have hscale : (Q.scale : ℝ) = (k : ℝ) := rfl
      refine hdual.trans ((mul_le_mul_right (hbesov.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hT (Real.rpow_nonneg three_pos.le _)))) _).trans_eq ?_)
      rw [← ENNReal.ofReal_toReal
        (cubeEuclideanNegativeWspSmoothDualBesovConstant_lt_top d).ne, ← hCd,
        ← ENNReal.ofReal_mul hCd0, hscale]
      congr 1
      simp only [hB, hK, S]
      ring
    have hBz : 0 ≤ B z := by
      simp only [hB]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK0 h3k)
        (inv_nonneg.2 hs.le)) (Real.sqrt_nonneg _)) hE0) (Real.sqrt_nonneg _)
    have hfinal := hpair.trans (mul_le_mul_left hchain _)
    rw [havg, show S.1 = s from rfl, show Q.scale = k from rfl, hfull,
      ← ENNReal.ofReal_mul hBz] at hfinal
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hBz (fracFullNorm_nonneg _ _ _ _))).1 hfinal
  -- the flux balance
  have hbal : IsDivFormWeakSolutionOn a (rotCube R x l) u (fun y ↦ -(σ • v.grad y)) := by
    intro φ
    have h2 := hv φ
    have hz : ∫ y in rotCube R x l, vecDot ((0 : Vec d → Vec d) y) (φ.toH1Function.grad y) = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun y ↦ ?_)
      simp [vecDot]
    have h2' : ∀ y, matVecMul a0 (v.grad y) = σ • v.grad y := fun y ↦
      matVecMul_scalarMatrix σ _
    have hneg : ∀ y, vecDot (-(σ • v.grad y)) (φ.toH1Function.grad y) =
        -vecDot (σ • v.grad y) (φ.toH1Function.grad y) := fun y ↦ neg_dotProduct _ _
    rw [hz, neg_zero] at h2
    simp only [h2'] at h2
    rw [hu φ, hz]
    simp only [hneg, integral_neg, h2, neg_zero]
  have hmain := Hcz R hR x k l hkl a ha σ hσ s hs hs1 u v hbal hdiff B hchild ψ hψ hψfin
  -- the quadratic mean of the local bounds
  have hpre : (fun y ↦ matVecMul R (y + x)) ⁻¹' rotCube R x l =
      openCubeSet (originCube d l) := by
    have h := preimage_rigid_rotCube hR x 0 l
    rwa [add_zero, cube_zero_eq] at h
  have hetot : volumeAverage (openCubeSet (originCube d l)) e =
      volumeAverage (rotCube R x l) (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) := by
    rw [← volumeAverage_energy_rigidPull hR x l a u.grad]
    simp only [he, hugrad]
  have heint : IntegrableOn e (cubeSet (originCube d l)) volume := by
    have hmem : MemVectorL2 (openCubeSet (originCube d l))
        fun y ↦ matVecMul (rigidPull R x a y) (u'.grad y) := by
      refine MemLp.ae_eq ?_ (ABK26.memVectorL2_matVecMul_pointwiseCoeffOn_flux
        (originCube d l) (F.coeffOn (originCube d l)) u')
      filter_upwards [hF] with y hy
      rw [hy]
    have h := integrableOn_vecDot_of_memVectorL2 u'.grad_memVectorL2 hmem
    unfold IntegrableOn at h ⊢
    rwa [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  set Etot := volumeAverage (rotCube R x l)
    (fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) with hEtot
  have hdepth : descendantsAtScale (originCube d l) k = descendantsAtDepth (originCube d l) 1 := by
    rw [descendantsAtScale_eq_descendantsAtDepth (originCube d l) hkl.le]
    congr 1
    change (l - k).toNat = 1
    rw [hk]
    lia
  have hmean : (∑ᶠ z ∈ cellIndex d k l, en z) / (cellIndex d k l).ncard = Etot := by
    have h := cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn (originCube d l) 1 e
      heint
    rw [haver, hetot] at h
    rw [h, ncard_cellIndex_eq hkl.le]
    have hsum := sum_descendantsAtScale_originCube (d := d) hkl.le fun Q ↦ cubeAverage Q e
    have hsum' : ∑ Q ∈ descendantsAtScale (originCube d l) k, cubeAverage Q e =
        ∑ᶠ z ∈ cellIndex d k l, en z := hsum
    rw [← hsum', hdepth, div_eq_inv_mul]
    rfl
  have hEtot0 : 0 ≤ Etot := by
    rw [← hmean]
    exact div_nonneg (finsum_nonneg fun z ↦ finsum_nonneg fun hz ↦ henergy0 z hz)
      (Nat.cast_nonneg _)
  set P : ℝ := K * (3 : ℝ) ^ (s * k) * s⁻¹ * Real.sqrt σ * E with hP
  have hP0 : 0 ≤ P := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK0
    (Real.rpow_nonneg three_pos.le _)) (inv_nonneg.2 hs.le)) (Real.sqrt_nonneg _)) hE0
  have hquad : Real.sqrt ((∑ᶠ z ∈ cellIndex d k l, B z ^ 2) / (cellIndex d k l).ncard) =
      P * Real.sqrt Etot := by
    have h1 : ∑ᶠ z ∈ cellIndex d k l, B z ^ 2 = P ^ 2 * ∑ᶠ z ∈ cellIndex d k l, en z := by
      have hfin := finite_cellIndex_of_le (d := d) hkl.le
      rw [finsum_mem_eq_finite_toFinset_sum _ hfin, finsum_mem_eq_finite_toFinset_sum _ hfin,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [show B z = P * Real.sqrt (en z) from rfl, mul_pow,
        Real.sq_sqrt (henergy0 z (hfin.mem_toFinset.1 hz))]
    rw [h1, mul_div_assoc, hmean, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hP0]
  rw [hquad] at hmain
  have hEle : E ≤ homogError (s / 2) .infinity (.finite 1) R x l a σ := by
    rw [homogError_eq hF, hE]
    exact homogenizationErrorOnCube_infinity_finite_le_of_lt
      (originCube d l) F a0
      (by positivity) (by linarith) le_rfl
  refine hmain.trans ?_
  set E2 := homogError (s / 2) .infinity (.finite 1) R x l a σ
  have h3s : (3 : ℝ) ^ (s * ((l - k : ℤ) : ℝ)) * (3 : ℝ) ^ (s * k) = (3 : ℝ) ^ (s * l) := by
    rw [← Real.rpow_add three_pos]
    congr 1
    push_cast
    ring
  have hsinv : s⁻¹ ≤ s ^ (-(3 / 2) : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hs hs1.le (by norm_num)
  have hN : 0 ≤ fracFullNorm s l (rotCube R x l) ψ := fracFullNorm_nonneg _ _ _ _
  have hX : 0 ≤ Real.sqrt σ * Real.sqrt Etot * (3 : ℝ) ^ (s * l) *
      fracFullNorm s l (rotCube R x l) ψ :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.rpow_nonneg three_pos.le _)) hN
  have hcoef : Ccz * K * s⁻¹ * E ≤ (Ccz * K * 3 + 1) * s ^ (-(3 / 2) : ℝ) * E2 := by
    have h1 : Ccz * K ≤ Ccz * K * 3 + 1 := by nlinarith [mul_nonneg hCcz.le hK0]
    exact mul_le_mul (mul_le_mul h1 hsinv (inv_nonneg.2 hs.le) (by positivity)) hEle hE0
      (mul_nonneg (by positivity) (Real.rpow_nonneg hs.le _))
  calc Ccz * (3 : ℝ) ^ (s * ((l - k : ℤ) : ℝ)) * (P * Real.sqrt Etot) *
        fracFullNorm s l (rotCube R x l) ψ
      = (Ccz * K * s⁻¹ * E) * (Real.sqrt σ * Real.sqrt Etot *
          ((3 : ℝ) ^ (s * ((l - k : ℤ) : ℝ)) * (3 : ℝ) ^ (s * k)) *
          fracFullNorm s l (rotCube R x l) ψ) := by rw [hP]; ring
    _ ≤ ((Ccz * K * 3 + 1) * s ^ (-(3 / 2) : ℝ) * E2) * (Real.sqrt σ * Real.sqrt Etot *
          (3 : ℝ) ^ (s * l) * fracFullNorm s l (rotCube R x l) ψ) := by
        rw [h3s]
        exact mul_le_mul_of_nonneg_right hcoef hX
    _ = _ := by ring

end AnomalousScaling
