module

public import AnomalousScaling.Prelim.HomogDet.CompareNorms
public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Prelim.HomogDet.Besov
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Homogenization.Book.Ch03.ABK26.FluxComparisonCZ
import Homogenization.Multiscale.NormalizedDomainCube

/-!
# The general-field flux comparison on a rotated cube

AZ Lemma `l.pre.homog`(f) (`05:103`): ABK26 Lemma 2.22, (2.122) with `p = 2`, for a field which is
uniformly elliptic on `Q = R(x + □_l)`. The bound for the hatted norm is the case `(ψ)_Q = 0`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch03
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ} {R : Mat d}

/-! ### (2.122) -/

private theorem memVectorL2_of_continuous {g : Vec d → Vec d} (hg : Continuous g)
    {U : Set (Vec d)} (hU : Bornology.IsBounded U) (hUm : MeasurableSet U) : MemVectorL2 U g := by
  have : IsFiniteMeasure (volume.restrict U) :=
    isFiniteMeasure_restrict.2 hU.measure_lt_top.ne
  obtain ⟨M, hM⟩ := hU.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable M
    ((ae_restrict_mem hUm).mono fun y hy ↦ hM y (subset_closure hy))

/-- ABK26 Lemma 2.22, (2.122) with `p = 2`, on `R(x + □_l)`: if `B_z` bounds the dual norm of
`(a - σ)∇u` on the subcube `R(x + z + □_k)`, then the quadratic mean of the `B_z` controls
`σ(∇u - ∇v)` and `a∇u - σ∇v` on the whole cube. -/
theorem exists_fluxComparison_rotCube (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (k l : ℤ), k < l → ∀ a : CoeffField d,
        IsUniformlyElliptic (rotCube R x l) a →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 0 < s → s < 1 → ∀ u v : H1Function (rotCube R x l),
        IsDivFormWeakSolutionOn a (rotCube R x l) u (fun y ↦ -(σ • v.grad y)) →
        (∃ w : H10Function (rotCube R x l), w.toH1Function.toFun
          =ᵐ[volume.restrict (rotCube R x l)] fun y ↦ u.toFun y - v.toFun y) →
      ∀ B : (Fin d → ℤ) → ℝ,
        (∀ z ∈ cellIndex d k l, ∀ φ : Vec d → Vec d,
          MemVectorL2 (rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) φ →
          fracSeminorm s (rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) φ ≠ ∞ →
          |volumeAverage (rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k)
              (fun y ↦ vecDot (matVecMul (a y) (u.grad y) - σ • u.grad y) (φ y))| ≤
            B z * fracFullNorm s k (rotCube R (x + (3 : ℝ) ^ k • fun i ↦ (z i : ℝ)) k) φ) →
      ∀ ψ : Vec d → Vec d, MemVectorL2 (rotCube R x l) ψ →
        fracSeminorm s (rotCube R x l) ψ ≠ ∞ →
        σ * |volumeAverage (rotCube R x l) (fun y ↦ vecDot (u.grad y - v.grad y) (ψ y))| +
            |volumeAverage (rotCube R x l)
              (fun y ↦ vecDot (matVecMul (a y) (u.grad y) - σ • v.grad y) (ψ y))| ≤
          C * (3 : ℝ) ^ (s * ((l - k : ℤ) : ℝ)) *
            Real.sqrt ((∑ᶠ z ∈ cellIndex d k l, B z ^ 2) / (cellIndex d k l).ncard) *
            fracFullNorm s l (rotCube R x l) ψ := by
  have : NeZero d := ⟨by lia⟩
  obtain ⟨C, hC, H⟩ := ABK26.exists_centeredCubeFluxComparison_cz d hd FiniteLpExponent.two
    (le_of_eq rfl)
  refine ⟨2 * C.toReal + 1, by positivity,
    fun R hR x k l hkl a ha σ hσ s hs hs1 u v hbal ⟨w, hw⟩ B hB ψ hψ hψfin ↦ ?_⟩
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  let S : FractionalOrder := ⟨s, hs, hs1⟩
  set c := F.coeffOn (originCube d l) with hc
  set u' := H1Function.rigidPull hR x l u with hu'
  set v' := H1Function.rigidPull hR x l v with hv'
  have hugrad : u'.grad = rigidPullVec R x u.grad :=
    funext fun y ↦ H1Function.rigidPull_grad hR x l u y
  have hvgrad : v'.grad = rigidPullVec R x v.grad :=
    funext fun y ↦ H1Function.rigidPull_grad hR x l v y
  have hpre : (fun y ↦ matVecMul R (y + x)) ⁻¹' rotCube R x l =
      openCubeSet (originCube d l) := by
    have h := preimage_rigid_rotCube hR x 0 l
    rwa [add_zero, cube_zero_eq] at h
  have hflux : ∀ (y : Vec d) (G : Vec d → Vec d),
      matVecMul (rigidPull R x a y) (rigidPullVec R x G y) =
        rigidPullVec R x (fun z ↦ matVecMul (a z) (G z)) y := fun y G ↦
    matVecMul_rigidPull_rigidPullVec hR x a G y
  have hlin : ∀ (y : Vec d) (G G' : Vec d → Vec d),
      rigidPullVec R x G y - σ • rigidPullVec R x G' y =
        rigidPullVec R x (fun z ↦ G z - σ • G' z) y := fun y G G' ↦ by
    change (matTranspose R).mulVec _ - σ • (matTranspose R).mulVec _ =
      (matTranspose R).mulVec _
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
  have hbal' : ABK26.IsCenteredCubeFluxBalanced l c σ u' v' := by
    intro φ
    have h := isDivFormWeakSolutionOn_rigidPull hR hbal φ
    have hg : ∀ y, rigidPullVec R x (fun z ↦ -(σ • v.grad z)) y = -(σ • v'.grad y) := fun y ↦ by
      rw [hvgrad]
      change (matTranspose R).mulVec (-(σ • _)) = -(σ • (matTranspose R).mulVec _)
      rw [Matrix.mulVec_neg, Matrix.mulVec_smul]
    have hmem : MemVectorL2 (openCubeSet (originCube d l))
        fun y ↦ matVecMul (rigidPull R x a y) (u'.grad y) := by
      refine MemLp.ae_eq ?_ (ABK26.memVectorL2_matVecMul_pointwiseCoeffOn_flux
        (originCube d l) c u')
      filter_upwards [hF] with y hy
      rw [hc, hy]
    have hint1 := integrableOn_vecDot_of_memVectorL2 hmem φ.toH1Function.grad_memVectorL2
    have hint2 : IntegrableOn (fun y ↦ vecDot (σ • v'.grad y) (φ.toH1Function.grad y))
        (openCubeSet (originCube d l)) :=
      integrableOn_vecDot_of_memVectorL2 (v'.grad_memVectorL2.const_smul σ)
        φ.toH1Function.grad_memVectorL2
    have h0 : ∫ y in openCubeSet (originCube d l),
        vecDot (matVecMul (rigidPull R x a y) (u'.grad y) - σ • v'.grad y)
          (φ.toH1Function.grad y) = 0 := by
      have hsplit : ∀ y, vecDot (matVecMul (rigidPull R x a y) (u'.grad y) - σ • v'.grad y)
            (φ.toH1Function.grad y) =
          vecDot (matVecMul (rigidPull R x a y) (u'.grad y)) (φ.toH1Function.grad y) -
            vecDot (σ • v'.grad y) (φ.toH1Function.grad y) := fun y ↦ sub_dotProduct _ _ _
      have hneg : ∀ y, vecDot (rigidPullVec R x (fun z ↦ -(σ • v.grad z)) y)
          (φ.toH1Function.grad y) = -vecDot (σ • v'.grad y) (φ.toH1Function.grad y) :=
        fun y ↦ (congrArg (fun w ↦ vecDot w _) (hg y)).trans (neg_dotProduct _ _)
      simp only [hsplit]
      rw [integral_sub hint1 hint2, h]
      simp only [hneg, integral_neg, neg_neg]
      exact sub_self _
    have hmeas : (centeredCubeDomain d l).normalizedVolume =
        normalizedCubeMeasure (originCube d l) :=
      cubeBoundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure (originCube d l)
    rw [hmeas, normalizedCubeMeasure_eq_smul_openCubeSet, integral_smul_measure]
    refine smul_eq_zero_of_right _ (Eq.trans (integral_congr_ae ?_) h0)
    filter_upwards [hF] with y hy
    rw [hc, hy]
  have hdiff : ABK26.HasCenteredCubeH10Difference l u' v' := by
    refine ⟨H10Function.rigidPull hR x l w, ?_⟩
    filter_upwards [(measurePreserving_rigid hR x l).quasiMeasurePreserving.ae_eq_comp hw]
      with y hy
    rw [H10Function.rigidPull_toH1Function, H1Function.rigidPull_toFun, hu', hv',
      H1Function.rigidPull_toFun, H1Function.rigidPull_toFun]
    exact hy
  have hmain := H l k hkl c σ hσ S u' v' hbal' hdiff
  set ψ' := rigidPullVec R x ψ with hψ'
  have hψ'mem : MemVectorL2 (openCubeSet (originCube d l)) ψ' := memVectorL2_rigidPullVec hR hψ
  have hψsemi : fracSeminorm s (openCubeSet (originCube d l)) ψ' =
      fracSeminorm s (rotCube R x l) ψ := by
    have h := fracSeminorm_rigidPullVec hR s x 0 l ψ
    rwa [add_zero, cube_zero_eq] at h
  have hψnorm : fracFullNorm s l (openCubeSet (originCube d l)) ψ' =
      fracFullNorm s l (rotCube R x l) ψ := by
    have h := fracFullNorm_rigidPullVec hR s x 0 l ψ
    rwa [add_zero, cube_zero_eq] at h
  have hpair := fun G : CubeEuclideanLpField (originCube d l) FiniteLpExponent.two ↦
    ofReal_abs_average_le_dualENorm (Q := originCube d l) S G hψ'mem (hψsemi ▸ hψfin)
  have h1 := hpair (ABK26.centeredCubeGradientDifferenceL2Field l u' v')
  have h2 := hpair (ABK26.centeredCubeFluxDifferenceL2Field l c σ u' v')
  have e1 : volumeAverage (openCubeSet (originCube d l)) (fun y ↦
        vecDot ((ABK26.centeredCubeGradientDifferenceL2Field l u' v').toField y) (ψ' y)) =
      volumeAverage (rotCube R x l) (fun y ↦ vecDot (u.grad y - v.grad y) (ψ y)) := by
    have e := volumeAverage_dot_rigidPullVec hR x 0 l (fun z ↦ u.grad z - v.grad z) ψ
    rw [add_zero, cube_zero_eq] at e
    rw [← e]
    refine congrArg (volumeAverage _) (funext fun y ↦ ?_)
    change vecDot (u'.grad y - v'.grad y) (ψ' y) = _
    have : u'.grad y - v'.grad y = rigidPullVec R x (fun z ↦ u.grad z - v.grad z) y := by
      rw [hugrad, hvgrad]
      exact ((matTranspose R).mulVec_sub _ _).symm
    rw [this]
  have e2 : volumeAverage (openCubeSet (originCube d l)) (fun y ↦
        vecDot ((ABK26.centeredCubeFluxDifferenceL2Field l c σ u' v').toField y) (ψ' y)) =
      volumeAverage (rotCube R x l)
        (fun y ↦ vecDot (matVecMul (a y) (u.grad y) - σ • v.grad y) (ψ y)) := by
    have e := volumeAverage_dot_rigidPullVec hR x 0 l
      (fun z ↦ matVecMul (a z) (u.grad z) - σ • v.grad z) ψ
    rw [add_zero, cube_zero_eq] at e
    rw [← e]
    unfold volumeAverage
    refine congrArg _ (integral_congr_ae ?_)
    filter_upwards [hF] with y hy
    change vecDot (matVecMul (c.toCoeffField y) (u'.grad y) - σ • v'.grad y) (ψ' y) = _
    rw [hc, hy, hugrad, hvgrad, hflux, hlin]
  rw [e1] at h1
  rw [e2, show (originCube d l).scale = l from rfl, hψnorm] at h2
  rw [show (originCube d l).scale = l from rfl, hψnorm] at h1
  -- the local dual norms
  set M := Real.sqrt ((∑ᶠ z ∈ cellIndex d k l, B z ^ 2) / (cellIndex d k l).ncard) with hM
  have hlocal : ABK26.centeredCubeLocalFluxDefectSmoothDualLpAverage l k hkl c σ u' S
      FiniteLpExponent.two ≤ ENNReal.ofReal (2 * M) := by
    have hloc : ∀ Q (hQ : Q ∈ descendantsAtScale (originCube d l) k),
        cubeEuclideanNegativeWspSmoothDualENorm Q S FiniteLpExponent.two
            (ABK26.centeredCubeLocalFluxDefectL2Field l k hkl c σ u' Q hQ) ≤
          ENNReal.ofReal (2 * |B Q.index|) := by
      intro Q hQ
      obtain ⟨hscale, hindex⟩ : Q.scale = k ∧ Q.index ∈ cellIndex d k l :=
        (Algsuperdiff.Section4.Provider.Annular.mem_descendantsAtScale_originCube_iff
          hkl.le Q).1 hQ
      set w0 : Vec d := (3 : ℝ) ^ k • fun i ↦ (Q.index i : ℝ) with hw0
      have hQset : openCubeSet Q = cube w0 k := by rw [openCubeSet_eq_cube, hw0, hscale]
      unfold cubeEuclideanNegativeWspSmoothDualENorm
      refine iSup_le fun h ↦ ENNReal.ofReal_le_ofReal ?_
      have hcont : Continuous h.1.toField := h.1.contDiff.continuous
      have hhmem : MemVectorL2 (openCubeSet Q) h.1.toField :=
        memVectorL2_of_continuous hcont (isBounded_openCubeSet Q)
          (measurableSet_openCubeSet Q)
      have hunit : cubeEuclideanWspFullENorm Q S FiniteLpExponent.two h.1.toField ≤ 1 :=
        (congrArg (fun q ↦ cubeEuclideanWspFullENorm Q S q h.1.toField)
          FiniteLpExponent.conjugate_two).symm.trans_le h.2
      obtain ⟨hhfin, hh2⟩ := fracFullNorm_le_two_of_unit S hhmem hunit
      set φ : Vec d → Vec d := fun z ↦
        matVecMul R (h.1.toField (matVecMul (matTranspose R) z - x)) with hφdef
      have hφpull : rigidPullVec R x φ = h.1.toField := funext fun y ↦ by
        change matVecMul (matTranspose R) (matVecMul R (h.1.toField
          (matVecMul (matTranspose R) (matVecMul R (y + x)) - x))) = _
        rw [matVecMul_transpose_matVecMul hR, matVecMul_transpose_matVecMul hR,
          add_sub_cancel_right]
      have hφcont : Continuous φ := by
        have hc' : ∀ A : Mat d, Continuous (matVecMul A) := fun A ↦
          (Matrix.mulVecLin A).continuous_of_finiteDimensional
        exact (hc' R).comp (hcont.comp ((hc' _).sub continuous_const))
      have hφmem : MemVectorL2 (rotCube R (x + w0) k) φ :=
        memVectorL2_of_continuous hφcont (rotCube_isDomain hR (x + w0) k).2.1
          (rotCube_isDomain hR (x + w0) k).1.measurableSet
      have hsemi := fracSeminorm_rigidPullVec hR s x w0 k φ
      rw [hφpull, ← hQset] at hsemi
      have hfull := fracFullNorm_rigidPullVec hR s x w0 k φ
      rw [hφpull, ← hQset] at hfull
      have hb := hB Q.index hindex φ hφmem (hsemi ▸ hhfin)
      rw [← hw0, ← hfull] at hb
      have e : cubeEuclideanNormalizedSmoothPairing
            (ABK26.centeredCubeLocalFluxDefectL2Field l k hkl c σ u' Q hQ) h.1 =
          volumeAverage (rotCube R (x + w0) k)
            (fun y ↦ vecDot (matVecMul (a y) (u.grad y) - σ • u.grad y) (φ y)) := by
        have e := volumeAverage_dot_rigidPullVec hR x w0 k
          (fun z ↦ matVecMul (a z) (u.grad z) - σ • u.grad z) φ
        rw [hφpull, ← hQset] at e
        rw [← e, cubeEuclideanNormalizedSmoothPairing,
          integral_normalizedCubeMeasure_eq_volumeAverage]
        unfold volumeAverage
        refine congrArg _ (integral_congr_ae ?_)
        have hsub : openCubeSet Q ⊆ openCubeSet (originCube d l) :=
          openCubeSet_subset_of_mem_descendantsAtScale hkl.le hQ
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hF] with y hy
        change vecDot (matVecMul (c.toCoeffField y - scalarMatrix σ) (u'.grad y)) _ = _
        rw [sub_matVecMul, matVecMul_scalarMatrix, hc, hy, hugrad, hflux, hlin]
      rw [e]
      refine hb.trans ?_
      rw [hscale] at hh2
      calc B Q.index * fracFullNorm s k (openCubeSet Q) h.1.toField
          ≤ |B Q.index| * 2 := mul_le_mul (le_abs_self _) hh2 (fracFullNorm_nonneg _ _ _ _)
            (abs_nonneg _)
        _ = 2 * |B Q.index| := mul_comm _ _
    unfold ABK26.centeredCubeLocalFluxDefectSmoothDualLpAverage
    have hp : (FiniteLpExponent.two.exponent).toReal = 2 := by
      change (2 : ℝ≥0∞).toReal = 2
      exact ENNReal.toReal_ofNat 2
    rw [hp]
    have hsum : (descendantsAtScale (originCube d l) k).attach.sum (fun Q ↦
          cubeEuclideanNegativeWspSmoothDualENorm Q.1 S FiniteLpExponent.two
            (ABK26.centeredCubeLocalFluxDefectL2Field l k hkl c σ u' Q.1 Q.2) ^ (2 : ℝ)) ≤
        ∑ Q ∈ descendantsAtScale (originCube d l) k, ENNReal.ofReal ((2 * B Q.index) ^ 2) := by
      rw [← Finset.sum_attach (descendantsAtScale (originCube d l) k)
        fun Q ↦ ENNReal.ofReal ((2 * B Q.index) ^ 2)]
      refine Finset.sum_le_sum fun Q _ ↦ ?_
      rw [ENNReal.rpow_two]
      refine (pow_le_pow_left₀ bot_le (hloc Q.1 Q.2) 2).trans_eq ?_
      rw [← ENNReal.ofReal_pow (by positivity), mul_pow, mul_pow, sq_abs]
    have hne : (0 : ℝ) < (descendantsAtScale (originCube d l) k).card := by
      rw [Nat.cast_pos, Finset.card_pos,
        descendantsAtScale_eq_descendantsAtDepth (originCube d l) hkl.le]
      exact descendantsAtDepth_nonempty _ _
    have hMsq : (∑ Q ∈ descendantsAtScale (originCube d l) k, (2 * B Q.index) ^ 2) =
        (descendantsAtScale (originCube d l) k).card * (2 * M) ^ 2 := by
      have h0 : 0 ≤ ∑ᶠ z ∈ cellIndex d k l, B z ^ 2 :=
        finsum_nonneg fun z ↦ finsum_nonneg fun _ ↦ sq_nonneg _
      rw [mul_pow, hM, Real.sq_sqrt (div_nonneg h0 (Nat.cast_nonneg _)),
        ncard_cellIndex_eq hkl.le,
        ← sum_descendantsAtScale_originCube hkl.le fun Q ↦ B Q.index ^ 2]
      simp only [mul_pow, ← Finset.mul_sum]
      field_simp
    refine (ENNReal.rpow_le_rpow (mul_le_mul_right hsum _) (by norm_num)).trans_eq ?_
    have hM0 : 0 ≤ 2 * M := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, hMsq,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast (Nat.cast_pos.1 hne).ne')
        (ENNReal.natCast_ne_top _), one_mul, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _)
      (by norm_num), ← Real.rpow_two, ← Real.rpow_mul hM0]
    norm_num
  -- assembly
  have hN : 0 ≤ fracFullNorm s l (rotCube R x l) ψ := fracFullNorm_nonneg _ _ _ _
  have h3 : 0 ≤ (3 : ℝ) ^ (s * ((l - k : ℤ) : ℝ)) := Real.rpow_nonneg three_pos.le _
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have htot : ENNReal.ofReal
        (σ * |volumeAverage (rotCube R x l) (fun y ↦ vecDot (u.grad y - v.grad y) (ψ y))| +
          |volumeAverage (rotCube R x l)
            (fun y ↦ vecDot (matVecMul (a y) (u.grad y) - σ • v.grad y) (ψ y))|) ≤
      C * ENNReal.ofReal ((3 : ℝ) ^ (s * ((l - k : ℤ) : ℝ))) * ENNReal.ofReal (2 * M) *
        ENNReal.ofReal (fracFullNorm s l (rotCube R x l) ψ) := by
    rw [ENNReal.ofReal_add (mul_nonneg hσ.le (abs_nonneg _)) (abs_nonneg _),
      ENNReal.ofReal_mul hσ.le]
    refine (add_le_add (mul_le_mul_right h1 _) h2).trans ?_
    rw [← mul_assoc, ← add_mul]
    refine mul_le_mul_left ?_ _
    exact hmain.trans (mul_le_mul_right hlocal _)
  have hfin : C * ENNReal.ofReal ((3 : ℝ) ^ (s * ((l - k : ℤ) : ℝ))) * ENNReal.ofReal (2 * M) *
      ENNReal.ofReal (fracFullNorm s l (rotCube R x l) ψ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC.ne ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono hfin htot
  rw [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hσ.le (abs_nonneg _)) (abs_nonneg _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h3,
    ENNReal.toReal_ofReal (mul_nonneg zero_le_two hM0), ENNReal.toReal_ofReal hN] at hreal
  refine hreal.trans ?_
  have hX : 0 ≤ (3 : ℝ) ^ (s * ((l - k : ℤ) : ℝ)) * M * fracFullNorm s l (rotCube R x l) ψ :=
    mul_nonneg (mul_nonneg h3 hM0) hN
  nlinarith only [hX]

end AnomalousScaling
