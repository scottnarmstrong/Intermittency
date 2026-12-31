module

public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.HomogDet.Transport
public import Homogenization.Book.Ch03.Definitions
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.Forcing
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Public
import Homogenization.Book.Ch03.Theorems.CoarsePoincareRHS
import Homogenization.Book.Ch03.Theorems.EnergyRHS
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges
import Homogenization.Book.Ch03.Theorems.WeakFluxRHS

/-!
# Lemma 2.11 of ABK26 on a rotated cube

AZ Lemma `l.pre.homog`(e) (`05:101`): the coarse-grained Poincaré inequalities (2.79), (2.80) and
the energy estimates (2.82) of ABK26 for a field which is uniformly elliptic on `R(x + □_l)`, with
the forcing measured by `𝔥_s`. The estimates are CoarseGraining's, applied to the pull-back
`a^{R,x}` on `□_l` (`05:116`). The energy `‖𝐬^{1/2}∇u‖²_{L̲²}` is written `⨍ ∇u·a∇u`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch03
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Homogenization.Book.Ch02 (TriadicCoeffFamily vecNorm)
open scoped ENNReal Pointwise

namespace AnomalousScaling

variable {d : ℕ} {R : Mat d}

/-! ### From the rotated cube to CoarseGraining's data -/

/-- The solution of `-∇·a∇u = ∇·g` on `R(x+□_l)` as CoarseGraining's forced solution on `□_l`,
whose right-hand side has the opposite sign. -/
@[expose] noncomputable def forcedCubeSolutionRigidPull (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {l : ℤ} {a : CoeffField d} {g : Vec d → Vec d} {u : H1Function (rotCube R x l)}
    {F : TriadicCoeffFamily d} (hF : IsFamilyOn F l (rigidPull R x a))
    (hu : IsDivFormWeakSolutionOn a (rotCube R x l) u g) :
    ForcedCubeSolution (originCube d l) F (fun y ↦ -rigidPullVec R x g y) where
  toH1 := H1Function.rigidPull hR x l u
  weakSolution φ := by
    have h := isDivFormWeakSolutionOn_rigidPull hR hu φ
    refine Eq.trans (b := ∫ y in openCubeSet (originCube d l),
      vecDot (matVecMul (rigidPull R x a y) ((H1Function.rigidPull hR x l u).grad y))
        (φ.toH1Function.grad y)) (integral_congr_ae ?_) (h.trans ?_)
    · filter_upwards [hF] with y hy
      rw [hy]
    · rw [← integral_neg]
      exact integral_congr_ae <| .of_forall fun y ↦ (neg_dotProduct _ _).symm

/-- CoarseGraining's localized energy of the pull-back is the energy of `u` on the image set. -/
theorem localizedCoeffEnergyValue_rigidPull (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {l : ℤ} {a : CoeffField d} {F : TriadicCoeffFamily d}
    (hF : IsFamilyOn F l (rigidPull R x a)) (u : H1Function (rotCube R x l)) {V : Set (Vec d)}
    (hV : (fun y ↦ matVecMul R (y + x)) ⁻¹' V ⊆ openCubeSet (originCube d l)) :
    localizedCoeffEnergyValue ((fun y ↦ matVecMul R (y + x)) ⁻¹' V)
        (F.coeffOn (originCube d l)) (H1Function.rigidPull hR x l u) =
      volumeAverage V fun z ↦ vecDot (u.grad z) (matVecMul (a z) (u.grad z)) := by
  rw [← volumeAverage_comp_rigid hR x V]
  unfold localizedCoeffEnergyValue normalizedSetAverage volumeAverage
  refine congrArg _ (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hV hF] with y hy
  rw [vecDot_matVecMul_symmPart, hy, H1Function.rigidPull_grad,
    matVecMul_rigidPull_rigidPullVec hR]
  exact vecDot_matVecMul_orthogonal (orthogonal_transpose_mem hR) _ _

/-- The energy norm of the pulled-back function. -/
theorem energyNorm_rigidPull (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {l : ℤ} {a : CoeffField d} {F : TriadicCoeffFamily d}
    (hF : IsFamilyOn F l (rigidPull R x a)) (u : H1Function (rotCube R x l)) :
    h1EnergyNormOnCube (originCube d l) F (H1Function.rigidPull hR x l u) =
      Real.sqrt (volumeAverage (rotCube R x l)
        fun z ↦ vecDot (u.grad z) (matVecMul (a z) (u.grad z))) := by
  have hpre := preimage_rigid_rotCube hR x 0 l
  rw [add_zero, cube_zero_eq] at hpre
  have h := localizedCoeffEnergyValue_rigidPull hR hF u (V := rotCube R x l) hpre.subset
  rw [hpre] at h
  exact congrArg Real.sqrt h

/-- `𝔥_s(-g) = 𝔥_s(g)`. -/
theorem fracSeminorm_neg (s : ℝ) (U : Set (Vec d)) (g : Vec d → Vec d) :
    fracSeminorm s U (fun y ↦ -g y) = fracSeminorm s U g := by
  have h : ∀ y z, vecNormSq (-g y - -g z) = vecNormSq (g y - g z) := fun y z ↦ by
    rw [neg_sub_neg]
    change ∑ i, (g z i - g y i) * (g z i - g y i) = ∑ i, (g y i - g z i) * (g y i - g z i)
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [fracSeminorm, h]

/-- The pulled-back forcing is regular, with seminorm at most `C 3^{sl} 𝔥_s(g)`. -/
theorem exists_forceBesov_rigidPull (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (s : ℝ), 0 < s → s < 1 → ∀ g : Vec d → Vec d,
        MemVectorL2 (rotCube R x l) g → fracSeminorm s (rotCube R x l) g ≠ ∞ →
        ∀ h : Vec d → Vec d, h = rigidPullVec R x g ∨ h = (fun y ↦ -rigidPullVec R x g y) →
          ForceBesovRegularity (originCube d l) s h ∧
            scaleNormalizedPositiveBesovVectorSeminormTwo (originCube d l) s h ≤
              C * ((3 : ℝ) ^ (s * l) * (fracSeminorm s (rotCube R x l) g).toReal) := by
  obtain ⟨C, hC, H⟩ := exists_forceBesov_le_fracSeminorm d
  refine ⟨C, hC, fun R hR x l s hs hs1 g hg hfin h hh ↦ ?_⟩
  have hfr : fracSeminorm s (openCubeSet (originCube d l)) h =
      fracSeminorm s (rotCube R x l) g := by
    have h0 := fracSeminorm_rigidPullVec hR s x 0 l g
    rw [add_zero, cube_zero_eq] at h0
    rw [← h0]
    rcases hh with rfl | rfl
    exacts [rfl, fracSeminorm_neg _ _ _]
  have hmem : MemVectorL2 (openCubeSet (originCube d l)) h := by
    rcases hh with rfl | rfl
    exacts [memVectorL2_rigidPullVec hR hg, (memVectorL2_rigidPullVec hR hg).neg]
  have := H l s hs hs1 h hmem (hfr ▸ hfin)
  rw [hfr, mul_assoc] at this
  exact this

/-- A bound on CoarseGraining's scale-normalized negative norm of the pulled-back field bounds
`[F]_{B^{-s}_{2,2}(R(x+□_l))}`. -/
theorem besovNegSeminorm_le_of_rigidPull (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {l : ℤ} {s B : ℝ} (hs : 0 < s) {F G : Vec d → Vec d}
    (hF : MemVectorL2 (rotCube R x l) F)
    (hG : G =ᵐ[volume.restrict (openCubeSet (originCube d l))] rigidPullVec R x F)
    (hB : scaleNormalizedNegativeBesovVectorNorm (originCube d l) s (.finite 2) G ≤ B) :
    besovNegSeminorm s R x l F ≤ ENNReal.ofReal ((3 : ℝ) ^ (s * l) * B) := by
  have hmem := memVectorL2_rigidPullVec hR hF
  have hGmem : MemVectorL2 (openCubeSet (originCube d l)) G :=
    MemLp.ae_eq hG.symm hmem
  have havg : ∀ N, cubeBesovNegativeVectorPartialSeminormTwo (originCube d l) s N
      (rigidPullVec R x F) = cubeBesovNegativeVectorPartialSeminormTwo (originCube d l) s N G := by
    intro N
    have hcube : ∀ j : ℕ, ∀ Q ∈ descendantsAtDepth (originCube d l) j,
        cubeAverageVec Q (rigidPullVec R x F) = cubeAverageVec Q G := fun j Q hQ ↦ by
      have hsub : openCubeSet Q ⊆ openCubeSet (originCube d l) :=
        openCubeSet_subset_of_mem_descendantsAtDepth hQ
      simp only [← volumeAverageVec_openCubeSet_eq_cubeAverageVec]
      funext i
      refine congrArg _ (integral_congr_ae ?_)
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hG] with y hy
      rw [hy]
    have hdepth : ∀ j, cubeBesovNegativeVectorDepthAverage (originCube d l)
        (rigidPullVec R x F) j = cubeBesovNegativeVectorDepthAverage (originCube d l) G j := by
      intro j
      unfold cubeBesovNegativeVectorDepthAverage descendantsAverage
      exact congrArg _ (Finset.sum_congr rfl fun Q hQ ↦ by rw [hcube j Q hQ])
    unfold cubeBesovNegativeVectorPartialSeminormTwo cubeBesovNegativeVectorDepthSeminorm
    simp only [hdepth]
  have hbdd := cubeBesovNegativeVectorPartialSeminormTwo_bddAbove_of_memLp (originCube d l) hs G
    (memLp_normalizedCubeMeasure_of_memVectorL2_cubeSet _ (by
      unfold MemVectorL2 volumeMeasureOn at hGmem ⊢
      rwa [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]))
  rw [← besovNegSeminorm_rigidPullVec hR s x l hF]
  refine besovNegSeminorm_le_of_partial_le s l _ fun N ↦ ?_
  rw [havg N]
  refine (cubeBesovNegativeVectorPartialSeminormTwo_le_seminormTwo_of_bddAbove
    _ _ _ hbdd N).trans ?_
  rwa [← scaleNormalizedNegativeBesovVectorNorm_finite_two_eq_cubeBesovNegativeVectorSeminormTwo]

/-! ### (2.79) and (2.80) -/

/-- ABK26 Lemma 2.11, (2.79) and (2.80), on `R(x + □_l)`. -/
theorem exists_coarsePoincare_forced_rotCube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x l) a →
      ∀ s : ℝ, 0 < s → s < 1 → ∀ g : Vec d → Vec d, MemVectorL2 (rotCube R x l) g →
        fracSeminorm s (rotCube R x l) g ≠ ∞ →
      ∀ u : H1Function (rotCube R x l), IsDivFormWeakSolutionOn a (rotCube R x l) u g →
        besovNegSeminorm s R x l u.grad ≤ ENNReal.ofReal ((3 : ℝ) ^ (s * l) *
          (C * s ^ (-(3 / 2) : ℝ) *
              lowerEllipticity (s / 2) (.finite 2) R x l a ^ (-(1 / 2) : ℝ) *
              Real.sqrt (volumeAverage (rotCube R x l)
                fun z ↦ vecDot (u.grad z) (matVecMul (a z) (u.grad z))) +
            C * s ^ (-3 : ℝ) * (lowerEllipticity (s / 2) (.finite 2) R x l a)⁻¹ *
              ((3 : ℝ) ^ (s * l) * (fracSeminorm s (rotCube R x l) g).toReal))) ∧
        besovNegSeminorm s R x l (fun z ↦ matVecMul (a z) (u.grad z)) ≤
          ENNReal.ofReal ((3 : ℝ) ^ (s * l) *
          (C * s ^ (-(3 / 2) : ℝ) *
              upperEllipticity (s / 2) (.finite 2) R x l a ^ (1 / 2 : ℝ) *
              Real.sqrt (volumeAverage (rotCube R x l)
                fun z ↦ vecDot (u.grad z) (matVecMul (a z) (u.grad z))) +
            C * s ^ (-(9 / 2) : ℝ) *
              upperEllipticity (s / 2) (.finite 2) R x l a ^ (1 / 2 : ℝ) *
              lowerEllipticity (s / 2) (.finite 2) R x l a ^ (-(1 / 2) : ℝ) *
              ((3 : ℝ) ^ (s * l) * (fracSeminorm s (rotCube R x l) g).toReal))) := by
  obtain ⟨C₁, hC₁, H₁, -⟩ := (coarsePoincareRHSTheory (d := d)).exists_constant
  obtain ⟨C₂, hC₂, H₂⟩ := (weakFluxRHSTheory (d := d)).exists_constant
  obtain ⟨K, hK, HK⟩ := exists_forceBesov_rigidPull d
  refine ⟨(C₁ + C₂) * (1 + K), by positivity, fun R hR x l a ha s hs hs1 g hg hfin u hu ↦ ?_⟩
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  obtain ⟨hreg, hsemi⟩ := HK R hR x l s hs hs1 g hg hfin _ (.inr rfl)
  set v := forcedCubeSolutionRigidPull hR hF hu with hv
  have hE : forcedSolutionEnergyNorm (originCube d l) F v = Real.sqrt (volumeAverage
      (rotCube R x l) fun z ↦ vecDot (u.grad z) (matVecMul (a z) (u.grad z))) :=
    energyNorm_rigidPull hR hF u
  have hgrad : forcedSolutionGradientField v = rigidPullVec R x u.grad :=
    funext fun y ↦ H1Function.rigidPull_grad hR x l u y
  have h1 := H₁ v hs hs1 hreg
  have h2 := H₂ v hs hs1 hreg
  rw [coarsePoincareWithRHSGradientRHS, hE] at h1
  rw [weakFluxWithRHSRHS, hE] at h2
  have hs2 : 0 < s / 2 := by positivity
  have hlam : 0 < Ch02.lambdaSq (originCube d l) (s / 2) (.finite 2) F :=
    Ch02.lambdaSq_pos _ _ hs2 (by norm_num [Ch02.MultiscaleExponent.IsAdmissible])
  simp only [poincareLowerEllipticityFactor, poincareUpperEllipticityFactor,
    Real.rpow_eq_pow] at h1 h2
  rw [lowerEllipticity_eq hF, upperEllipticity_eq hF]
  set lam := Ch02.lambdaSq (originCube d l) (s / 2) (.finite 2) F
  set Lam := Ch02.LambdaSq (originCube d l) (s / 2) (.finite 2) F
  set E := Real.sqrt (volumeAverage (rotCube R x l)
    fun z ↦ vecDot (u.grad z) (matVecMul (a z) (u.grad z)))
  set H := (3 : ℝ) ^ (s * l) * (fracSeminorm s (rotCube R x l) g).toReal with hHdef
  have hH : 0 ≤ H := mul_nonneg (Real.rpow_nonneg three_pos.le _) ENNReal.toReal_nonneg
  have hE0 : 0 ≤ E := Real.sqrt_nonneg _
  have hLam : 0 ≤ Lam ^ (1 / 2 : ℝ) := Real.rpow_nonneg
    (Ch02.LambdaSq_nonneg _ _ hs2 (by norm_num [Ch02.MultiscaleExponent.IsAdmissible])) _
  have hC₁le : C₁ ≤ (C₁ + C₂) * (1 + K) := by nlinarith only [hC₁, hC₂, hK]
  have hC₁K : C₁ * K ≤ (C₁ + C₂) * (1 + K) := by nlinarith only [hC₁, hC₂, hK]
  have hC₂le : C₂ ≤ (C₁ + C₂) * (1 + K) := by nlinarith only [hC₁, hC₂, hK]
  have hC₂K : C₂ * K ≤ (C₁ + C₂) * (1 + K) := by nlinarith only [hC₁, hC₂, hK]
  have hpow : ∀ p q : ℝ, q ≤ p → s ^ (-p) ≥ s ^ (-q) := fun p q hpq ↦
    Real.rpow_le_rpow_of_exponent_ge hs hs1.le (neg_le_neg hpq)
  clear_value lam Lam E H
  constructor
  · refine besovNegSeminorm_le_of_rigidPull hR hs u.grad_memVectorL2
      (Filter.EventuallyEq.of_eq hgrad) (h1.trans ?_)
    rw [Real.rpow_neg_one]
    refine add_le_add ?_ ?_
    · gcongr
    · calc C₁ * s ^ (-3 : ℝ) * lam⁻¹ * scaleNormalizedPositiveBesovVectorSeminormTwo
              (originCube d l) s (fun y ↦ -rigidPullVec R x g y)
          ≤ C₁ * s ^ (-3 : ℝ) * lam⁻¹ * (K * H) := by
            gcongr
        _ = C₁ * K * s ^ (-3 : ℝ) * lam⁻¹ * H := by ring
        _ ≤ _ := by gcongr
  · have hflux : MemVectorL2 (rotCube R x l) fun z ↦ matVecMul (a z) (u.grad z) := by
      refine MemLp.of_eval fun i ↦ ?_
      exact memLp_finsetSum Finset.univ fun j _ ↦
        (ha.1 i j).mul (MemLp.eval u.grad_memVectorL2 j) (r := 2)
    refine besovNegSeminorm_le_of_rigidPull hR hs hflux
      (G := forcedSolutionFluxField (originCube d l) F v) ?_ (h2.trans ?_)
    · filter_upwards [hF] with y hy
      change matVecMul ((F.coeffOn (originCube d l)).toCoeffField y)
        (forcedSolutionGradientField v y) = _
      rw [hy, hgrad]
      exact matVecMul_rigidPull_rigidPullVec hR x a _ y
    refine add_le_add ?_ ?_
    · rw [← Real.rpow_neg_one s]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul hC₂le
        (hpow _ _ (by norm_num)) (Real.rpow_nonneg hs.le _) (by positivity)) hLam) hE0
    · have hlam2 : 0 ≤ lam ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hlam.le _
      calc C₂ * s ^ (-(5 / 2) : ℝ) * Lam ^ (1 / 2 : ℝ) * lam ^ (-(1 / 2) : ℝ) *
              scaleNormalizedPositiveBesovVectorSeminormTwo
                (originCube d l) s (fun y ↦ -rigidPullVec R x g y)
          ≤ C₂ * s ^ (-(5 / 2) : ℝ) * Lam ^ (1 / 2 : ℝ) * lam ^ (-(1 / 2) : ℝ) * (K * H) := by
            gcongr
        _ = C₂ * K * s ^ (-(5 / 2) : ℝ) * Lam ^ (1 / 2 : ℝ) * lam ^ (-(1 / 2) : ℝ) * H := by
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul hC₂K (hpow _ _ (by norm_num))
              (Real.rpow_nonneg hs.le _) (by positivity)) hLam) hlam2) hH

/-! ### (2.82) -/

/-- ABK26 Lemma 2.11, (2.82), on `R(x + □_l)`: the Dirichlet problem with datum `h` and the
Neumann problem (whose test functions are all of `H¹`). -/
theorem exists_energy_forced_rotCube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x l) a →
      ∀ s : ℝ, 0 < s → s < 1 → ∀ g : Vec d → Vec d, MemVectorL2 (rotCube R x l) g →
        fracSeminorm s (rotCube R x l) g ≠ ∞ →
        (∀ v h : H1Function (rotCube R x l), IsDivFormWeakSolutionOn a (rotCube R x l) v g →
          fracSeminorm s (rotCube R x l) h.grad ≠ ∞ →
          (∃ w : H10Function (rotCube R x l), w.toH1Function.toFun
            =ᵐ[volume.restrict (rotCube R x l)] fun z ↦ v.toFun z - h.toFun z) →
          Real.sqrt (volumeAverage (rotCube R x l)
              fun z ↦ vecDot (v.grad z) (matVecMul (a z) (v.grad z))) ≤
            C * s ^ (-3 : ℝ) * lowerEllipticity (s / 2) (.finite 2) R x l a ^ (-(1 / 2) : ℝ) *
                ((3 : ℝ) ^ (s * l) * (fracSeminorm s (rotCube R x l) g).toReal) +
              C * s ^ (-(3 / 2) : ℝ) *
                upperEllipticity (s / 2) (.finite 2) R x l a ^ (1 / 2 : ℝ) *
                (vecNorm (volumeAverageVec (rotCube R x l) h.grad) +
                  (3 : ℝ) ^ (s * l) * (fracSeminorm s (rotCube R x l) h.grad).toReal)) ∧
        (∀ w : H1Function (rotCube R x l),
          (∀ φ : H1Function (rotCube R x l),
            ∫ z in rotCube R x l, vecDot (matVecMul (a z) (w.grad z)) (φ.grad z) =
              -∫ z in rotCube R x l,
                vecDot (g z - volumeAverageVec (rotCube R x l) g) (φ.grad z)) →
          Real.sqrt (volumeAverage (rotCube R x l)
              fun z ↦ vecDot (w.grad z) (matVecMul (a z) (w.grad z))) ≤
            C * s ^ (-3 : ℝ) * lowerEllipticity (s / 2) (.finite 2) R x l a ^ (-(1 / 2) : ℝ) *
              ((3 : ℝ) ^ (s * l) * (fracSeminorm s (rotCube R x l) g).toReal)) := by
  obtain ⟨C₁, hC₁, HD, HN⟩ := (energyConsequencesRHSTheory (d := d)).exists_constant
  obtain ⟨K, hK, HK⟩ := exists_forceBesov_rigidPull d
  refine ⟨C₁ * (1 + K), by positivity, fun R hR x l a ha s hs hs1 g hg hfin ↦ ?_⟩
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  obtain ⟨hreg, hsemi⟩ := HK R hR x l s hs hs1 g hg hfin _ (.inr rfl)
  have hs2 : 0 < s / 2 := by positivity
  have h2adm : (Ch02.MultiscaleExponent.finite 2).IsAdmissible := by
    norm_num [Ch02.MultiscaleExponent.IsAdmissible]
  have hlam : 0 < Ch02.lambdaSq (originCube d l) (s / 2) (.finite 2) F :=
    Ch02.lambdaSq_pos _ _ hs2 h2adm
  have hLamle : Ch02.LambdaSq (originCube d l) s (.finite 2) F ≤
      Ch02.LambdaSq (originCube d l) (s / 2) (.finite 2) F :=
    Ch02.LambdaSq_antitone _ _ hs2 (by linarith) h2adm
  have hLam0 : 0 ≤ Ch02.LambdaSq (originCube d l) s (.finite 2) F :=
    Ch02.LambdaSq_nonneg _ _ hs h2adm
  have hforce : C₁ * s ^ (-(3 / 2) : ℝ) *
        Ch02.lambdaSq (originCube d l) (s / 2) (.finite 2) F ^ (-(1 / 2) : ℝ) *
        scaleNormalizedPositiveBesovVectorSeminormTwo (originCube d l) s
          (fun y ↦ -rigidPullVec R x g y) ≤
      C₁ * (1 + K) * s ^ (-3 : ℝ) *
        Ch02.lambdaSq (originCube d l) (s / 2) (.finite 2) F ^ (-(1 / 2) : ℝ) *
        ((3 : ℝ) ^ (s * l) * (fracSeminorm s (rotCube R x l) g).toReal) := by
    have hH : 0 ≤ (3 : ℝ) ^ (s * l) * (fracSeminorm s (rotCube R x l) g).toReal :=
      mul_nonneg (Real.rpow_nonneg three_pos.le _) ENNReal.toReal_nonneg
    have hl : 0 ≤ Ch02.lambdaSq (originCube d l) (s / 2) (.finite 2) F ^ (-(1 / 2) : ℝ) :=
      Real.rpow_nonneg hlam.le _
    refine (mul_le_mul_of_nonneg_left hsemi (by positivity)).trans ?_
    rw [show ∀ p q r H : ℝ, C₁ * p * q * (r * H) = C₁ * r * p * q * H from fun _ _ _ _ ↦ by ring]
    gcongr ?_ * _ * _
    refine mul_le_mul (by gcongr; linarith)
      (Real.rpow_le_rpow_of_exponent_ge hs hs1.le (by norm_num))
      (Real.rpow_nonneg hs.le _) (by positivity)
  rw [lowerEllipticity_eq hF, upperEllipticity_eq hF]
  refine ⟨fun v h hv hhfin ⟨w, hw⟩ ↦ ?_, fun w hw ↦ ?_⟩
  · set h' := H1Function.rigidPull hR x l h with hh'
    have hgrad : h'.grad = rigidPullVec R x h.grad :=
      funext fun y ↦ H1Function.rigidPull_grad hR x l h y
    obtain ⟨hreg', hsemi'⟩ := HK R hR x l s hs hs1 h.grad h.grad_memVectorL2 hhfin _
      (.inl hgrad)
    let V : DirichletForcedCubeSolution (originCube d l) F (fun y ↦ -rigidPullVec R x g y) :=
      { toH1 := H1Function.rigidPull hR x l v
        boundaryData := h'
        weakSolution := (forcedCubeSolutionRigidPull hR hF hv).weakSolution
        zeroTraceDifference := ⟨H10Function.rigidPull hR x l w, by
          have := (measurePreserving_rigid hR x l).quasiMeasurePreserving.ae_eq_comp hw
          filter_upwards [this] with y hy
          rw [H10Function.rigidPull_toH1Function, H1Function.rigidPull_toFun, hh',
            H1Function.rigidPull_toFun, H1Function.rigidPull_toFun]
          exact hy⟩ }
    have hD := HD V hs hs1 hreg hreg'
    have havg : Real.sqrt (vecNormSq (cubeAverageVec (originCube d l) h'.grad)) =
        vecNorm (volumeAverageVec (rotCube R x l) h.grad) := by
      have hmem : MemVectorL2 (rotCube R (x + 0) l) h.grad := by
        rw [add_zero]
        exact h.grad_memVectorL2
      have := volumeAverageVec_rigidPullVec hR x 0 l hmem
      rw [add_zero, cube_zero_eq] at this
      rw [← volumeAverageVec_openCubeSet_eq_cubeAverageVec, hgrad, this,
        ← vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem hR)
          (volumeAverageVec (rotCube R x l) h.grad),
        ← Ch02.vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (Ch02.vecNorm_nonneg _)]
    change h1EnergyNormOnCube (originCube d l) F (H1Function.rigidPull hR x l v) ≤ _ at hD
    rw [energyNorm_rigidPull hR hF, dirichletEnergyWithRHSRHS] at hD
    simp only [poincareLowerEllipticityFactor, poincareUpperEllipticityFactor,
      scaleNormalizedPositiveBesovVectorNormTwo, dirichletBoundaryGradientField,
      Real.rpow_eq_pow] at hD
    change _ ≤ _ + _ * _ * (Real.sqrt (vecNormSq (cubeAverageVec (originCube d l) h'.grad)) +
      scaleNormalizedPositiveBesovVectorSeminormTwo (originCube d l) s h'.grad) at hD
    rw [havg] at hD
    refine hD.trans (add_le_add hforce ?_)
    have hn : 0 ≤ vecNorm (volumeAverageVec (rotCube R x l) h.grad) := Ch02.vecNorm_nonneg _
    have hH : 0 ≤ (3 : ℝ) ^ (s * l) * (fracSeminorm s (rotCube R x l) h.grad).toReal :=
      mul_nonneg (Real.rpow_nonneg three_pos.le _) ENNReal.toReal_nonneg
    have hsum : vecNorm (volumeAverageVec (rotCube R x l) h.grad) +
          scaleNormalizedPositiveBesovVectorSeminormTwo (originCube d l) s h'.grad ≤
        (1 + K) * (vecNorm (volumeAverageVec (rotCube R x l) h.grad) +
          (3 : ℝ) ^ (s * l) * (fracSeminorm s (rotCube R x l) h.grad).toReal) := by
      nlinarith only [hsemi', hn, hH, hK, mul_nonneg hK.le hn]
    have hs12 : s ^ (-(1 / 2) : ℝ) ≤ s ^ (-(3 / 2) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hs hs1.le (by norm_num)
    have hLamr := Real.rpow_le_rpow hLam0 hLamle (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hsemi0 : 0 ≤ scaleNormalizedPositiveBesovVectorSeminormTwo (originCube d l) s h'.grad :=
      cubeBesovPositiveVectorSeminormTwo_nonneg_of_bddAbove _ _ _ hreg'.partialSeminorms_bddAbove
    refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hs12 hC₁.le) hLamr
      (Real.rpow_nonneg hLam0 _) (by positivity)) hsum (add_nonneg hn hsemi0)
      (mul_nonneg (by positivity) (Real.rpow_nonneg (hLam0.trans hLamle) _))).trans_eq ?_
    ring
  · let W : NeumannForcedCubeSolution (originCube d l) F (fun y ↦ -rigidPullVec R x g y) :=
      { toH1MeanZero := (H1Function.rigidPull hR x l w).toMeanZero
        weakSolution := fun φ ↦ by
          have hpre : rotCube R x l = matVecMul (matTranspose R) ⁻¹'
              translateSet x (openCubeSet (originCube d l)) := by
            have h0 := preimage_rigid_rotCube hR x 0 l
            rw [add_zero, cube_zero_eq] at h0
            ext z
            have := Set.ext_iff.1 h0 (matVecMul (matTranspose R) z - x)
            rw [Set.mem_preimage, sub_add_cancel, matVecMul_matVecMul_transpose hR] at this
            rw [Set.mem_preimage, mem_translateSet_iff_sub_mem, this]
          let ψ : H1Function (rotCube R x l) :=
            H1Function.rotatePull (orthogonal_transpose_mem hR) hpre (φ.toH1Function.translate x)
          have hψ : ∀ y, ψ.grad (matVecMul R (y + x)) = matVecMul R (φ.toH1Function.grad y) :=
            fun y ↦ by
              refine (H1Function.rotatePull_grad (orthogonal_transpose_mem hR) hpre
                (φ.toH1Function.translate x) (matVecMul R (y + x))).trans ?_
              rw [matVecMul_transpose_matVecMul hR, H1Function.translate_grad,
                add_sub_cancel_right]
              rfl
          have hdot : ∀ v w : Vec d, vecDot (matVecMul (matTranspose R) v) w =
              vecDot v (matVecMul R w) := fun v w ↦ by
            rw [← vecDot_matVecMul_orthogonal hR, matVecMul_matVecMul_transpose hR]
          have hmem : MemVectorL2 (rotCube R (x + 0) l) g := by rwa [add_zero]
          have havg : cubeAverageVec (originCube d l) (fun y ↦ -rigidPullVec R x g y) =
              -matVecMul (matTranspose R) (volumeAverageVec (rotCube R x l) g) := by
            have h0 := volumeAverageVec_rigidPullVec hR x 0 l hmem
            rw [add_zero, cube_zero_eq] at h0
            rw [← volumeAverageVec_openCubeSet_eq_cubeAverageVec, ← h0]
            funext i
            simp [volumeAverageVec, volumeAverage, integral_neg]
          have h := hw ψ
          have hmp := measurePreserving_rigid hR x l
          have hemb : MeasurableEmbedding fun y ↦ matVecMul R (y + x) := by
            have hc : ∀ A : Mat d, Continuous (matVecMul A) := fun A ↦
              (Matrix.mulVecLin A).continuous_of_finiteDimensional
            exact (Homeomorph.mk ⟨matVecMul R, matVecMul (matTranspose R),
              matVecMul_transpose_matVecMul hR, matVecMul_matVecMul_transpose hR⟩ (hc R)
              (hc _)).measurableEmbedding.comp (measurableEmbedding_addRight x)
          rw [← hmp.integral_comp hemb, ← hmp.integral_comp hemb, ← integral_neg] at h
          refine (integral_congr_ae ?_).trans (h.trans (integral_congr_ae ?_))
          · filter_upwards [hF] with y hy
            change vecDot (matVecMul ((F.coeffOn (originCube d l)).toCoeffField y)
              ((H1Function.rigidPull hR x l w).toMeanZero.toH1Function.grad y))
              (φ.toH1Function.grad y) = _
            rw [hy, H1Function.toMeanZero_grad, H1Function.rigidPull_grad, hψ, ← hdot]
            congr 1
            exact matVecMul_rigidPull_rigidPullVec hR x a _ y
          · refine .of_forall fun y ↦ ?_
            have hsub : matVecMul (matTranspose R)
                (g (matVecMul R (y + x)) - volumeAverageVec (rotCube R x l) g) =
                rigidPullVec R x g y -
                  matVecMul (matTranspose R) (volumeAverageVec (rotCube R x l) g) :=
              (matTranspose R).mulVec_sub _ _
            change -vecDot (g (matVecMul R (y + x)) - volumeAverageVec (rotCube R x l) g)
                (ψ.grad (matVecMul R (y + x))) =
              vecDot (-rigidPullVec R x g y -
                  cubeAverageVec (originCube d l) (fun y ↦ -rigidPullVec R x g y))
                (φ.toH1Function.grad y)
            rw [hψ, ← hdot, hsub, havg, ← neg_sub']
            exact (neg_dotProduct _ _).symm }
    have hN := HN W hs hs1 hreg
    have hE : neumannForcedSolutionEnergyNorm (originCube d l) F W = Real.sqrt (volumeAverage
        (rotCube R x l) fun z ↦ vecDot (w.grad z) (matVecMul (a z) (w.grad z))) := by
      rw [← energyNorm_rigidPull hR hF w]
      change h1EnergyNormOnCube (originCube d l) F
          (H1Function.rigidPull hR x l w).toMeanZero.toH1Function =
        h1EnergyNormOnCube (originCube d l) F (H1Function.rigidPull hR x l w)
      unfold h1EnergyNormOnCube localizedCoeffEnergyValue
      simp only [H1Function.toMeanZero_grad]
    rw [hE, neumannEnergyWithRHSRHS] at hN
    simp only [poincareLowerEllipticityFactor, Real.rpow_eq_pow] at hN
    exact hN.trans hforce

end AnomalousScaling
