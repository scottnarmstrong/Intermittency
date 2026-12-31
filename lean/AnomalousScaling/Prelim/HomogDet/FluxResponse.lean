module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.HomogDet.CompareNorms
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Prelim.HomogDet.Energy
import AnomalousScaling.Prelim.HomogDet.ErrorSubcube
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdasUpper
import Algsuperdiff.Section4.Provider.ExcessDecay.InteriorComposedArith
import Homogenization.Book.Ch01.Theorems.NegativeBesovLocalize
import Homogenization.Book.Ch03.Theorems.CoarseFluxResponseRHS
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.Basic
import Homogenization.Deterministic.WeakNormInterfacesComponentwise
import Homogenization.Deterministic.CoarsePoincareRHS.SeminormRecurrence

/-!
# The flux response with a forcing on a rotated cube

AZ Lemma `l.pre.homog`(e) (`05:101`): ABK26 Lemma 2.13, (2.94), at `n = m`, for a field which is
uniformly elliptic on `Q = R(x + □_l)`, tested against fields of `H^s(Q)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch03
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section3.Provider.ErrorComparison
open scoped ENNReal Pointwise
open Homogenization.Book.Ch01.Legacy
  (abs_cubeBesovPairing_le_mul_cubeBesovDualFullNorm_of_uniform_bound_two_two_of_nonneg)

namespace AnomalousScaling

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- A pairing against a field of `H^s(□_l)`, by CoarseGraining's componentwise dual norm. -/
private theorem abs_average_vecDot_le_dualNorm {Q : TriadicCube d} {s : ℝ} (hs : 0 < s)
    {G ψ : Vec d → Vec d} (hG : MemVectorL2 (openCubeSet Q) G)
    (hψ : MemVectorL2 (openCubeSet Q) ψ) (hreg : ForceBesovRegularity Q s ψ) :
    |volumeAverage (openCubeSet Q) (fun y ↦ vecDot (G y) (ψ y))| ≤
      (3 : ℝ) ^ (s * Q.scale) * scaleNormalizedDualNegativeBesovVectorNormTwo Q s G *
        (cubeBesovScaleWeight s Q * scaleNormalizedPositiveBesovVectorSeminormTwo Q s ψ +
          (3 : ℝ) ^ (-(s * Q.scale)) *
            Real.sqrt (volumeAverage (openCubeSet Q) (vecNormSq ∘ ψ))) := by
  have hw : cubeBesovScaleWeight s Q = (3 : ℝ) ^ (-(s * Q.scale)) := by
    rw [cubeBesovScaleWeight, show cubeScaleFactor Q = (3 : ℝ) ^ Q.scale from rfl,
      ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  have hnorm : ∀ {f : Vec d → ℝ}, MemLp f 2 (volume.restrict (openCubeSet Q)) →
      MemLp f 2 (normalizedCubeMeasure Q) := fun hf ↦ by
    rw [normalizedCubeMeasure_eq_smul_openCubeSet]
    exact hf.smul_measure (ENNReal.inv_ne_top.2
      ((isOpen_openCubeSet Q).measure_ne_zero volume (Ch02.openCubeSet_nonempty Q)))
  have havg : ∀ f : Vec d → ℝ, cubeAverage Q f = volumeAverage (openCubeSet Q) f := fun f ↦ by
    rw [cubeAverage, volumeAverage, volume_openCubeSet_toReal,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  have hGi : ∀ i, MemLp (fun y ↦ G y i) 2 (normalizedCubeMeasure Q) :=
    fun i ↦ hnorm (MemLp.eval hG i)
  have hψi : ∀ i, MemLp (fun y ↦ ψ y i) 2 (normalizedCubeMeasure Q) :=
    fun i ↦ hnorm (MemLp.eval hψ i)
  obtain ⟨B, hB⟩ : ∃ B, B = cubeBesovScaleWeight s Q *
        scaleNormalizedPositiveBesovVectorSeminormTwo Q s ψ +
      (3 : ℝ) ^ (-(s * Q.scale)) *
        Real.sqrt (volumeAverage (openCubeSet Q) (vecNormSq ∘ ψ)) := ⟨_, rfl⟩
  rw [← hB]
  have hsq : ∀ i, |cubeAverage Q (fun y ↦ ψ y i)| ≤
      Real.sqrt (volumeAverage (openCubeSet Q) (vecNormSq ∘ ψ)) := fun i ↦ by
    refine Real.abs_le_sqrt ((sq_cubeAverage_le_cubeAverage_sq_of_memLp Q _ (hψi i)).trans ?_)
    rw [havg]
    refine mul_le_mul_of_nonneg_left (integral_mono (MemLp.eval hψ i).integrable_sq ?_
      fun y ↦ ?_) (inv_nonneg.2 ENNReal.toReal_nonneg)
    · change Integrable (fun y ↦ ∑ j, ψ y j * ψ y j) (volume.restrict (openCubeSet Q))
      exact integrable_finsetSum Finset.univ fun j _ ↦
        (MemLp.eval hψ j).integrable_mul (MemLp.eval hψ j)
    · change ψ y i ^ 2 ≤ ∑ j, ψ y j * ψ y j
      rw [sq]
      exact Finset.single_le_sum (f := fun j ↦ ψ y j * ψ y j) (fun j _ ↦ mul_self_nonneg _)
        (Finset.mem_univ i)
  have hB0 : 0 ≤ B := by
    rw [hB, hw]
    refine add_nonneg (mul_nonneg (Real.rpow_nonneg three_pos.le _) ?_)
      (mul_nonneg (Real.rpow_nonneg three_pos.le _) (Real.sqrt_nonneg _))
    exact (Real.sqrt_nonneg _).trans
      (cubeBesovPositiveVectorPartialSeminormTwo_le_seminormTwo_of_bddAbove Q s ψ
        hreg.partialSeminorms_bddAbove 0)
  have htest : ∀ (i : Fin d) (N : ℕ),
      cubeBesovDualTestNorm Q s (2 : ℝ≥0∞) (2 : ℝ≥0∞) N (fun y ↦ ψ y i) ≤ B := fun i N ↦ by
    have hconj : cubeBesovConjExponent (2 : ℝ≥0∞) = 2 := by
      simpa [cubeBesovConjExponent] using
        (ENNReal.HolderConjugate.conjExponent_eq (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)))
    rw [cubeBesovDualTestNorm, hconj, ite_eq_right (by norm_num), cubeBesovPartialNorm, hB]
    refine add_le_add ?_ ?_
    · refine
        (cubeBesovPartialSeminorm_two_component_le_scaleWeight_mul_positiveVectorPartialSeminormTwo
          Q s ψ i N hreg.memLp).trans
        (mul_le_mul_of_nonneg_left ?_ (hw ▸ Real.rpow_nonneg three_pos.le _))
      exact cubeBesovPositiveVectorPartialSeminormTwo_le_seminormTwo_of_bddAbove Q s ψ
        hreg.partialSeminorms_bddAbove N
    · rw [hw, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hsq i) (Real.rpow_nonneg three_pos.le _)
  have hpair : ∀ i, |volumeAverage (openCubeSet Q) (fun y ↦ G y i * ψ y i)| ≤
      cubeBesovDualFullNorm Q s (2 : ℝ≥0∞) (2 : ℝ≥0∞) (fun y ↦ G y i) * B := fun i ↦ by
    rw [← havg]
    refine abs_cubeBesovPairing_le_mul_cubeBesovDualFullNorm_of_uniform_bound_two_two_of_nonneg
      Q s _ _ hs (hGi i) hB0 (htest i) fun j S hS ↦ ?_
    have hconj : cubeBesovConjExponent (2 : ℝ≥0∞) = 2 := by
      simpa [cubeBesovConjExponent] using
        (ENNReal.HolderConjugate.conjExponent_eq (p := (2 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)))
    rw [hconj]
    have hsub := openCubeSet_subset_of_mem_descendantsAtDepth hS
    have hS2 : MemLp (fun y ↦ ψ y i) 2 (normalizedCubeMeasure S) := by
      rw [normalizedCubeMeasure_eq_smul_openCubeSet]
      exact ((MemLp.eval hψ i).mono_measure (Measure.restrict_mono hsub le_rfl)).smul_measure
        (ENNReal.inv_ne_top.2
          ((isOpen_openCubeSet S).measure_ne_zero volume (Ch02.openCubeSet_nonempty S)))
    have : IsProbabilityMeasure (normalizedCubeMeasure S) :=
      ⟨normalizedCubeMeasure_apply_univ S⟩
    exact hS2.sub (memLp_const _)
  have hsum : volumeAverage (openCubeSet Q) (fun y ↦ vecDot (G y) (ψ y)) =
      ∑ i, volumeAverage (openCubeSet Q) (fun y ↦ G y i * ψ y i) := by
    simp only [volumeAverage, ← Finset.mul_sum]
    congr 1
    exact integral_finsetSum _ fun i _ ↦ (MemLp.eval hG i).integrable_mul (MemLp.eval hψ i)
  have h3 : (3 : ℝ) ^ (s * Q.scale) * scaleNormalizedDualNegativeBesovVectorNormTwo Q s G =
      ∑ i, cubeBesovDualFullNorm Q s (2 : ℝ≥0∞) (2 : ℝ≥0∞) (fun y ↦ G y i) := by
    rw [scaleNormalizedDualNegativeBesovVectorNormTwo, Real.rpow_eq_pow, ← mul_assoc,
      ← Real.rpow_add three_pos, neg_mul, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hsum, h3, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hpair i)

omit [NeZero d] in
private theorem cubeBesovDualFullNorm_congr_openCubeSet {Q : TriadicCube d} (s : ℝ)
    {f g : Vec d → ℝ} (h : f =ᵐ[volume.restrict (openCubeSet Q)] g) :
    cubeBesovDualFullNorm Q s (2 : ℝ≥0∞) (2 : ℝ≥0∞) f =
      cubeBesovDualFullNorm Q s (2 : ℝ≥0∞) (2 : ℝ≥0∞) g := by
  have hpair : ∀ φ : Vec d → ℝ, cubeBesovPairing Q f φ = cubeBesovPairing Q g φ := fun φ ↦ by
    unfold cubeBesovPairing cubeAverage
    rw [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
    exact congrArg _ (integral_congr_ae (h.mono fun y hy ↦ congrArg (· * φ y) hy))
  unfold cubeBesovDualFullNorm cubeBesovDualFullNormValueSet
  simp only [hpair]

private theorem flux_coefficient_le {σ lam Lam E E1 s : ℝ} (hσ : 0 < σ) (hlam : 0 < lam)
    (hLam : 0 ≤ Lam) (hE10 : 0 ≤ E1) (hE1 : E1 ≤ E) (hs : 0 < s) (hs1 : s ≤ 1)
    (h : max (σ⁻¹ * Lam) (σ * lam⁻¹) ≤ 1 + 2 * E ^ 2 + Real.sqrt 2 * E) :
    s ^ (-(5 / 2) : ℝ) * Real.sqrt σ * lam ^ (-(1 / 2) : ℝ) * E1 +
        s ^ (-(5 / 2) : ℝ) * Lam ^ (1 / 2 : ℝ) * lam ^ (-(1 / 2) : ℝ) +
        s ^ (-3 : ℝ) * σ * lam ^ (-1 : ℝ) ≤
      8 * s ^ (-(9 / 2) : ℝ) * (1 + E ^ 2) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hroot : Real.sqrt 2 * E ≤ 1 + E ^ 2 := by nlinarith [sq_nonneg (E - Real.sqrt 2 / 2)]
  obtain ⟨M, hM⟩ : ∃ M, M = 3 * (1 + E ^ 2) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := hM ▸ by positivity
  have hmax : max (σ⁻¹ * Lam) (σ * lam⁻¹) ≤ M := h.trans (by nlinarith [sq_nonneg E])
  have hu : σ⁻¹ * Lam ≤ M := (le_max_left _ _).trans hmax
  have hl : σ * lam⁻¹ ≤ M := (le_max_right _ _).trans hmax
  have hlam2 : lam ^ (-(1 / 2) : ℝ) = Real.sqrt lam⁻¹ := by
    rw [Real.rpow_neg hlam.le, Real.sqrt_inv, Real.sqrt_eq_rpow]
  have hA : Real.sqrt σ * lam ^ (-(1 / 2) : ℝ) ≤ Real.sqrt M := by
    rw [hlam2, ← Real.sqrt_mul hσ.le]
    exact Real.sqrt_le_sqrt hl
  have hAE : Real.sqrt σ * lam ^ (-(1 / 2) : ℝ) * E1 ≤ 2 * (1 + E ^ 2) := by
    refine (mul_le_mul hA hE1 hE10 (Real.sqrt_nonneg _)).trans ?_
    have hsM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM0
    nlinarith [sq_nonneg (Real.sqrt M - 2 * E), sq_nonneg E]
  have hLl : Lam ^ (1 / 2 : ℝ) * lam ^ (-(1 / 2) : ℝ) ≤ M := by
    rw [hlam2, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hLam]
    refine (Real.sqrt_le_sqrt (?_ : Lam * lam⁻¹ ≤ M * M)).trans_eq (Real.sqrt_mul_self hM0)
    have : Lam * lam⁻¹ = (σ⁻¹ * Lam) * (σ * lam⁻¹) := by field_simp
    rw [this]
    exact mul_le_mul hu hl (mul_nonneg hσ.le (inv_nonneg.2 hlam.le)) hM0
  have hl1 : σ * lam ^ (-1 : ℝ) ≤ M := by rwa [Real.rpow_neg_one]
  have hp : ∀ t : ℝ, -(9 / 2) ≤ t → s ^ t ≤ s ^ (-(9 / 2) : ℝ) := fun t ht ↦
    Real.rpow_le_rpow_of_exponent_ge hs hs1 ht
  have h52 := hp (-(5 / 2)) (by norm_num)
  have h3 := hp (-3) (by norm_num)
  have hs0 : 0 ≤ s ^ (-(9 / 2) : ℝ) := Real.rpow_nonneg hs.le _
  have t1 := mul_le_mul h52 hAE (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg hlam.le _)) hE10) hs0
  have t2 := mul_le_mul h52 hLl (mul_nonneg (Real.rpow_nonneg hLam _)
    (Real.rpow_nonneg hlam.le _)) hs0
  have t3 := mul_le_mul h3 hl1 (mul_nonneg hσ.le (Real.rpow_nonneg hlam.le _)) hs0
  rw [hM] at t2 t3
  linear_combination t1 + t2 + t3

/-- **ABK26 Lemma 2.13, (2.94), at `n = m`**, on `R(x + □_l)`, for a field which is uniformly
elliptic there, the dual norm being expressed by pairing with fields of `H^s`. -/
theorem exists_fluxResponse_forced_rotCube (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ R : Mat d, R ∈ Matrix.orthogonalGroup (Fin d) ℝ →
      ∀ (x : Vec d) (l : ℤ) (a : CoeffField d), IsUniformlyElliptic (rotCube R x l) a →
      ∀ σ : ℝ, 0 < σ → ∀ s : ℝ, 0 < s → s < 1 → ∀ g : Vec d → Vec d,
        MemVectorL2 (rotCube R x l) g → fracSeminorm s (rotCube R x l) g ≠ ∞ →
      ∀ u : H1Function (rotCube R x l), IsDivFormWeakSolutionOn a (rotCube R x l) u g →
      ∀ ψ : Vec d → Vec d, MemVectorL2 (rotCube R x l) ψ →
        fracSeminorm s (rotCube R x l) ψ ≠ ∞ →
        |volumeAverage (rotCube R x l)
            (fun y ↦ vecDot (matVecMul (a y) (u.grad y) - σ • u.grad y) (ψ y))| ≤
          C * (s⁻¹ * Real.sqrt σ *
                Real.sqrt (volumeAverage (rotCube R x l)
                  fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) *
                homogError s .infinity (.finite 1) R x l a σ +
              s ^ (-(9 / 2) : ℝ) *
                (1 + homogError (s / 2) .infinity (.finite 2) R x l a σ ^ 2) *
                ((3 : ℝ) ^ (s * l) * (fracSeminorm s (rotCube R x l) g).toReal)) *
            ((3 : ℝ) ^ (s * l) * fracFullNorm s l (rotCube R x l) ψ) := by
  obtain ⟨Cc, hCc, Hc⟩ := (coarseFluxResponseRHSTheory (d := d)).exists_constant
  obtain ⟨Cf, hCf, Hf⟩ := exists_forceBesov_rigidPull d
  refine ⟨Cc * (1 + 8 * Cf) * (Cf + 1), by positivity,
    fun R hR x l a ha σ hσ s hs hs1 g hg hfin u hu ψ hψ hψfin ↦ ?_⟩
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  obtain ⟨hreg, hsemi⟩ := Hf R hR x l s hs hs1 g hg hfin _ (.inr rfl)
  obtain ⟨hψreg, hψsemi⟩ := Hf R hR x l s hs hs1 ψ hψ hψfin _ (.inl rfl)
  obtain ⟨v, hv⟩ : ∃ v, v = forcedCubeSolutionRigidPull hR hF hu := ⟨_, rfl⟩
  have hcg := Hc (scalarComparator hσ) v hs hs1 hreg
  have hen : forcedSolutionEnergyNorm (originCube d l) F v = Real.sqrt (volumeAverage
      (rotCube R x l) fun z ↦ vecDot (u.grad z) (matVecMul (a z) (u.grad z))) :=
    hv ▸ energyNorm_rigidPull hR hF u
  have hvgrad : v.toH1.grad = rigidPullVec R x u.grad :=
    hv ▸ funext fun y ↦ H1Function.rigidPull_grad hR x l u y
  obtain ⟨G, hG⟩ : ∃ G, G = rigidPullVec R x
      (fun y ↦ matVecMul (a y) (u.grad y) - σ • u.grad y) := ⟨_, rfl⟩
  have hGae : forcedSolutionFluxDefectField (originCube d l) F (scalarComparator hσ) v
      =ᵐ[volume.restrict (openCubeSet (originCube d l))] G := by
    filter_upwards [hF] with y hy
    change matVecMul ((F.coeffOn (originCube d l)).toCoeffField y -
      (scalarComparator (d := d) hσ).matrix) (v.toH1.grad y) = G y
    rw [hy, sub_matVecMul, scalarComparator_matrix, matVecMul_scalarMatrix, hvgrad,
      matVecMul_rigidPull_rigidPullVec hR, hG]
    change (matTranspose R).mulVec _ - σ • (matTranspose R).mulVec _ =
      (matTranspose R).mulVec (_ - σ • _)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
  have haL : MemVectorL2 (rotCube R x l) (fun y ↦ matVecMul (a y) (u.grad y)) :=
    MemLp.of_eval fun i ↦ by
      exact memLp_finsetSum Finset.univ fun j _ ↦
        (ha.1 i j).mul (MemLp.eval u.grad_memVectorL2 j) (r := 2)
  have hGmem : MemVectorL2 (openCubeSet (originCube d l)) G :=
    hG ▸ memVectorL2_rigidPullVec hR (haL.sub (u.grad_memVectorL2.const_smul σ))
  have hdual : scaleNormalizedDualNegativeBesovVectorNormTwo (originCube d l) s G =
      scaleNormalizedDualNegativeBesovVectorNormTwo (originCube d l) s
        (forcedSolutionFluxDefectField (originCube d l) F (scalarComparator hσ) v) := by
    unfold scaleNormalizedDualNegativeBesovVectorNormTwo
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    refine cubeBesovDualFullNorm_congr_openCubeSet s ?_
    filter_upwards [hGae] with y hy
    rw [hy]
  have havg : volumeAverage (rotCube R x l)
        (fun y ↦ vecDot (matVecMul (a y) (u.grad y) - σ • u.grad y) (ψ y)) =
      volumeAverage (openCubeSet (originCube d l))
        (fun y ↦ vecDot (G y) (rigidPullVec R x ψ y)) := by
    have h := volumeAverage_dot_rigidPullVec hR x 0 l
      (fun y ↦ matVecMul (a y) (u.grad y) - σ • u.grad y) ψ
    rw [add_zero, cube_zero_eq] at h
    rw [hG, h]
  have hsq : volumeAverage (openCubeSet (originCube d l)) (vecNormSq ∘ rigidPullVec R x ψ) =
      volumeAverage (rotCube R x l) (vecNormSq ∘ ψ) := by
    have h := volumeAverage_dot_rigidPullVec hR x 0 l ψ ψ
    rw [add_zero, cube_zero_eq] at h
    exact h
  have hpair := abs_average_vecDot_le_dualNorm hs hGmem (memVectorL2_rigidPullVec hR hψ) hψreg
  rw [← havg, hdual, hsq] at hpair
  have hw : cubeBesovScaleWeight s (originCube d l) = (3 : ℝ) ^ (-(s * l)) := by
    rw [cubeBesovScaleWeight, show cubeScaleFactor (originCube d l) = (3 : ℝ) ^ l from rfl,
      ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  rw [hw, show (originCube d l).scale = l from rfl] at hpair
  -- the test field
  have htest : (3 : ℝ) ^ (-(s * l)) *
        scaleNormalizedPositiveBesovVectorSeminormTwo (originCube d l) s (rigidPullVec R x ψ) +
        (3 : ℝ) ^ (-(s * l)) * Real.sqrt (volumeAverage (rotCube R x l) (vecNormSq ∘ ψ)) ≤
      (Cf + 1) * fracFullNorm s l (rotCube R x l) ψ := by
    have h1 := mul_le_mul_of_nonneg_left hψsemi
      (Real.rpow_nonneg three_pos.le (-(s * l)))
    have h2 : (3 : ℝ) ^ (-(s * l)) * (Cf * ((3 : ℝ) ^ (s * l) *
        (fracSeminorm s (rotCube R x l) ψ).toReal)) =
        Cf * (fracSeminorm s (rotCube R x l) ψ).toReal := by
      rw [Real.rpow_neg three_pos.le]
      field_simp
    have h3 : 0 ≤ Cf * ((3 : ℝ) ^ (-(s * l)) *
        Real.sqrt (volumeAverage (rotCube R x l) (vecNormSq ∘ ψ))) :=
      mul_nonneg hCf.le (mul_nonneg (Real.rpow_nonneg three_pos.le _) (Real.sqrt_nonneg _))
    have h4 := ENNReal.toReal_nonneg (a := fracSeminorm s (rotCube R x l) ψ)
    unfold fracFullNorm
    rw [show (fun y ↦ vecNormSq (ψ y)) = vecNormSq ∘ ψ from rfl]
    linear_combination h1 + h2 + h3 + h4
  -- the right side of the library estimate
  have hs2 : 0 < s / 2 := by positivity
  have hadm : (Ch02.MultiscaleExponent.finite 2).IsAdmissible := by
    norm_num [Ch02.MultiscaleExponent.IsAdmissible]
  have hlam := Ch02.lambdaSq_pos (originCube d l) F hs2 hadm
  have hLam := (Ch02.LambdaSq_pos (originCube d l) F hs2 hadm).le
  have hE1 := homogenizationErrorOnCube_one_le_two_half F (originCube d l) (scalarMatrix σ) hs
  have hE10 := Ch02.HomogenizationErrorOnCube_infinity_one_nonneg (originCube d l) F
    (scalarMatrix σ) hs
  have h263 := max_weightedEllipticity_le_one_add_two_mul_sq_add_sqrt_two_mul
    (originCube d l) F hs2 hσ
  rw [homogError_eq hF, homogError_eq hF, show σ • (1 : Mat d) = scalarMatrix σ from rfl]
  obtain ⟨E, hE⟩ : ∃ E, E = Ch02.HomogenizationErrorOnCube (originCube d l) (s / 2) .infinity
      (.finite 2) F (scalarMatrix σ) := ⟨_, rfl⟩
  obtain ⟨E1, hE1def⟩ : ∃ E, E = Ch02.HomogenizationErrorOnCube (originCube d l) s .infinity
      (.finite 1) F (scalarMatrix σ) := ⟨_, rfl⟩
  rw [← hE, ← hE1def] at hE1 ⊢
  rw [← hE1def] at hE10
  rw [← hE] at h263
  have hcoef := flux_coefficient_le hσ hlam hLam hE10 hE1 hs hs1.le h263
  rw [coarseFluxResponseWithRHSRHS, constantCoeffMatrixNormHalf_scalarComparator_sqrt hσ,
    constantCoeffMatrixNorm_scalarComparator hσ, scalarComparator_matrix, ← hE1def, hen] at hcg
  simp only [poincareLowerEllipticityFactor, poincareUpperEllipticityFactor,
    Real.rpow_eq_pow] at hcg
  obtain ⟨Bg, hBg⟩ : ∃ B, B = scaleNormalizedPositiveBesovVectorSeminormTwo (originCube d l) s
      (fun y ↦ -rigidPullVec R x g y) := ⟨_, rfl⟩
  rw [← hBg] at hcg hsemi
  have hBg0 : 0 ≤ Bg := hBg ▸ (Real.sqrt_nonneg _).trans
    (cubeBesovPositiveVectorPartialSeminormTwo_le_seminormTwo_of_bddAbove _ s _
      hreg.partialSeminorms_bddAbove 0)
  obtain ⟨W, hW⟩ : ∃ W, W = s⁻¹ * Real.sqrt σ * Real.sqrt (volumeAverage (rotCube R x l)
      fun z ↦ vecDot (u.grad z) (matVecMul (a z) (u.grad z))) * E1 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = (3 : ℝ) ^ (s * l) * (fracSeminorm s (rotCube R x l) g).toReal :=
    ⟨_, rfl⟩
  rw [← hH] at hsemi ⊢
  rw [← hW]
  have hH0 : 0 ≤ H := hH ▸ mul_nonneg (Real.rpow_nonneg three_pos.le _) ENNReal.toReal_nonneg
  have hW0 : 0 ≤ W := hW ▸ mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 hs.le)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hE10
  have hP : 0 ≤ s ^ (-(9 / 2) : ℝ) * (1 + E ^ 2) :=
    mul_nonneg (Real.rpow_nonneg hs.le _) (by positivity)
  have hD : scaleNormalizedDualNegativeBesovVectorNormTwo (originCube d l) s
        (forcedSolutionFluxDefectField (originCube d l) F (scalarComparator hσ) v) ≤
      Cc * (1 + 8 * Cf) * (W + s ^ (-(9 / 2) : ℝ) * (1 + E ^ 2) * H) := by
    have h2 := mul_le_mul hcoef hsemi hBg0 (by linear_combination 8 * hP)
    have h3 := mul_le_mul_of_nonneg_left h2 hCc.le
    have h4 : 0 ≤ Cc * (8 * Cf) * W := mul_nonneg (mul_nonneg hCc.le (by positivity)) hW0
    have h5 : 0 ≤ Cc * (s ^ (-(9 / 2) : ℝ) * (1 + E ^ 2) * H) :=
      mul_nonneg hCc.le (mul_nonneg hP hH0)
    refine hcg.trans ?_
    rw [hW] at h4 ⊢
    linear_combination h3 + h4 + h5
  have h3l : (0 : ℝ) ≤ (3 : ℝ) ^ (s * l) := Real.rpow_nonneg three_pos.le _
  have hD0 : 0 ≤ Cc * (1 + 8 * Cf) * (W + s ^ (-(9 / 2) : ℝ) * (1 + E ^ 2) * H) :=
    mul_nonneg (mul_nonneg hCc.le (by positivity)) (add_nonneg hW0 (mul_nonneg hP hH0))
  have hT0 : 0 ≤ (3 : ℝ) ^ (-(s * l)) *
        scaleNormalizedPositiveBesovVectorSeminormTwo (originCube d l) s (rigidPullVec R x ψ) +
      (3 : ℝ) ^ (-(s * l)) * Real.sqrt (volumeAverage (rotCube R x l) (vecNormSq ∘ ψ)) :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg three_pos.le _) ((Real.sqrt_nonneg _).trans
      (cubeBesovPositiveVectorPartialSeminormTwo_le_seminormTwo_of_bddAbove _ s _
        hψreg.partialSeminorms_bddAbove 0)))
      (mul_nonneg (Real.rpow_nonneg three_pos.le _) (Real.sqrt_nonneg _))
  refine hpair.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hD h3l) htest hT0
    (mul_nonneg h3l hD0)).trans_eq ?_)
  ring

end AnomalousScaling
