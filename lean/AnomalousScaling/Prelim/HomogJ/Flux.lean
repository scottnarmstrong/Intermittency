module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import AnomalousScaling.Prelim.Defs.Error
public import Algsuperdiff.Section4.Support.Dirichlet
import AnomalousScaling.Prelim.Compare.Flux
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.HomogDet.Besov
import AnomalousScaling.Prelim.HomogDet.ErrorSubcube
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.Prelim.HomogDet2.FracFromGrad
import AnomalousScaling.Prelim.Pullback.Solution
import Algsuperdiff.Section4.Provider.Annular.DescendantLattice
import Algsuperdiff.Section4.Provider.ExcessDecay.EquationRestriction

/-!
# The flux defect and the `q = 1` error on rotated cubes

* ABK26 Lemma 2.10, (2.78), in the form AZ uses at `sections/12-local-stability.tex:177`: the
  negative Besov seminorm of `(a - σ)∇w` for an `a`-harmonic `w`. It is the cube-by-cube estimate
  ABK26 (2.16) summed over the scales, which bounds the `B^{-s}_{2,2}` seminorm by `ℰ_s` itself.
* ABK26 (2.57), `ℰ_{s,∞,1} ≤ ℰ_{s/2}` (`06-fresh.tex:238`, `12:216`), on AZ's errors.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- ABK26 (2.57) on `R(x + □_l)`: `ℰ_{s,∞,1} ≤ ℰ_{s/2,∞,2}`. -/
theorem homogError_one_le_homogErrorS_half [NeZero d] {s : ℝ} (hs : 0 < s) (R : Mat d)
    (x : Vec d) (l : ℤ) (a : CoeffField d) (σ : ℝ) :
    homogError s .infinity (.finite 1) R x l a σ ≤ homogErrorS (s / 2) R x l a σ :=
  homogenizationErrorOnCube_one_le_two_half _ _ _ hs

/-- (2.16) summed over the scales, on the cube `□_l`. -/
private theorem homogJ_besov_fluxDefect_origin [NeZero d] {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (openCubeSet (originCube d l)) a) {s σ : ℝ} (hs : 0 < s)
    (hσ : 0 < σ) (w : H1Function (openCubeSet (originCube d l)))
    (hw : IsDivFormWeakSolutionOn a (openCubeSet (originCube d l)) w 0) :
    besovNegSeminorm s 1 0 l (fun y ↦ matVecMul (a y) (w.grad y) - σ • w.grad y) ^ 2 ≤
      ENNReal.ofReal (2 * σ * (1 - (3 : ℝ) ^ (-(2 * s)))⁻¹ * ((3 : ℝ) ^ (s * l)) ^ 2 *
        homogErrorS s 1 0 l a σ ^ 2 *
        volumeAverage (openCubeSet (originCube d l))
          fun y ↦ vecDot (w.grad y) (matVecMul (a y) (w.grad y))) := by
  set f : Vec d → ℝ := fun y ↦ vecDot (w.grad y) (matVecMul (a y) (w.grad y)) with hf
  have h1mem : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
  have hone : ∀ (z : Vec d) (k : ℤ), rotCube (1 : Mat d) z k = cube z k := fun z k ↦ by
    have h : matVecMul (1 : Mat d) = id := funext fun v ↦ Matrix.one_mulVec v
    rw [rotCube, h, Set.image_id]
  have haQ : IsUniformlyElliptic (rotCube 1 0 l) a := by
    rwa [hone, cube_zero_eq]
  have hwL : ∀ i, MemLp (fun y ↦ w.grad y i) 2 (volume.restrict (openCubeSet (originCube d l))) :=
    fun i ↦ w.gradMemL2 i
  have hfint : IntegrableOn f (openCubeSet (originCube d l)) :=
    integrable_finsetSum _ fun i _ ↦
      (hwL i).integrable_mul ((compare_memVectorL2_flux ha (MemLp.of_eval hwL)).eval i)
  have hfint' : IntegrableOn f (cubeSet (originCube d l)) := by
    unfold IntegrableOn at hfint ⊢
    rwa [volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  have havg : ∀ P : TriadicCube d, volumeAverage (openCubeSet P) f = cubeAverage P f := fun P ↦ by
    rw [cubeAverage, volumeAverage, volume_openCubeSet_toReal,
      volume_restrict_cubeSet_eq_volume_restrict_openCubeSet]
  set V := volumeAverage (openCubeSet (originCube d l)) f with hV
  set M : ℕ → ℝ := fun n ↦ sSup ((fun P ↦ coarseJ P a σ) '' triadicSubcubes 1 0 l (l - n))
    with hM
  have hM0 : ∀ n, 0 ≤ M n := fun n ↦
    Real.sSup_nonneg (by rintro _ ⟨P, _, rfl⟩; exact coarseJ_nonneg ..)
  have hf0 : ∀ᵐ y ∂volume.restrict (openCubeSet (originCube d l)), 0 ≤ f y := by
    obtain ⟨lam, hlam, h⟩ := ha.2
    filter_upwards [h] with y hy
    exact (mul_nonneg hlam.le (vecNormSq_nonneg _)).trans (hy _)
  have hV0 : 0 ≤ V :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae hf0)
  -- one scale
  have hlevel : ∀ n : ℕ,
      cubeBesovNegativeVectorDepthAverage (originCube d l)
        (fun y ↦ matVecMul (a y) (w.grad y) - σ • w.grad y) n ≤ 2 * σ * M n * V := by
    intro n
    have hkl : l - (n : ℤ) ≤ l := by lia
    have hdesc : descendantsAtScale (originCube d l) (l - n) =
        descendantsAtDepth (originCube d l) n := by
      rw [descendantsAtScale_eq_descendantsAtDepth (originCube d l)
        (show l - (n : ℤ) ≤ (originCube d l).scale from hkl)]
      exact congrArg _ (show (l - (l - (n : ℤ))).toNat = n by lia)
    have hcube : ∀ P ∈ descendantsAtDepth (originCube d l) n,
        vecNormSq (cubeAverageVec P fun y ↦ matVecMul (a y) (w.grad y) - σ • w.grad y) ≤
          2 * σ * M n * cubeAverage P f := by
      intro P hP
      have hPsub : openCubeSet P ⊆ openCubeSet (originCube d l) :=
        openCubeSet_subset_of_mem_descendantsAtDepth hP
      have hP' := (Algsuperdiff.Section4.Provider.Annular.mem_descendantsAtScale_originCube_iff
        hkl P).1 (hdesc.symm ▸ hP)
      have hPrect : rotCube (1 : Mat d)
          (0 + (3 : ℝ) ^ (l - n) • fun i ↦ (P.index i : ℝ)) (l - n) = openCubeSet P := by
        rw [hone, zero_add, openCubeSet_eq_cube P, hP'.1]
      have haP : IsUniformlyElliptic (openCubeSet P) a :=
        ⟨fun i j ↦ (ha.1 i j).mono_measure (Measure.restrict_mono hPsub le_rfl),
          ha.2.imp fun lam h ↦ ⟨h.1, ae_restrict_of_ae_restrict_of_subset hPsub h.2⟩⟩
      have h216 := compare_vecNorm_fluxDefect_le haP hσ (w.restrict (isOpen_openCubeSet P) hPsub)
        (Algsuperdiff.Section4.Provider.ExcessDecay.isDivFormWeakSolutionOn_restrict
          (isOpen_openCubeSet P) hPsub hw)
      change Book.Ch02.vecNorm (volumeAverageVec (openCubeSet P)
          fun y ↦ matVecMul (a y) (w.grad y) - σ • w.grad y) ≤
        Real.sqrt (2 * σ * coarseJ (openCubeSet P) a σ) *
          Real.sqrt (volumeAverage (openCubeSet P) f) at h216
      rw [volumeAverageVec_openCubeSet_eq_cubeAverageVec, havg] at h216
      have hJ : coarseJ (openCubeSet P) a σ ≤ M n := by
        have hfin : (triadicSubcubes (1 : Mat d) 0 l (l - n)).Finite := by
          refine ((finite_cellIndex_of_le hkl).image fun z : Fin d → ℤ ↦
            rotCube (1 : Mat d) (0 + (3 : ℝ) ^ (l - (n : ℤ)) • fun i ↦ (z i : ℝ))
              (l - n)).subset ?_
          rintro _ ⟨z, hz, rfl⟩
          exact ⟨z, hz, rfl⟩
        exact le_csSup (hfin.image _).bddAbove ⟨_, ⟨P.index, hP'.2, hPrect.symm⟩, rfl⟩
      have hP0 : 0 ≤ cubeAverage P f := by
        rw [← havg]
        exact mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
          (integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hPsub hf0))
      have hJ0 : 0 ≤ coarseJ (openCubeSet P) a σ := coarseJ_nonneg ..
      have h := pow_le_pow_left₀ (Book.Ch02.vecNorm_nonneg _) h216 2
      rw [Book.Ch02.vecNorm_sq_eq_vecNormSq, mul_pow,
        Real.sq_sqrt (mul_nonneg (by positivity) hJ0), Real.sq_sqrt hP0] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hJ (by positivity)) hP0)
    have hVn : V = descendantsAverage (originCube d l) n fun P ↦ cubeAverage P f :=
      (havg (originCube d l)).trans
        (cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn _ n f hfint')
    unfold cubeBesovNegativeVectorDepthAverage
    rw [hVn]
    unfold descendantsAverage
    rw [mul_left_comm, Finset.mul_sum (a := 2 * σ * M n)]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hcube) (by positivity)
  -- the sum over the scales
  set c : ℝ := 1 - (3 : ℝ) ^ (-(2 * s)) with hc
  have hc0 : 0 < c :=
    sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hsum : HasSum (fun n : ℕ ↦ 2 * σ * V * c⁻¹ * ((3 : ℝ) ^ (s * l)) ^ 2 *
        (c * (3 : ℝ) ^ (-(2 * s) * n) * M n))
      (2 * σ * V * c⁻¹ * ((3 : ℝ) ^ (s * l)) ^ 2 * homogErrorS s 1 0 l a σ ^ 2) :=
    (hasSum_homogErrorS_sq h1mem haQ hs hσ).mul_left _
  have hterm0 : ∀ n : ℕ, 0 ≤ 2 * σ * V * c⁻¹ * ((3 : ℝ) ^ (s * l)) ^ 2 *
      (c * (3 : ℝ) ^ (-(2 * s) * n) * M n) := fun n ↦ by
    have := hM0 n
    positivity
  have hrhs : 2 * σ * c⁻¹ * ((3 : ℝ) ^ (s * l)) ^ 2 * homogErrorS s 1 0 l a σ ^ 2 * V =
      2 * σ * V * c⁻¹ * ((3 : ℝ) ^ (s * l)) ^ 2 * homogErrorS s 1 0 l a σ ^ 2 := by ring
  rw [hrhs, ← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hterm0 hsum.summable,
    besovNegSeminorm_sq_eq_tsum_depthAverage]
  refine ENNReal.tsum_le_tsum fun n ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg three_pos.le _)]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hlevel n)
    (Real.rpow_nonneg three_pos.le _)).trans_eq ?_)
  have h3 : (3 : ℝ) ^ (2 * s * ((l - n : ℤ) : ℝ)) =
      ((3 : ℝ) ^ (s * l)) ^ 2 * (3 : ℝ) ^ (-(2 * s) * n) := by
    rw [← Real.rpow_mul_natCast three_pos.le, ← Real.rpow_add three_pos]
    congr 1
    push_cast
    ring
  rw [h3]
  field_simp

/-- **ABK26 (2.78) on rotated cubes**, in `B^{-s}_{2,2}`: for `∇·a∇w = 0` in `Q = R(x + □_l)`,
`[(a - σ)∇w]_{B^{-s}_{2,2}(Q)} ≤ (2σ/(1 - 3^{-2s}))^{1/2} 3^{sl} ℰ_s(Q;a,σ) ‖s^{1/2}∇w‖`. -/
theorem besovNegSeminorm_fluxDefect_le [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    (w : H1Function (rotCube R x l)) (hw : IsDivFormWeakSolutionOn a (rotCube R x l) w 0) :
    besovNegSeminorm s R x l (fun y ↦ matVecMul (a y) (w.grad y) - σ • w.grad y) ≤
      ENNReal.ofReal (Real.sqrt (2 * σ * (1 - (3 : ℝ) ^ (-(2 * s)))⁻¹) * (3 : ℝ) ^ (s * l) *
        homogErrorS s R x l a σ *
        Real.sqrt (volumeAverage (rotCube R x l)
          fun y ↦ vecDot (w.grad y) (matVecMul (a y) (w.grad y)))) := by
  have : IsFiniteMeasure (volume.restrict (rotCube R x l)) :=
    (measurePreserving_rigid hR x l).map_eq ▸
      Measure.isFiniteMeasure_map (volume.restrict (openCubeSet (originCube d l))) _
  have hpre : openCubeSet (originCube d l) =
      (fun y ↦ matVecMul R (y + x)) ⁻¹' rotCube R x l := by
    have h := preimage_rigid_rotCube hR x 0 l
    rw [add_zero, cube_zero_eq] at h
    exact h.symm
  have ha' : IsUniformlyElliptic (openCubeSet (originCube d l)) (rigidPull R x a) :=
    ha.rigidPull hR hpre
  set w' := H1Function.rigidPull hR x l w with hw'
  have hw'g : w'.grad = rigidPullVec R x w.grad :=
    funext fun y ↦ H1Function.rigidPull_grad hR x l w y
  have hsol : IsDivFormWeakSolutionOn (rigidPull R x a) (openCubeSet (originCube d l)) w' 0 := by
    have h := isDivFormWeakSolutionOn_rigidPull hR hw
    rwa [show rigidPullVec R x 0 = (0 : Vec d → Vec d) from
      funext fun y ↦ Matrix.mulVec_zero _] at h
  have hwL : MemVectorL2 (rotCube R x l) w.grad := MemLp.of_eval fun i ↦ w.gradMemL2 i
  have hflux : MemVectorL2 (rotCube R x l)
      fun y ↦ matVecMul (a y) (w.grad y) - σ • w.grad y :=
    (compare_memVectorL2_flux ha hwL).sub (hwL.const_smul σ)
  have hpull : (fun y ↦ matVecMul (rigidPull R x a y) (w'.grad y) - σ • w'.grad y) =
      rigidPullVec R x fun y ↦ matVecMul (a y) (w.grad y) - σ • w.grad y := by
    funext y
    rw [hw'g, matVecMul_rigidPull_rigidPullVec hR]
    change (matTranspose R).mulVec _ - σ • (matTranspose R).mulVec _ = (matTranspose R).mulVec _
    rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
  have herr : homogErrorS s 1 0 l (rigidPull R x a) σ = homogErrorS s R x l a σ := by
    have h1 : matVecMul (matTranspose (1 : Mat d)) x = x := by
      change Matrix.mulVec (Matrix.transpose (1 : Mat d)) x = x
      rw [Matrix.transpose_one, Matrix.one_mulVec]
    unfold homogErrorS
    rw [homogError_rigidPull (one_mem _), mul_one, h1, zero_add]
  have henergy : volumeAverage (openCubeSet (originCube d l))
        (fun y ↦ vecDot (w'.grad y) (matVecMul (rigidPull R x a y) (w'.grad y))) =
      volumeAverage (rotCube R x l) fun y ↦ vecDot (w.grad y) (matVecMul (a y) (w.grad y)) := by
    rw [hw'g]
    exact volumeAverage_energy_rigidPull hR x l a w.grad
  have h := homogJ_besov_fluxDefect_origin ha' hs hσ w' hsol
  rw [hpull, besovNegSeminorm_rigidPullVec hR s x l hflux, herr, henergy] at h
  have hc0 : 0 ≤ (1 - (3 : ℝ) ^ (-(2 * s)))⁻¹ := inv_nonneg.2
    (sub_nonneg.2 (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)))
  set E := homogErrorS s R x l a σ with hE
  set V := volumeAverage (rotCube R x l)
    fun y ↦ vecDot (w.grad y) (matVecMul (a y) (w.grad y)) with hV
  have hE0 : 0 ≤ E := homogErrorS_nonneg hs ..
  have hV0 : 0 ≤ V := by
    obtain ⟨lam, hlam, hco⟩ := ha.2
    refine mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae ?_)
    filter_upwards [hco] with y hy
    exact (mul_nonneg hlam.le (vecNormSq_nonneg _)).trans (hy _)
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h.trans_eq ?_)
  rw [← ENNReal.ofReal_pow (by positivity), mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (mul_nonneg (by positivity) hc0), Real.sq_sqrt hV0]

end AnomalousScaling
