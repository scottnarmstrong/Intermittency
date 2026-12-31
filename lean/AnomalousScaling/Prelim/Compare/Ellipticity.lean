module

public import AnomalousScaling.Prelim.Compare.Flux
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.Pullback.Solution
import Algsuperdiff.Section4.Provider.ExcessDecay.CaccioppoliInteriorPrefactor
import Homogenization.Book.Ch03.Theorems.PublicInternalBridges.H1Transport
import Homogenization.Sobolev.PotentialSolenoidalL2

/-!
# The energy of the affine Dirichlet solution on one cube

`l.pre.compare` (`sections/05-preliminaries.tex:386-428`): the last display of clause (a),
`σ^{-1/2}‖s^{1/2}∇F(V,ξ,0;a)‖ ≤ (1 + 2ℰ_t)|ξ|`. The bound (e.pre.ellipticity) is
`AnomalousScaling.LocalStability.ellipticity_le_of_homogErrorS`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book Homogenization.Book.Ch02
open Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay

namespace AnomalousScaling

variable {d : ℕ}

/-- `ℰ_s` does not distinguish `a` from `aᵗ`. -/
theorem compare_homogErrorS_adjoint [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    homogErrorS s R x l (adjointCoeffField a) σ = homogErrorS s R x l a σ := by
  have hJ : ∀ U : Set (Vec d), coarseJ U (adjointCoeffField a) σ = coarseJ U a σ := by
    intro U
    have hadj : adjointCoeffField (adjointCoeffField a) = a :=
      funext fun y ↦ Matrix.transpose_transpose (a y)
    simp only [coarseJ, coarseJValueSet, hadj, max_comm]
  have h := hasSum_homogErrorS_sq hR (compare_isUniformlyElliptic_adjoint ha) hs hσ
  simp only [hJ] at h
  exact (sq_eq_sq₀ (homogErrorS_nonneg hs ..) (homogErrorS_nonneg hs ..)).1
    (h.unique (hasSum_homogErrorS_sq hR ha hs hσ))

/-- With symmetric part `ν Id`, the energy density is `ν|∇u|²`. -/
theorem compare_sqrt_energy {U : Set (Vec d)} {a : CoeffField d} {ν : ℝ} (hν : 0 ≤ ν)
    (has : ∀ᵐ x ∂volume.restrict U, symmPart (a x) = ν • (1 : Mat d)) (F : Vec d → Vec d) :
    Real.sqrt (volumeAverage U fun x ↦ vecDot (F x) (matVecMul (a x) (F x))) =
      Real.sqrt ν * Real.sqrt (volumeAverage U fun x ↦ vecNormSq (F x)) := by
  have h : (fun x ↦ vecDot (F x) (matVecMul (a x) (F x))) =ᵐ[volume.restrict U]
      fun x ↦ ν * vecNormSq (F x) := by
    filter_upwards [has] with x hx
    rw [← vecDot_matVecMul_symmPart, hx,
      show matVecMul (ν • (1 : Mat d)) (F x) = ν • F x from
        (Matrix.smul_mulVec ν 1 (F x)).trans (by rw [Matrix.one_mulVec])]
    simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  rw [← Real.sqrt_mul hν]
  unfold volumeAverage
  rw [integral_congr_ae h, integral_const_mul, mul_left_comm]

/-- The energy of the solution with an affine datum, on a convex domain. -/
theorem energy_affine_core {V : Set (Vec d)} (hdom : IsOpenBoundedConvexDomain V)
    (hvol : (volume V).toReal ≠ 0) {a : CoeffField d} (ha : IsUniformlyElliptic V a) {σ : ℝ}
    (hσ : 0 < σ) (ξ : Vec d) (u : H1Function V) (hu : IsDivFormWeakSolutionOn a V u 0)
    (w : H10Function V)
    (hw : w.toH1Function.toFun =ᵐ[volume.restrict V] fun y ↦ u.toFun y - vecDot ξ y)
    {E : ℝ} (hE0 : 0 ≤ E) (hJ : coarseJ V a σ ≤ E ^ 2) :
    Real.sqrt (volumeAverage V fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) ≤
      (1 + Real.sqrt 2 * E) * (Real.sqrt σ * vecNorm ξ) := by
  have : IsFiniteMeasure (volumeMeasureOn V) :=
    isFiniteMeasure_restrict.2 hdom.isBoundedDomain.isBounded.measure_lt_top.ne
  set ℓ := H1Function.affineOnIsSobolevRegularDomain hdom.isSobolevRegularDomain ξ with hℓ
  have hgrad : u.grad =ᵐ[volume.restrict V] fun y ↦ ξ + w.toH1Function.grad y := by
    have h : (ℓ + w.toH1Function).toFun =ᵐ[volume.restrict V] u.toFun := by
      filter_upwards [hw] with y hy
      change ℓ y + w.toH1Function.toFun y = u.toFun y
      rw [hy, hℓ, H1Function.affineOnIsSobolevRegularDomain_apply]
      simp only [vecDot]
      ring
    filter_upwards [Ch03.H1Function.grad_ae_eq_of_toFun_ae_eq hdom.isOpen h] with y hy
    rw [← hy]
    change ℓ.grad y + w.toH1Function.grad y = _
    rw [hℓ, H1Function.affineOnIsSobolevRegularDomain_grad]
  have hg2 : MemVectorL2 V u.grad := u.grad_memVectorL2
  have hflux := compare_memVectorL2_flux ha hg2
  have hfi : ∀ i, Integrable (fun y ↦ matVecMul (a y) (u.grad y) i) (volume.restrict V) :=
    fun i ↦ (hflux.eval i).integrable one_le_two
  have hwg : ∀ i, Integrable (fun y ↦ w.toH1Function.grad y i) (volume.restrict V) :=
    fun i ↦ (w.toH1Function.gradMemL2 i).integrable one_le_two
  have hug : ∀ i, Integrable (fun y ↦ u.grad y i) (volume.restrict V) :=
    fun i ↦ (u.gradMemL2 i).integrable one_le_two
  have hsum : ∀ (c : Vec d) (G : Vec d → Vec d), (∀ i, Integrable (fun y ↦ G y i)
      (volume.restrict V)) → ∫ y in V, vecDot c (G y) = ∑ i, c i * ∫ y in V, G y i := by
    intro c G hG
    simp only [vecDot]
    rw [integral_finsetSum _ fun i _ ↦ (hG i).const_mul (c i)]
    simp only [integral_const_mul]
  -- the mean gradient is `ξ`
  have hmean : ∀ i, ∫ y in V, u.grad y i = (volume V).toReal * ξ i := by
    intro i
    have h0 : ∫ y in V, w.toH1Function.grad y i = 0 := by
      have h := IsSolenoidalOn.const_isSolenoidalOn_of_isSobolevRegularDomain
        hdom.isSobolevRegularDomain hvol (Pi.single i 1) w
      simpa [vecDot, Pi.single_apply] using h
    rw [integral_congr_ae (g := fun y ↦ ξ i + w.toH1Function.grad y i)
        (by filter_upwards [hgrad] with y hy; rw [hy, Pi.add_apply]),
      integral_add (integrable_const _) (hwg i), h0, add_zero, integral_const, smul_eq_mul,
      measureReal_restrict_apply_univ, measureReal_def]
  -- testing the equation with `w`
  set Y := volumeAverageVec V fun y ↦ matVecMul (a y) (u.grad y) - σ • u.grad y with hY
  set X2 := volumeAverage V fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y)) with hX2
  have hflux_mean : ∀ i, ∫ y in V, matVecMul (a y) (u.grad y) i =
      (volume V).toReal * (Y i + σ * ξ i) := by
    intro i
    have h : (volume V).toReal * Y i =
        (∫ y in V, matVecMul (a y) (u.grad y) i) - σ * ∫ y in V, u.grad y i := by
      rw [hY, volumeAverageVec, volumeAverage, mul_inv_cancel_left₀ hvol, ← integral_const_mul,
        ← integral_sub (hfi i) ((hug i).const_mul σ)]
      rfl
    rw [hmean] at h
    linear_combination -h
  have htest : X2 = σ * vecNormSq ξ + vecDot ξ Y := by
    have hwL : MemVectorL2 V w.toH1Function.grad := w.toH1Function.grad_memVectorL2
    have hFw : Integrable (fun y ↦ vecDot (matVecMul (a y) (u.grad y))
        (w.toH1Function.grad y)) (volume.restrict V) :=
      integrable_finsetSum _ fun i _ ↦ (hflux.eval i).integrable_mul (hwL.eval i)
    have hFξ : Integrable (fun y ↦ vecDot ξ (matVecMul (a y) (u.grad y)))
        (volume.restrict V) := integrable_finsetSum _ fun i _ ↦ (hfi i).const_mul _
    have h0 : ∫ y in V, vecDot (matVecMul (a y) (u.grad y)) (w.toH1Function.grad y) = 0 := by
      rw [hu w]
      simp [vecDot]
    have hsplit : ∫ y in V, vecDot (u.grad y) (matVecMul (a y) (u.grad y)) =
        ∫ y in V, vecDot ξ (matVecMul (a y) (u.grad y)) := by
      rw [← add_zero (∫ y in V, vecDot ξ (matVecMul (a y) (u.grad y))), ← h0,
        ← integral_add hFξ hFw]
      refine integral_congr_ae ?_
      filter_upwards [hgrad] with y hy
      have h : ∀ G : Vec d, vecDot (u.grad y) G =
          vecDot ξ G + vecDot G (w.toH1Function.grad y) := fun G ↦ by
        rw [hy]
        simp only [vecDot, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
      exact h _
    rw [hX2, volumeAverage, hsplit, hsum ξ _ hfi]
    simp only [hflux_mean, vecNormSq, vecDot, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
    ring
  have h216 := compare_vecNorm_fluxDefect_le ha hσ u hu
  rw [← hY, ← hX2] at h216
  have hX0 : 0 ≤ X2 := by
    refine mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg_of_ae ?_)
    obtain ⟨lam, hlam, hco⟩ := ha.2
    exact hco.mono fun y hy ↦ (mul_nonneg hlam.le (vecNormSq_nonneg _)).trans (hy _)
  have hnormSq : vecNormSq ξ = vecNorm ξ ^ 2 := by
    rw [vecNorm, EuclideanSpace.norm_sq_eq]
    simp [vecNormSq, vecDot, sq]
  have hCS : vecDot ξ Y ≤ vecNorm ξ * vecNorm Y := by
    have h := real_inner_le_norm (WithLp.toLp 2 ξ : EuclideanSpace ℝ (Fin d)) (WithLp.toLp 2 Y)
    rw [PiLp.inner_apply] at h
    simpa [vecDot, vecNorm, mul_comm] using h
  have hsqrt : Real.sqrt (2 * σ * coarseJ V a σ) ≤ Real.sqrt 2 * E * Real.sqrt σ := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, mul_pow, Real.sq_sqrt hσ.le,
      Real.sq_sqrt zero_le_two]
    nlinarith only [mul_le_mul_of_nonneg_left hJ (mul_nonneg zero_le_two hσ.le)]
  set X := Real.sqrt X2 with hX
  set p := Real.sqrt σ * vecNorm ξ with hp
  have hξ0 : 0 ≤ vecNorm ξ := norm_nonneg _
  have hp0 : 0 ≤ p := mul_nonneg (Real.sqrt_nonneg _) hξ0
  have hquad : X ^ 2 ≤ p ^ 2 + Real.sqrt 2 * E * p * X := by
    have h1 : vecNorm ξ * vecNorm Y ≤ vecNorm ξ * (Real.sqrt 2 * E * Real.sqrt σ * X) :=
      mul_le_mul_of_nonneg_left
        (h216.trans (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _))) hξ0
    have h2 : p ^ 2 = σ * vecNormSq ξ := by rw [hp, mul_pow, Real.sq_sqrt hσ.le, hnormSq]
    have h3 : Real.sqrt 2 * E * p * X = vecNorm ξ * (Real.sqrt 2 * E * Real.sqrt σ * X) := by rw [hp]; ring
    rw [hX, Real.sq_sqrt hX0, ← hX, htest, h2, h3]
    linarith only [hCS, h1]
  by_contra hcon
  rw [not_le] at hcon
  have h1 : 0 ≤ Real.sqrt 2 * E * p := by positivity
  nlinarith only [hquad, hcon, h1, hp0, mul_lt_mul_of_pos_left hcon
    (show 0 < X from lt_of_le_of_lt (by positivity) hcon), mul_le_mul_of_nonneg_right hcon.le hp0]

/-- **Clause (a), last display**: the energy of the solution with the affine datum `ξ·x`. -/
theorem compare_energy_affine_le [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {σ : ℝ} (hσ : 0 < σ) (ξ : Vec d)
    (u : H1Function (rotCube R x l)) (hu : IsDivFormWeakSolutionOn a (rotCube R x l) u 0)
    (hbc : ∃ w : H10Function (rotCube R x l), w.toH1Function.toFun
      =ᵐ[volume.restrict (rotCube R x l)] fun y ↦ u.toFun y - vecDot ξ y)
    {t : ℝ} (ht : 0 < t) :
    Real.sqrt (volumeAverage (rotCube R x l)
        fun y ↦ vecDot (u.grad y) (matVecMul (a y) (u.grad y))) ≤
      (1 + 2 * homogErrorS t R x l a σ) * (Real.sqrt σ * vecNorm ξ) := by
  obtain ⟨w, hw⟩ := hbc
  have hE := homogErrorS_nonneg (a := a) (σ := σ) ht (R := R) (x := x) (l := l)
  refine (energy_affine_core (isOpenBoundedConvexDomain_rotCube hR x l)
    (by rw [volume_toReal_rotCube hR]; positivity) ha hσ ξ u hu w hw hE
    (coarseJ_le_homogErrorS_sq hR ha ht hσ)).trans <|
    mul_le_mul_of_nonneg_right (add_le_add_right ?_ 1)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_iff.2 ⟨zero_le_two, by norm_num⟩) hE

end AnomalousScaling
