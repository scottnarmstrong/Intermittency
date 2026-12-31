module

public import AnomalousScaling.Model.Core.Solution
public import AnomalousScaling.Prelim.Defs.Rotation
public import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Public
import Homogenization.Internal.Ch02.Representatives

/-!
# Coefficient families of a field on a cube

ABK26 states its multiscale quantities for CoarseGraining's `TriadicCoeffFamily`. This file
attaches such a family to a field `a` which is uniformly elliptic on `□_l`, shows that the
multiscale quantities of `□_l` do not depend on the choice, and supplies the family of the
pulled-back field `a^{R,x}` for a field which is uniformly elliptic on the rotated cube
`R(x + □_l)` (AZ §5.1, `sections/05-preliminaries.tex:21`, and `05:116`).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open scoped Pointwise ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- `F` represents the field `a` on the cube `□_l`. -/
@[expose] def IsFamilyOn (F : TriadicCoeffFamily d) (l : ℤ) (a : CoeffField d) : Prop :=
  (F.coeffOn (originCube d l)).toCoeffField
    =ᵐ[volume.restrict (openCubeSet (originCube d l))] a

/-- A family with one representative on every cube. -/
private def constFamily (b : CoeffField d) {lam Lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ Lam)
    (hb : Measurable fun x i j ↦ b x i j) (hell : ∀ x, IsEllipticMatrix lam Lam (b x)) :
    TriadicCoeffFamily d where
  coeffOn Q :=
    { toCoeffField := b
      lam := lam
      Lam := Lam
      lam_pos := hlam
      lam_le_Lam := hle
      aeStronglyMeasurable := fun i j ↦ by
        classical
        have h : Measurable fun x ↦ if x ∈ openCubeSet Q then b x i j else 0 :=
          Measurable.ite (measurableSet_openCubeSet Q)
            (measurable_pi_iff.1 (measurable_pi_iff.1 hb i) j) measurable_const
        have heq : (fun x ↦ restrictCoeffField (openCubeSet Q) b x i j) =
            fun x ↦ if x ∈ openCubeSet Q then b x i j else 0 := funext fun x ↦ by
          by_cases hx : x ∈ openCubeSet Q <;> simp [restrictCoeffField, hx]
        exact (heq ▸ h).aestronglyMeasurable
      aeElliptic := Filter.Eventually.of_forall hell }
  restrictsTo_of_subset _ := Filter.EventuallyEq.rfl

/-- Every coefficient field on `□_l` extends to a triadic family. -/
theorem exists_isFamilyOn_coeffOn {l : ℤ} (c : CoeffOn (cubeDomain (originCube d l))) :
    ∃ F : TriadicCoeffFamily d, IsFamilyOn F l c.toCoeffField := by
  classical
  let b := Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField
    (cubeDomain (originCube d l)) c
  have hell : ∀ x, IsEllipticMatrix c.lam c.Lam (b x) := fun x ↦ by
    by_cases hx : x ∈ (Homogenization.Internal.Ch02.BookCh02.goodSetData
        (cubeDomain (originCube d l)) c).set
    · simpa [b, Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField, hx] using
        (Homogenization.Internal.Ch02.BookCh02.goodSetData
          (cubeDomain (originCube d l)) c).elliptic x hx
    · simpa [b, Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField, hx] using
        Homogenization.Internal.Ch02.BookCh02.isEllipticMatrix_smul_one
          (d := d) c.lam_pos c.lam_le_Lam
  exact ⟨constFamily b c.lam_pos c.lam_le_Lam
    (Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_measurable _ c) hell,
    Homogenization.Internal.Ch02.BookCh02.pointwiseCoeffField_ae_eq _ c⟩

/-- A coercive matrix with bounded entries is elliptic in CoarseGraining's sense. -/
private theorem isEllipticMatrix_of_coercive {A : Mat d} {lam N : ℝ} (hlam : 0 < lam)
    (hN : 0 < N) (hA : ∀ ζ, lam * vecNormSq ζ ≤ vecDot ζ (matVecMul A ζ))
    (hbound : matrixFrobeniusNormSq A ≤ N) :
    IsEllipticMatrix lam (max lam (N / lam)) A := by
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]
    intro h
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have h1 := hA v
    rw [show matVecMul A v = 0 from hv0] at h1
    have h2 : vecNormSq v = 0 := by
      refine le_antisymm (le_of_mul_le_mul_left ?_ hlam) (vecNormSq_nonneg v)
      simpa [vecDot] using h1
    refine hv (funext fun i ↦ ?_)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).1
      (show ∑ j, v j * v j = 0 from h2) i (Finset.mem_univ i)
    exact mul_self_eq_zero.1 h3
  refine ⟨hlam, le_max_left _ _, hA, fun ξ ↦ ?_⟩
  set η := matVecMul A⁻¹ ξ with hη
  have hξ : matVecMul A η = ξ := by
    change A.mulVec (A⁻¹.mulVec ξ) = ξ
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have h1 : lam * vecNormSq η ≤ vecDot ξ η := by
    have h := hA η
    rw [hξ] at h
    exact h.trans_eq (dotProduct_comm η ξ)
  have h2 : vecNormSq ξ ≤ N * vecNormSq η := by
    have h := vecNormSq_matVecMul_le_matrixFrobeniusNormSq_mul_vecNormSq A η
    rw [hξ] at h
    exact h.trans (mul_le_mul_of_nonneg_right hbound (vecNormSq_nonneg η))
  have h3 : (max lam (N / lam))⁻¹ ≤ lam / N := by
    rw [← inv_div N lam]
    exact inv_anti₀ (div_pos hN hlam) (le_max_right _ _)
  calc (max lam (N / lam))⁻¹ * vecNormSq ξ
      ≤ lam / N * vecNormSq ξ := mul_le_mul_of_nonneg_right h3 (vecNormSq_nonneg ξ)
    _ ≤ lam / N * (N * vecNormSq η) := mul_le_mul_of_nonneg_left h2 (div_pos hlam hN).le
    _ = lam * vecNormSq η := by field_simp
    _ ≤ vecDot ξ η := h1

/-- A uniformly elliptic field on `□_l` (AZ Definition 3.2(a)) has a family. -/
theorem exists_isFamilyOn {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (openCubeSet (originCube d l)) a) :
    ∃ F : TriadicCoeffFamily d, IsFamilyOn F l a := by
  obtain ⟨hmem, lam, hlam, hco⟩ := ha
  have : IsFiniteMeasure (volume.restrict (openCubeSet (originCube d l))) :=
    isFiniteMeasure_restrict.2 (isBounded_openCubeSet _).measure_lt_top.ne
  have hbd : ∀ i j, ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (openCubeSet (originCube d l)),
      ‖a x i j‖ ≤ C := fun i j ↦ by
    refine ⟨(eLpNormEssSup (fun x ↦ a x i j)
      (volume.restrict (openCubeSet (originCube d l)))).toReal, ?_⟩
    have hfin : eLpNormEssSup (fun x ↦ a x i j)
        (volume.restrict (openCubeSet (originCube d l))) ≠ ∞ := by
      rw [← eLpNorm_exponent_top (hmem i j).aestronglyMeasurable]
      exact (hmem i j).eLpNorm_ne_top
    filter_upwards [enorm_ae_le_eLpNormEssSup (fun x ↦ a x i j)
      (volume.restrict (openCubeSet (originCube d l)))] with x hx
    simpa using ENNReal.toReal_mono hfin hx
  choose C hC using hbd
  set N : ℝ := (∑ i, ∑ j, C i j ^ 2) + 1 with hNdef
  have hN : 0 < N := by positivity
  have hae : ∀ᵐ x ∂volume.restrict (openCubeSet (originCube d l)),
      IsEllipticMatrix lam (max lam (N / lam)) (a x) := by
    filter_upwards [hco, ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦ hC i j] with x hx hxC
    refine isEllipticMatrix_of_coercive hlam hN hx ?_
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    rw [← sq_abs (a x i j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hxC i j) 2
  refine exists_isFamilyOn_coeffOn
    { toCoeffField := a
      lam := lam
      Lam := max lam (N / lam)
      lam_pos := hlam
      lam_le_Lam := le_max_left _ _
      aeStronglyMeasurable := fun i j ↦ ?_
      aeElliptic := hae }
  refine (hmem i j).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (measurableSet_openCubeSet (originCube d l))] with x hx
  simp [restrictCoeffField, cubeDomain_coe, hx]

/-- A field uniformly elliptic on `R(x + □_l)` has a family for its pull-back `a^{R,x}`. -/
theorem exists_isFamilyOn_rigidPull {R : Mat d} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    {x : Vec d} {l : ℤ} {a : CoeffField d} (ha : IsUniformlyElliptic (rotCube R x l) a) :
    ∃ F : TriadicCoeffFamily d, IsFamilyOn F l (rigidPull R x a) := by
  have himage : rotCube R x l =
      matVecMul R '' (x +ᵥ openCubeSet (originCube d l)) := rfl
  have hmp : MeasurePreserving (fun y ↦ matVecMul R (y + x))
      (volume.restrict (openCubeSet (originCube d l))) (volume.restrict (rotCube R x l)) := by
    have h := (measurePreserving_matVecMul_orthogonal hR).comp
      (measurePreserving_add_right volume x)
    have hpre : (fun y ↦ matVecMul R (y + x)) ⁻¹' rotCube R x l =
        openCubeSet (originCube d l) := by
      ext y
      rw [himage, Set.mem_preimage]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩
        have h' := congrArg (matVecMul (matTranspose R)) h
        rw [matVecMul_transpose_matVecMul hR, matVecMul_transpose_matVecMul hR] at h'
        change x + z = y + x at h'
        rw [add_comm y x] at h'
        exact add_left_cancel h' ▸ hz
      · intro hy
        exact ⟨y + x, ⟨y, hy, add_comm x y⟩, rfl⟩
    have h' := h.restrict_preimage (rotCube_isDomain hR x l).1.measurableSet
    rwa [show (matVecMul R ∘ fun y ↦ y + x) = fun y ↦ matVecMul R (y + x) from rfl, hpre] at h'
  refine exists_isFamilyOn ⟨fun i j ↦ ?_, ?_⟩
  · have h : (fun y ↦ rigidPull R x a y i j) =
        ∑ k, ∑ m, (R m i * R k j) • fun y ↦ a (matVecMul R (y + x)) m k := by
      funext y
      simp only [rigidPull, Matrix.mul_apply, matTranspose, Matrix.transpose_apply,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h]
    exact memLp_finsetSum' _ fun k _ ↦ memLp_finsetSum' _ fun m _ ↦
      (((ha.1 m k).comp_measurePreserving hmp)).const_smul _
  · obtain ⟨lam, hlam, hco⟩ := ha.2
    refine ⟨lam, hlam, ?_⟩
    filter_upwards [hmp.quasiMeasurePreserving.ae hco] with y hy ζ
    have h := hy (matVecMul R ζ)
    have h1 : vecNormSq (matVecMul R ζ) = vecNormSq ζ := vecDot_matVecMul_orthogonal hR ζ ζ
    have h2 : vecDot ζ (matVecMul (rigidPull R x a y) ζ) =
        vecDot (matVecMul R ζ) (matVecMul (a (matVecMul R (y + x))) (matVecMul R ζ)) := by
      have h3 : matVecMul (rigidPull R x a y) ζ = matVecMul (matTranspose R)
          (matVecMul (a (matVecMul R (y + x))) (matVecMul R ζ)) := by
        change (matTranspose R * a (matVecMul R (y + x)) * R).mulVec ζ =
          (matTranspose R).mulVec ((a (matVecMul R (y + x))).mulVec (R.mulVec ζ))
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [h3, ← vecDot_matVecMul_orthogonal hR, matVecMul_matVecMul_transpose hR]
    rw [← h1, h2]
    exact h

/-- Two families of one field agree almost everywhere on every subcube of `□_l`. -/
theorem IsFamilyOn.aeeq {F G : TriadicCoeffFamily d} {l : ℤ} {a : CoeffField d}
    (hF : IsFamilyOn F l a) (hG : IsFamilyOn G l a) {k : ℤ} (hk : k ≤ l) {Q : TriadicCube d}
    (hQ : Q ∈ descendantsAtScale (originCube d l) k) :
    CoeffOn.AEEq (F.coeffOn Q) (G.coeffOn Q) := by
  have hsub : openCubeSet Q ⊆ openCubeSet (originCube d l) :=
    openCubeSet_subset_of_mem_descendantsAtScale hk hQ
  have hF' : (F.coeffOn Q).toCoeffField =ᵐ[volume.restrict (openCubeSet Q)] a :=
    (F.restrictsTo_of_subset hsub).trans (ae_restrict_of_ae_restrict_of_subset hsub hF)
  have hG' : (G.coeffOn Q).toCoeffField =ᵐ[volume.restrict (openCubeSet Q)] a :=
    (G.restrictsTo_of_subset hsub).trans (ae_restrict_of_ae_restrict_of_subset hsub hG)
  exact hF'.trans hG'.symm

/-- A family of `a` on `□_l` represents `a` on every subcube. -/
theorem IsFamilyOn.coeffOn_aeeq {F : TriadicCoeffFamily d} {l : ℤ} {a : CoeffField d}
    (hF : IsFamilyOn F l a) {k : ℤ} (hk : k ≤ l) {Q : TriadicCube d}
    (hQ : Q ∈ descendantsAtScale (originCube d l) k) :
    (F.coeffOn Q).toCoeffField =ᵐ[volume.restrict (openCubeSet Q)] a := by
  have hsub : openCubeSet Q ⊆ openCubeSet (originCube d l) :=
    openCubeSet_subset_of_mem_descendantsAtScale hk hQ
  exact (F.restrictsTo_of_subset hsub).trans (ae_restrict_of_ae_restrict_of_subset hsub hF)

private theorem nonempty_family : Nonempty (TriadicCoeffFamily d) :=
  ⟨constFamily (fun _ ↦ (1 : ℝ) • (1 : Mat d)) one_pos le_rfl measurable_const fun _ ↦
    Homogenization.Internal.Ch02.BookCh02.isEllipticMatrix_smul_one one_pos le_rfl⟩

/-- A family of the field `a` on `□_l`, when there is one. The multiscale quantities of `□_l`
do not depend on the choice (`IsFamilyOn.aeeq`). -/
noncomputable def cubeFamily (l : ℤ) (a : CoeffField d) : TriadicCoeffFamily d :=
  @Classical.epsilon _ nonempty_family fun F ↦ IsFamilyOn F l a

theorem isFamilyOn_cubeFamily {l : ℤ} {a : CoeffField d}
    (h : ∃ F : TriadicCoeffFamily d, IsFamilyOn F l a) : IsFamilyOn (cubeFamily l a) l a :=
  Classical.epsilon_spec h

end AnomalousScaling
