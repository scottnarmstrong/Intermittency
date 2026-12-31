module

public import AnomalousScaling.Prelim.Perturb.UnitTransport
public import AnomalousScaling.Prelim.Defs.Weighted
public import Algsuperdiff.Frozen.Section24.PerturbCoeffOn
public import Algsuperdiff.Frozen.Section24.UnitCubeSkewW2Infinity
import Algsuperdiff.Section24.Sensitivity.Provider.Path.Densities
import Homogenization.Internal.Ch02.Adapters
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.CoarseGaugeCoeffField

/-!
# Transport of smooth perturbations and their responses
-/

public section

open Homogenization Homogenization.Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Section24
open Algsuperdiff.Section24.Sensitivity.Provider.Path (perturbCoeffOn_toCoeffField_apply)
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open Homogenization.Internal.Ch02 (book_responseJ_eq_ResponseJ)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

theorem perturb_elliptic_restrict {U V : Set (Vec d)} {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) (hV : V ⊆ U) : IsUniformlyElliptic V a := by
  obtain ⟨hm, lam, hl, h⟩ := ha
  exact ⟨fun i j ↦ (hm i j).mono_measure (Measure.restrict_mono hV le_rfl),
    lam, hl, ae_restrict_of_ae_restrict_of_subset hV h⟩

theorem perturb_elliptic_adjoint {U : Set (Vec d)} {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) : IsUniformlyElliptic U (adjointCoeffField a) := by
  obtain ⟨hm, lam, hl, h⟩ := ha
  refine ⟨fun i j ↦ hm j i, lam, hl, h.mono fun x hx v ↦ (hx v).trans_eq ?_⟩
  rw [show adjointCoeffField a x = matTranspose (a x) from rfl, vecDot_matVecMul_transpose, vecDot_comm]

theorem perturb_elliptic_add {U : Set (Vec d)} (hU : MeasurableSet U)
    {a : CoeffField d} (ha : IsUniformlyElliptic U a) {K : Vec d → Mat d}
    (hK : IsSkewW2Infty U K) {H : Mat d} (hH : matTranspose H = -H)
    {M : ℝ} (hM : ∀ x ∈ U, matrixNorm (K x - H) ≤ M) :
    IsUniformlyElliptic U (fun x ↦ a x + (K x - H)) := by
  have hKc : ContinuousOn K U := fun x hx ↦ (hK.2.1 x hx).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun x ↦ K x - H) U := hKc.sub continuousOn_const
  have hm (i j : Fin d) : MemLp (fun x ↦ (K x - H) i j) ∞ (volume.restrict U) := by
    have hc' : ContinuousOn (fun x ↦ (K x - H) i j) U :=
      ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.continuous.comp_continuousOn hc)
    refine memLp_top_of_bound (hc'.aemeasurable hU).aestronglyMeasurable M ?_
    filter_upwards [ae_restrict_mem hU] with x hx
    rw [Real.norm_eq_abs]
    exact (abs_entry_le_matrixOperatorNorm _ i j).trans
      ((matrixNorm_eq_matrixOperatorNorm _).symm.trans_le (hM x hx))
  obtain ⟨hm', lam, hlam, hae⟩ := ha
  refine ⟨fun i j ↦ (hm' i j).add (hm i j), lam, hlam, ?_⟩
  filter_upwards [hae, ae_restrict_mem hU] with x hx hxU
  have hsk : matTranspose (K x - H) = -(K x - H) := by
    change (K x - H).transpose = _
    rw [Matrix.transpose_sub, show (K x).transpose = -(K x) from hK.1 x hxU,
      show H.transpose = -H from hH]
    abel
  intro v
  rw [add_matVecMul, vecDot_add_right, vecDot_matVecMul_self_eq_zero_of_transpose_eq_neg hsk,
    add_zero]
  exact hx v

theorem perturb_unit_response [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a)
    (b : CoeffOn (cubeDomain (originCube d 0)))
    (hb : b.toCoeffField =ᵐ[volume.restrict (openCubeSet (originCube d 0))]
      (fun z ↦ rigidPull R x a ((3 : ℝ) ^ l • z))) (p q : Vec d) :
    ResponseJ (rotCube R x l) p q a = responseJ _ b
      (matVecMul (matTranspose R) p) (matVecMul (matTranspose R) q) := by
  obtain ⟨c, hc, he, -⟩ := exists_unitCube_coeffOn_rotCube hR ha
  exact (he p q).trans (responseJ_eq_ofAEEq (hc.trans hb.symm) _ _)

/-- The coarse response is preserved when a rotated cube is pulled back to
the unit cube. -/
theorem perturb_coarseJ_unit [NeZero d] {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a)
    (b : CoeffOn (cubeDomain (originCube d 0)))
    (hb : b.toCoeffField =ᵐ[volume.restrict (openCubeSet (originCube d 0))]
      (fun z ↦ rigidPull R x a ((3 : ℝ) ^ l • z))) (σ : ℝ) :
    coarseJ (rotCube R x l) a σ = coarseJ (cubeDomain (originCube d 0)) b.toCoeffField σ := by
  have ht : b.transpose.toCoeffField =ᵐ[volume.restrict (openCubeSet (originCube d 0))]
      (fun z ↦ rigidPull R x (adjointCoeffField a) ((3 : ℝ) ^ l • z)) := by
    filter_upwards [hb] with z hz
    change (b.toCoeffField z).transpose = _
    rw [hz, rigidPull, rigidPull]
    change (R.transpose * a _ * R).transpose = R.transpose * (a _).transpose * R
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hsmul (c : ℝ) (e : Vec d) :
      matVecMul (matTranspose R) (c • e) = c • matVecMul (matTranspose R) e :=
    Matrix.mulVec_smul _ c _
  refine congrArg sSup (Set.ext fun m ↦ ?_)
  simp only [coarseJValueSet, Set.mem_ofPred_eq, perturb_unit_response hR ha b hb,
    perturb_unit_response hR (perturb_elliptic_adjoint ha) b.transpose ht, hsmul,
    book_responseJ_eq_ResponseJ]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨matVecMul (matTranspose R) e,
      (vecNorm_matVecMul_orthogonal (orthogonal_transpose_mem hR) e).trans he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    refine ⟨matVecMul R e, (vecNorm_matVecMul_orthogonal hR e).trans he, ?_⟩
    rw [matVecMul_transpose_matVecMul hR]
    rfl

/-- Adding a skew field commutes with the coefficient transport. -/
theorem perturb_unit_add_aeeq {R : Mat d} {x : Vec d} {l : ℤ} {a : CoeffField d}
    {b : CoeffOn (cubeDomain (originCube d 0))}
    (hb : b.toCoeffField =ᵐ[volume.restrict (openCubeSet (originCube d 0))]
      (fun z ↦ rigidPull R x a ((3 : ℝ) ^ l • z)))
    {h : UnitCubeSkewW2Infinity d} {K : CoeffField d}
    (hh : h.toLInfSkewMatrixFieldOn.1.1 =
      (fun z ↦ rigidPull R x K ((3 : ℝ) ^ l • z))) :
    (perturbCoeffOn _ b h.toLInfSkewMatrixFieldOn 1).toCoeffField
        =ᵐ[volume.restrict (openCubeSet (originCube d 0))]
      (fun z ↦ rigidPull R x (fun y ↦ a y + K y) ((3 : ℝ) ^ l • z)) := by
  filter_upwards [hb] with z hz
  rw [perturbCoeffOn_toCoeffField_apply, one_smul, hz, hh]
  simp only [rigidPull, Matrix.mul_add, Matrix.add_mul]

end AnomalousScaling
