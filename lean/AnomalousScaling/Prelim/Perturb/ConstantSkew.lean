module

public import AnomalousScaling.Prelim.Defs.Error
import Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence.CoarseGaugeCoarseMatrices
import Homogenization.Book.Ch02.Theorems.MatrixExtractionProofs

/-!
# Constant-skew invariance of lower coarse ellipticity

The ellipticity identity in AZ §5.4, Lemma 5.4(a) (source line 145).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section3.Provider.Diffusivity.ApproximateRecurrence
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

theorem IsUniformlyElliptic.add_constant_skew {U : Set (Vec d)} {a : CoeffField d}
    (ha : IsUniformlyElliptic U a) [IsFiniteMeasure (volume.restrict U)] {H : Mat d} (hH : matTranspose H = -H) :
    IsUniformlyElliptic U (fun x ↦ a x + H) := by
  obtain ⟨hm, lam, hlam, hae⟩ := ha
  refine ⟨fun i j ↦ (hm i j).add (memLp_const (H i j)), lam, hlam, ?_⟩
  filter_upwards [hae] with x hx
  intro v
  rw [add_matVecMul, vecDot_add_right, vecDot_matVecMul_self_eq_zero_of_transpose_eq_neg hH,
    add_zero]
  exact hx v

def coeffRepresentative {U : Domain d} (a : CoeffOn U) (b : CoeffField d)
    (hb : a.toCoeffField =ᵐ[volumeMeasureOn (U : Set (Vec d))] b) : CoeffOn U where
  toCoeffField := b
  lam := a.lam
  Lam := a.Lam
  lam_pos := a.lam_pos
  lam_le_Lam := a.lam_le_Lam
  aeStronglyMeasurable i j :=
    (a.aeStronglyMeasurable i j).congr (hb.mono fun x hx ↦ by
      by_cases h : x ∈ (U : Set (Vec d)) <;> simp [restrictCoeffField, h, hx])
  aeElliptic := by
    filter_upwards [a.aeElliptic, hb] with x hx he
    rwa [← he]

/-- Adding a constant skew matrix leaves the coarse lower ellipticity of every rotated cube
unchanged (AZ, source line 145). -/
theorem lowerEllipticity_add_constant_skew {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    (ha : IsUniformlyElliptic (rotCube R x l) a) {H : Mat d}
    (hH : matTranspose H = -H) (t : ℝ) :
    lowerEllipticity t (.finite 2) R x l (fun y ↦ a y + H) =
      lowerEllipticity t (.finite 2) R x l a := by
  let b : CoeffField d := fun y ↦ a y + H
  let K : Mat d := R.transpose * H * R
  have hK : matTranspose (-K) = -(-K) := by
    change (-K).transpose = -(-K)
    rw [Matrix.transpose_neg, neg_inj]
    change (R.transpose * H * R).transpose = -(R.transpose * H * R)
    change H.transpose = -H at hH
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hH, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_assoc]
  have hshift (y : Vec d) : rigidPull R x b y = rigidPull R x a y - (-K) := by
    change R.transpose * (a _ + H) * R = R.transpose * a _ * R - (-K)
    rw [Matrix.mul_add, Matrix.add_mul, sub_neg_eq_add]
  obtain ⟨F, hF⟩ := exists_isFamilyOn_rigidPull hR ha
  let : IsFiniteMeasure (volume.restrict (rotCube R x l)) :=
    isFiniteMeasure_restrict.2 (rotCube_isDomain hR x l).2.1.measure_lt_top.ne
  obtain ⟨G, hG⟩ := exists_isFamilyOn_rigidPull hR (ha.add_constant_skew hH)
  have heq (k : ℤ) (hk : k ≤ l) (Q : TriadicCube d)
      (hQ : Q ∈ descendantsAtScale (originCube d l) k) :
      Book.Ch02.sigmaStarInvCoarse (cubeDomain Q) (G.coeffOn Q) =
        Book.Ch02.sigmaStarInvCoarse (cubeDomain Q) (F.coeffOn Q) := by
    have hFQ := hF.coeffOn_aeeq hk hQ
    have hGQ := hG.coeffOn_aeeq hk hQ
    let f := coeffRepresentative (F.coeffOn Q) (rigidPull R x a) hFQ
    let g := coeffRepresentative (G.coeffOn Q) (rigidPull R x b) hGQ
    calc
      _ = Book.Ch02.sigmaStarInvCoarse (cubeDomain Q) g := sigmaStarInvCoarse_eq_ofAEEq hGQ
      _ = Book.Ch02.sigmaStarInvCoarse (cubeDomain Q) f := sigmaStarInvCoarse_sub_const_skew hK hshift
      _ = _ := (sigmaStarInvCoarse_eq_ofAEEq (a := F.coeffOn Q) (b := f) hFQ).symm
  rw [lowerEllipticity_eq hG, lowerEllipticity_eq hF]
  simp only [Book.Ch02.lambdaSq, Book.Ch02.lambdaSqFinite]
  have hmax (n : ℕ) : maxDescendantSigmaStarInvMatrixNormAtScale (originCube d l)
      ((originCube d l).scale - (n : ℤ)) G =
      maxDescendantSigmaStarInvMatrixNormAtScale (originCube d l)
        ((originCube d l).scale - (n : ℤ)) F := by
    have hn : (originCube d l).scale - (n : ℤ) ≤ l := by
      change l - (n : ℤ) ≤ l
      lia
    unfold maxDescendantSigmaStarInvMatrixNormAtScale finsetSupReal
    exact congrArg sSup (Set.image_congr fun Q hQ ↦ congrArg matrixNorm (heq _ hn Q hQ))
  simp only [hmax]

end AnomalousScaling
