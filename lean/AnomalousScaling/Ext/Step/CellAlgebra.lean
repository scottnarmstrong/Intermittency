module

public import AnomalousScaling.Ext.Decor.Cutoff
public import AnomalousScaling.Frozen.Defs.obsRemV
public import AnomalousScaling.Frozen.Defs.obsRemW
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.obsChild
import AnomalousScaling.Fresh.Vector.Moments

/-! # The cell expansion and cutoff pairing in *The multifractal structure*, §6.1

The two vector remainders and the lagged factor are the original AZ observables.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise RealInnerProductSpace

namespace AnomalousScaling.Step

open AnomalousScaling.Proof AnomalousScaling.Decor

variable {d : ℕ} {n L' L m : ℤ}

/-- The two AZ remainder identities give the base and updated vectors in Step 2. -/
theorem step_cell_vector_expansion (M : ABKModel d)
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (e' : Vec d) (i : pairIndex d n L' L m)
    (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :
    let η := obsGrand M hs e' y ω
    let z := matVecMul (matTranspose (laggedFactor M hs i ω)) η
    let r := obsRemV M hs e' y ω
    let s := matVecMul (matTranspose (coarseSlope M hs i ω)) η
    let w := obsRemW M hs e' y ω
    let ζ := matVecMul (matTranspose (1 + blockFresh M hs i ω)) (obsChild M hs e' y ω)
    z + r = ζ ∧ ζ + s + w = matVecMul (matTranspose (parentCell M hs y ω)) e' := by
  intro η z r s w ζ
  have hr : r = ζ - z := by
    dsimp only [r, obsRemV, remainderV]
    change (_ - _ : Mat d).transpose.mulVec e' = _
    rw [Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.transpose_mul, Matrix.transpose_mul,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have hw : w = matVecMul (matTranspose (parentCell M hs y ω)) e' - ζ - s := by
    dsimp only [w, obsRemW, remainderW]
    change (_ - _ - _ : Mat d).transpose.mulVec e' = _
    simp only [Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.transpose_mul, ← Matrix.mulVec_mulVec]
    rfl
  constructor
  · rw [hr]
    abel
  · rw [hw]
    abel

/-- On the plateau, the lagged matrix has the lower norm bound needed for the
localized Taylor estimate. -/
theorem step_cutoff_plateau (P : Mat d) (η : Vec d)
    (hP : matrixFrobeniusNorm (P - 1) ≤ 1 / 8) :
    slopeCutoff P = 1 ∧ vecNorm η / 2 ≤ vecNorm (matVecMul (matTranspose P) η) := by
  refine ⟨(slopeCutoff_bounds P).2.1 hP, ?_⟩
  let z := matVecMul (matTranspose P) η
  have hsub : z - η = matVecMul (matTranspose (P - 1)) η := by
    change P.transpose.mulVec η - η = (P - 1).transpose.mulVec η
    rw [Matrix.transpose_sub, Matrix.sub_mulVec, Matrix.transpose_one, Matrix.one_mulVec]
  have hdist : vecNorm (z - η) ≤ (1 / 8) * vecNorm η := by
    rw [hsub]
    have h := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose (P - 1)) η
    rw [matrixOperatorNorm_matTranspose] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      ((matrixOperatorNorm_le_matrixFrobeniusNorm (P - 1)).trans hP) (vecNorm_nonneg η))
  let eu : Vec d → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
  have ht := norm_sub_norm_le (eu η) (eu z)
  have he : ‖eu η - eu z‖ = vecNorm (z - η) := by
    rw [← norm_neg, neg_sub]
    rfl
  rw [he] at ht
  change vecNorm η - vecNorm z ≤ vecNorm (z - η) at ht
  change vecNorm η / 2 ≤ vecNorm z
  linarith only [ht, hdist, vecNorm_nonneg η]

/-- The Euclidean linear term from Taylor's estimate is the matrix pairing
used by the cutoff decorrelation estimates. -/
theorem step_cutoffSlopeTest_pair (p : ℝ) (η : Vec d) (P S : Mat d) :
    let eu : Vec d → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
    matInner (cutoffSlopeTest p η P) S =
      slopeCutoff P * inner ℝ (recurrenceVectorPower p (eu (matVecMul (matTranspose P) η)))
        (eu (matVecMul (matTranspose S) η)) := by
  intro eu
  rw [cutoffSlopeTest, recurrenceTest, matInner, matTranspose, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  change slopeCutoff P * matInner (Matrix.vecMulVec η
    (recurrenceVectorPower p (eu (matVecMul (matTranspose P) η))).ofLp) S = _
  rw [matInner_vecMulVec]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [vecDot, dotProduct, star_trivial, Pi.star_apply]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- A fixed operator-norm tolerance for both factors puts their product on
the Frobenius-norm plateau. -/
theorem step_lagged_product_on_plateau (hd : 1 ≤ d) (A B : Mat d)
    (hA : matrixOperatorNorm A ≤ 1 / (32 * d))
    (hB : matrixOperatorNorm B ≤ 1 / (32 * d)) :
    matrixFrobeniusNorm ((1 + A) * (1 + B) - 1) ≤ 1 / 8 := by
  let t : ℝ := 1 / (32 * d)
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := by
    dsimp [t]
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hsum (X Y : Mat d) :
      matrixOperatorNorm (X + Y) ≤ matrixOperatorNorm X + matrixOperatorNorm Y := by
    simpa only [add_sub_cancel_left] using
      matrixOperatorNorm_le_matrixOperatorNorm_add_matrixOperatorNorm_sub (X + Y) X
  have he : (1 + A) * (1 + B) - 1 = A + B + A * B := by noncomm_ring
  have hab : matrixOperatorNorm (A * B) ≤ t * t :=
    (matrixOperatorNorm_mul_le A B).trans (mul_le_mul hA hB (matrixOperatorNorm_nonneg _) ht)
  calc
    _ ≤ (d : ℝ) * matrixOperatorNorm ((1 + A) * (1 + B) - 1) :=
      matrixFrobeniusNorm_le_dim_mul_matrixOperatorNorm _
    _ ≤ (d : ℝ) * (3 * t) := by
      rw [he]
      have h := (hsum (A + B) (A * B)).trans (add_le_add (hsum A B) hab)
      gcongr
      linarith only [h, hA, hB, mul_le_of_le_one_left ht ht₁]
    _ ≤ _ := by
      dsimp [t]
      have hd' : (d : ℝ) ≠ 0 := by positivity
      field_simp
      linarith

end AnomalousScaling.Step
