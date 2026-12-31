module

public import AnomalousScaling.Proof.Recurrence.Matrix
public import AnomalousScaling.Frozen.Defs.obsRemV
public import AnomalousScaling.Frozen.Defs.obsRemW
public import AnomalousScaling.Frozen.Defs.obsChild
public import AnomalousScaling.Frozen.Defs.obsGrand
import AnomalousScaling.Proof.Recurrence.Expansion

/-! # The cell algebra in the recurrence -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise RealInnerProductSpace

namespace AnomalousScaling.Proof

variable {d : ℕ} {n L' L m : ℤ}

private theorem transposeObservation_mul (A B : Mat d) (x : Vec d) :
    matVecMul (matTranspose (A * B)) x = matVecMul (matTranspose B) (matVecMul (matTranspose A) x) := by
  change (A * B).transpose.mulVec x = B.transpose.mulVec (A.transpose.mulVec x)
  rw [Matrix.transpose_mul, Matrix.mulVec_mulVec]

private theorem transposeObservation_sub (A B : Mat d) (x : Vec d) :
    matVecMul (matTranspose (A - B)) x = matVecMul (matTranspose A) x - matVecMul (matTranspose B) x := by
  funext i
  simp only [matVecMul, matTranspose, Pi.sub_apply, Matrix.transpose_apply, Matrix.sub_apply,
    sub_mul, Finset.sum_sub_distrib]

/-- The two majorants control the fresh and linear observations and the full Taylor error, for
arbitrary vectors: `c` stands for the child, `x` for the grandchild and `f` for the parent. -/
theorem recurrence_vector_pointwise_error [NeZero d] {p : ℝ} (hp : 2 ≤ p)
    (x c f v w : Vec d) (P S T : Mat d)
    (hv : matVecMul (matTranspose T) c = matVecMul (matTranspose P) x + v)
    (hw : f = matVecMul (matTranspose T) c + matVecMul (matTranspose S) x + w) :
    let s := Real.exp (matrixOperatorNorm (P - 1)) * vecNorm x
    let t := vecNorm v + matrixOperatorNorm S * vecNorm x
    let R := s + 2 * t
    let W := vecNorm w
    let fresh := matVecMul (matTranspose T) c
    let Q := matInner (recurrenceTest p x P) S
    vecNorm fresh ^ p ≤ R ^ p ∧ |Q| ≤ R ^ p ∧
    |vecNorm f ^ p - vecNorm fresh ^ p - p * Q| ≤
      2 * p ^ 2 * (R ^ (p - 2) * t ^ 2) + p * (W * (R + W) ^ (p - 1)) := by
  intro s t R W fresh Q
  let X := x
  let a := matVecMul (matTranspose P) X
  let u := matVecMul (matTranspose S) X
  have hv : a + v = fresh := hv.symm
  have hw : fresh + u + w = f := hw.symm
  have ha : vecNorm a ≤ s := by
    have hh := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose P) X
    rw [matrixOperatorNorm_matTranspose] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (matrixOperatorNorm_le_exp_sub_one P) (vecNorm_nonneg _))
  have hσ : 0 ≤ matrixOperatorNorm S * vecNorm X :=
    mul_nonneg (matrixOperatorNorm_nonneg _) (vecNorm_nonneg _)
  have hvt : vecNorm v ≤ t := le_add_of_nonneg_right hσ
  have hut : vecNorm u ≤ t := by
    have hh := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (matTranspose S) X
    rw [matrixOperatorNorm_matTranspose] at hh
    exact hh.trans (le_add_of_nonneg_left (vecNorm_nonneg _))
  have hs0 : 0 ≤ s := (vecNorm_nonneg _).trans ha
  have ht : 0 ≤ t := (vecNorm_nonneg _).trans hvt
  let eu : Vec d → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
  have hσQ : Q = inner ℝ (recurrenceVectorPower p (eu a)) (eu u) := by
    dsimp only [Q, recurrenceTest]
    rw [matInner_vecMulVec]
    change vecDot (recurrenceVectorPower p (eu a)).ofLp u = _
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [vecDot, dotProduct, star_trivial, Pi.star_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ (u j)
  have hfresh : ‖eu a + eu v‖ ≤ R := by
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖eu a‖ ≤ s := ha
    have h2 : ‖eu v‖ ≤ t := hvt
    dsimp [R]
    linarith only [h1, h2, ht]
  have hRf : vecNorm fresh ≤ R := by
    rw [← hv]
    exact hfresh
  refine ⟨Real.rpow_le_rpow (vecNorm_nonneg _) hRf (by linarith), ?_, ?_⟩
  · rw [hσQ]
    have hA : ‖eu a‖ ≤ R := ha.trans (by dsimp [R]; linarith)
    have hU : ‖eu u‖ ≤ R := hut.trans (by dsimp [R]; linarith)
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [norm_recurrenceVectorPower hp]
    refine (mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) hA (by linarith)) hU (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add_one' ((norm_nonneg _).trans hA) (by linarith : p - 1 + 1 ≠ 0), sub_add_cancel]
  · have hh := recurrence_pointwise_error hp (eu a) (eu v) (eu u) (eu w) ha hvt hut
    have h₁ : eu a + eu v = eu fresh := congrArg eu hv
    have h₂ : eu fresh + eu u + eu w = eu f := congrArg eu hw
    rw [h₁, h₂] at hh
    rw [hσQ]
    exact hh.trans_eq (by rw [show ‖eu w‖ = W from rfl]; dsimp only [R]; ring)

/-- The first identity of the block: the fresh child is the lagged grandchild and `𝐫^v`. -/
theorem recurrence_child_eq_grand_add (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (e' : Vec d) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :
    matVecMul (matTranspose (1 + blockFresh M hs i ω)) (obsChild M hs e' y ω) =
      matVecMul (matTranspose (laggedFactor M hs i ω)) (obsGrand M hs e' y ω) +
        obsRemV M hs e' y ω := by
  have h : obsRemV M hs e' y ω =
      matVecMul (matTranspose (1 + blockFresh M hs i ω)) (obsChild M hs e' y ω) -
        matVecMul (matTranspose (laggedFactor M hs i ω)) (obsGrand M hs e' y ω) := by
    dsimp only [obsRemV, remainderV]
    rw [transposeObservation_sub, transposeObservation_mul, transposeObservation_mul]
    rfl
  rw [h, add_sub_cancel]

/-- The second identity of the block: the parent is the fresh child, the slope term and `𝐫^w`. -/
theorem recurrence_parent_eq_child_add (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (e' : Vec d) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1) (ω : ℤ → ShellField d) :
    matVecMul (matTranspose (parentCell M hs y ω)) e' =
      matVecMul (matTranspose (1 + blockFresh M hs i ω)) (obsChild M hs e' y ω) +
        matVecMul (matTranspose (coarseSlope M hs i ω)) (obsGrand M hs e' y ω) +
          obsRemW M hs e' y ω := by
  have h : obsRemW M hs e' y ω = matVecMul (matTranspose (parentCell M hs y ω)) e' -
      matVecMul (matTranspose (1 + blockFresh M hs i ω)) (obsChild M hs e' y ω) -
        matVecMul (matTranspose (coarseSlope M hs i ω)) (obsGrand M hs e' y ω) := by
    dsimp only [obsRemW, remainderW]
    rw [transposeObservation_sub, transposeObservation_sub,
      transposeObservation_mul, transposeObservation_mul]
    rfl
  rw [h]
  abel

/-- The two majorants control the fresh and linear observations and the full Taylor error. -/
theorem recurrence_block_pointwise_error (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (e' : Vec d) {p : ℝ} (hp : 2 ≤ p) (i : pairIndex d n L' L m) (y : pairCells d n L' i.1)
    (ω : ℤ → ShellField d) :
    let X := obsGrand M hs e' y ω
    let P := laggedFactor M hs i ω
    let S := coarseSlope M hs i ω
    let s := Real.exp (matrixOperatorNorm (P - 1)) * vecNorm X
    let t := vecNorm (obsRemV M hs e' y ω) + matrixOperatorNorm S * vecNorm X
    let R := s + 2 * t
    let W := vecNorm (obsRemW M hs e' y ω)
    let fresh := matVecMul (matTranspose (1 + blockFresh M hs i ω)) (obsChild M hs e' y ω)
    let Q := matInner (recurrenceTest p X P) S
    vecNorm fresh ^ p ≤ R ^ p ∧ |Q| ≤ R ^ p ∧
    |vecNorm (matVecMul (matTranspose (parentCell M hs y ω)) e') ^ p - vecNorm fresh ^ p - p * Q| ≤
      2 * p ^ 2 * (R ^ (p - 2) * t ^ 2) + p * (W * (R + W) ^ (p - 1)) := by
  let : NeZero d := neZero_of_model M
  refine recurrence_vector_pointwise_error hp (obsGrand M hs e' y ω) (obsChild M hs e' y ω) _
    (obsRemV M hs e' y ω) (obsRemW M hs e' y ω) (laggedFactor M hs i ω) (coarseSlope M hs i ω)
    (1 + blockFresh M hs i ω) (recurrence_child_eq_grand_add M hs e' i y ω)
    (recurrence_parent_eq_child_add M hs e' i y ω)

end AnomalousScaling.Proof
