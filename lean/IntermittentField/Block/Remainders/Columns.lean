module

public import AnomalousScaling.Frozen.Defs.matInner
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.pairIndex
public import AnomalousScaling.Proof.Recurrence.Matrix
import AnomalousScaling.FirstOrder.Decoupling.Upper
import AnomalousScaling.Proof.Recurrence.Sampling

/-! # Frobenius norms as sums over coordinate rows

`|A|_F² = Σ_α |Aᵗ e_α|²` (§6.3, Step 2), the matching linearity of the pair-cell average, and the
bound `|(BΣ)ᵗ e| ≤ |Σ| |Bᵗ e|`.
-/

public section

open Homogenization Homogenization.Book.Ch02 AnomalousScaling

namespace IntermittentField

variable {d : ℕ}

/-- `|Aᵗ e_α|² = Σ_j A_{αj}²`. -/
theorem bkrem_vecNorm_sq_transpose_single (A : Mat d) (α : Fin d) :
    vecNorm (matVecMul (matTranspose A) (Pi.single α 1)) ^ 2 = ∑ j, A α j * A α j := by
  rw [vecNorm_sq_eq_vecNormSq]
  simp [vecNormSq, vecDot, matVecMul, matTranspose, Pi.single_apply]

/-- `⟨A, A⟩ = Σ_α |Aᵗ e_α|²`. -/
theorem bkrem_matInner_self_eq_sum (A : Mat d) :
    matInner A A = ∑ α, vecNorm (matVecMul (matTranspose A) (Pi.single α 1)) ^ 2 := by
  simp only [bkrem_vecNorm_sq_transpose_single]
  exact FirstOrder.dec_matInner_eq A A

/-- A coordinate vector has norm one. -/
theorem bkrem_vecNorm_single (α : Fin d) : vecNorm (Pi.single α 1 : Vec d) = 1 := by
  have h : vecNorm (Pi.single α 1 : Vec d) ^ 2 = 1 := by
    rw [vecNorm_sq_eq_vecNormSq]
    simp [vecNormSq, vecDot, Pi.single_apply]
  nlinarith [vecNorm_nonneg (Pi.single α 1 : Vec d)]

/-- `|(BS)ᵗ e| ≤ |S| |Bᵗ e|`. -/
theorem bkrem_vecNorm_transpose_mul_le (B S : Mat d) (e : Vec d) :
    vecNorm (matVecMul (matTranspose (B * S)) e) ≤
      matrixOperatorNorm S * vecNorm (matVecMul (matTranspose B) e) := by
  have h : matVecMul (matTranspose (B * S)) e =
      matVecMul (matTranspose S) (matVecMul (matTranspose B) e) := by
    rw [matVecMul_mul]
    simp [matTranspose, Matrix.transpose_mul]
  rw [h]
  refine (vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm _ _).trans ?_
  rw [Proof.matrixOperatorNorm_matTranspose]

/-- The pair-cell average commutes with finite sums. -/
theorem bkrem_pairCellAvg_sum {n L' L m : ℤ} {ι : Type*} (s : Finset ι)
    (f : ι → ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → ℝ) :
    pairCellAvg (fun i y ↦ ∑ a ∈ s, f a i y) = ∑ a ∈ s, pairCellAvg (f a) := by
  classical
  let : Fintype (Σ i : pairIndex d n L' L m, pairCells d n L' i.1) :=
    @Fintype.ofFinite _ (Proof.finite_pairCellSigma d n L' L m)
  simp only [Proof.pairCellAvg_eq_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
end IntermittentField
