module

public import Homogenization.Book.Ch02.Matrices
import Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Discharge.TransposeGauge
import Homogenization.Book.Ch02.Theorems.MagicIdentities
import Homogenization.Book.Ch02.Theorems.MatrixExtractionProofs
import Homogenization.Book.Ch02.Theorems.MatrixPositivity

/-!
# The coarse-grained matrices of the adjoint field

ABK26 (2.20), cited in AZ Lemma 5.2(j) (`sections/05-preliminaries.tex:111`): the matrices of the
field `aᵗ` are `σ(U; aᵗ) = σ(U; a)`, `σ_*(U; aᵗ) = σ_*(U; a)` and `κ(U; aᵗ) = -κ(U; a)`. The
equality for `σ_*⁻¹` is in the library. For `κ` and `σ` we compare the formulas of `J(U,p,q; aᵗ)` in
the matrices of `aᵗ` and in those of `a` at `q = κ(a) p` and at `q = -κ(aᵗ) p`.
-/

public section

open Homogenization Homogenization.Book Homogenization.Book.Ch02

namespace AnomalousScaling

variable {d : ℕ}

private theorem adjoint_kappa_and_sigma (U : Domain d) (a : CoeffOn U) (p : Vec d) :
    matVecMul (Ch02.kappaCoarse U a) p + matVecMul (Ch02.kappaCoarse U a.transpose) p = 0 ∧
      vecDot p (matVecMul (Ch02.sigmaCoarse U a.transpose) p) =
        vecDot p (matVecMul (Ch02.sigmaCoarse U a) p) := by
  set S := Ch02.sigmaStarInvCoarse U a
  set v := matVecMul (Ch02.kappaCoarse U a) p
  set v' := matVecMul (Ch02.kappaCoarse U a.transpose) p
  have hS : Ch02.sigmaStarInvCoarse U a.transpose = S :=
    Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Discharge.sigmaStarInvCoarse_transpose U a
  have h : ∀ q : Vec d,
      1 / 2 * vecDot p (matVecMul (Ch02.sigmaCoarse U a.transpose) p) +
          1 / 2 * vecDot (q + v') (matVecMul S (q + v')) =
        1 / 2 * vecDot p (matVecMul (Ch02.sigmaCoarse U a) p) +
          1 / 2 * vecDot (q - v) (matVecMul S (q - v)) := fun q ↦ by
    have h1 := responseJ_eq_coarseMatrices_formula_canonical U a.transpose p q
    have h2 := (responseMagicIdentitiesTheory U a).adjoint_quadratic p q
    rw [hS] at h1
    linarith only [h1, h2]
  have h0 : vecDot (0 : Vec d) (matVecMul S 0) = 0 := by simp [vecDot]
  have h1 := h v
  have h2 := h (-v')
  rw [sub_self, h0] at h1
  have hneg : -v' - v = -(v + v') := by abel
  rw [neg_add_cancel, h0, hneg, matVecMul_neg, vecDot_neg_left, vecDot_neg_right, neg_neg] at h2
  have hq : vecDot (v + v') (matVecMul S (v + v')) = 0 := by linarith only [h1, h2]
  refine ⟨?_, by linarith only [h1, hq]⟩
  by_contra hne
  have hpos := (sigmaStarInvCoarse_posDef U a).dotProduct_mulVec_pos hne
  exact hpos.ne' hq

/-- **ABK26 (2.20), the coupling matrix**: `κ(U; aᵗ) = -κ(U; a)`. -/
theorem kappaCoarse_transpose (U : Domain d) (a : CoeffOn U) :
    Ch02.kappaCoarse U a.transpose = -Ch02.kappaCoarse U a := by
  refine Matrix.ext_of_mulVec_single fun i ↦ ?_
  have h := (adjoint_kappa_and_sigma U a (Pi.single i 1)).1
  rw [Matrix.neg_mulVec]
  exact eq_neg_of_add_eq_zero_right h

/-- **ABK26 (2.20), the matrix `σ`**: `σ(U; aᵗ) = σ(U; a)`. -/
theorem sigmaCoarse_transpose (U : Domain d) (a : CoeffOn U) :
    Ch02.sigmaCoarse U a.transpose = Ch02.sigmaCoarse U a := by
  have h : ∀ p, canonicalSigmaCorrectedResponse U a.transpose p =
      canonicalSigmaCorrectedResponse U a p := fun p ↦ by
    rw [canonicalSigmaCorrectedResponse_eq_sigmaCoarse,
      canonicalSigmaCorrectedResponse_eq_sigmaCoarse, (adjoint_kappa_and_sigma U a p).2]
  ext i j
  change Ch02.sigmaEntry U a.transpose i j = Ch02.sigmaEntry U a i j
  simp only [Ch02.sigmaEntry, h]

/-- **ABK26 (2.20), the matrix `σ_*`**: `σ_*(U; aᵗ) = σ_*(U; a)`. -/
theorem sigmaStarCoarse_transpose (U : Domain d) (a : CoeffOn U) :
    Ch02.sigmaStarCoarse U a.transpose = Ch02.sigmaStarCoarse U a :=
  congrArg (·⁻¹) <|
    Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Discharge.sigmaStarInvCoarse_transpose U a

end AnomalousScaling
