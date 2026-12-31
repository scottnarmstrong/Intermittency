module

public import AnomalousScaling.Prelim.Shell.Tail
public import Homogenization.Sobolev.W1p.Definitions
public import Homogenization.Ambient.CoefficientFieldHilbert
import Homogenization.Sobolev.W1p.BasicLemmas
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Multiplication of a shell by a localized cutoff

Turn the classical localized forcing into the Sobolev datum for the
one-cell decay theorem, with a bound in terms of its shell gauge.
-/

public section

open Homogenization Book.Ch02 MeasureTheory
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal ContDiff Matrix.Norms.Elementwise

namespace AnomalousScaling.Prelim.Shell

private theorem vecNorm_basisVec_shell {d : ℕ} (i : Fin d) : vecNorm (basisVec i) = 1 := by
  have h := vecNorm_sq_eq_vecNormSq (basisVec i)
  rw [vecNormSq_basisVec] at h
  nlinarith only [h, vecNorm_nonneg (basisVec i)]

/-- A smooth cutoff times a shell applied to a unit vector has a bounded
Sobolev derivative, controlled by the local values and derivatives of the shell. -/
theorem exists_shellCell_forcing (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {U : Set (Vec d)}, IsOpen U →
    ∀ (j : ShellField d) (ξ z : Vec d), vecNorm ξ = 1 →
    ∀ (φ : Vec d → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ cube z 1 →
    ∀ (C χ : ℝ), 0 ≤ C → 0 ≤ χ →
    (∀ x, ‖φ x‖ + ‖fderiv ℝ φ x‖ ≤ C) →
    (∀ x ∈ cube z 1, matrixOperatorNorm (j x) +
      ShellField.matrixDerivativeNorm (ShellField.deriv j x) ≤ χ) →
    ∃ G : Fin d → W1pFunction U ∞,
      (∀ x i, (G i).toFun x = φ x * matVecMul (j x) ξ i) ∧
      ∀ x, ‖HilbertVec.ofVec (fun i ↦ (G i).toFun x)‖ +
        ‖matToHilbertOperator d (fun i k ↦ (G i).grad x k)‖ ≤
          K * C * χ := by
  let T : (Fin d → Fin d → ℝ) →L[ℝ] (HilbertVec d →L[ℝ] HilbertVec d) := matToHilbertOperator d
  let K : ℝ := 1 + ‖T‖
  refine ⟨K, add_pos_of_pos_of_nonneg one_pos (ContinuousLinearMap.opNorm_nonneg T), ?_⟩
  intro U hU j ξ z hξ φ hφ hcomp hs C χ hC hχ hb hj
  let L (i : Fin d) : Mat d →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin d ↦ ℝ) i).comp
      ((ContinuousLinearMap.apply ℝ (HilbertVec d) (HilbertVec.ofVec ξ)).comp
        (matToHilbertOperator d))
  have hL (i : Fin d) (A : Mat d) : L i A = matVecMul A ξ i := by
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      matToHilbertOperator_apply, HilbertVec.applyMat_apply, HilbertVec.toVec_ofVec]
    rfl
  have hLp (i : Fin d) (A : Mat d) : ‖L i A‖ ≤ matrixOperatorNorm A := by
    rw [hL]
    refine (PiLp.norm_apply_le (WithLp.toLp 2 (matVecMul A ξ)) i).trans ?_
    have h := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm A ξ
    rw [hξ, mul_one] at h
    exact h
  let F (i : Fin d) (x : Vec d) := φ x * L i (j x)
  have hc (i : Fin d) : ContDiff ℝ 1 (F i) :=
    (hφ.of_le (by simp)).mul ((L i).contDiff.comp (j.contDiff_two.of_le (by norm_num)))
  have hsF (i : Fin d) : HasCompactSupport (F i) :=
    hcomp.mono' fun x hx ↦ subset_tsupport _ (fun hz ↦ hx (by simp only [F, hz, zero_mul]))
  let G (i : Fin d) := W1pFunction.ofContDiff hU (hc i) (hsF i) ∞
  refine ⟨G, fun x i ↦ congrArg (φ x * ·) (hL i (j x)), fun x ↦ ?_⟩
  let A : Mat d := fun i k ↦ (G i).grad x k
  have hG (i k : Fin d) :
      A i k = φ x * L i (ShellField.deriv j x (basisVec k)) +
        L i (j x) * fderiv ℝ φ x (basisVec k) := by
    have hD : HasFDerivAt (F i)
        (φ x • (L i).comp (ShellField.deriv j x) + L i (j x) • fderiv ℝ φ x) x :=
      ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt).mul
        ((L i).hasFDerivAt.comp x (j.hasFDerivAt x))
    change fderiv ℝ (F i) x (basisVec k) = _
    rw [hD.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, smul_eq_mul]
  by_cases hx : x ∈ tsupport φ
  · have hJ := hj x (hs hx)
    have hval : matrixOperatorNorm (j x) ≤ χ :=
      (le_add_of_nonneg_right (ShellField.matrixDerivativeNorm_nonneg _)).trans hJ
    have hD : 0 ≤ ShellField.matrixDerivativeNorm (ShellField.deriv j x) :=
      ShellField.matrixDerivativeNorm_nonneg _
    have hF : ‖HilbertVec.ofVec (fun i ↦ (G i).toFun x)‖ ≤ C * χ := by
      have hEq : (fun i ↦ (G i).toFun x) = φ x • matVecMul (j x) ξ := by
        funext i
        exact congrArg (φ x * ·) (hL i (j x))
      rw [hEq, show HilbertVec.ofVec (φ x • matVecMul (j x) ξ) =
        φ x • HilbertVec.ofVec (matVecMul (j x) ξ) from rfl, norm_smul]
      have h := vecNorm_matVecMul_le_matrixOperatorNorm_mul_vecNorm (j x) ξ
      rw [hξ, mul_one] at h
      exact mul_le_mul ((le_add_of_nonneg_right (norm_nonneg _)).trans (hb x)) (h.trans hval)
        (norm_nonneg _) hC
    have hA : ‖A‖ ≤ C * χ := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC hχ)).2 fun i ↦
        (pi_norm_le_iff_of_nonneg (mul_nonneg hC hχ)).2 fun k ↦ ?_
      rw [hG]
      have hk : ‖basisVec k‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
        rw [basisVec_apply]
        split <;> simp
      have hdf := ((fderiv ℝ φ x).le_opNorm (basisVec k)).trans
        (mul_le_of_le_one_right (norm_nonneg _) hk)
      have hdL := (hLp i _).trans (ShellField.matrixOperatorNorm_apply_le_matrixDerivativeNorm
        (ShellField.deriv j x) (basisVec k) (vecNorm_basisVec_shell k).le)
      calc
        _ ≤ ‖φ x * L i (ShellField.deriv j x (basisVec k))‖ +
              ‖L i (j x) * fderiv ℝ φ x (basisVec k)‖ := norm_add_le _ _
        _ ≤ ‖φ x‖ * ShellField.matrixDerivativeNorm (ShellField.deriv j x) +
              matrixOperatorNorm (j x) * ‖fderiv ℝ φ x‖ := by
            rw [norm_mul, norm_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left hdL (norm_nonneg _))
              (mul_le_mul (hLp i _) hdf (norm_nonneg _) (matrixOperatorNorm_nonneg _))
        _ ≤ C * (matrixOperatorNorm (j x) + ShellField.matrixDerivativeNorm (ShellField.deriv j x)) := by
            rw [mul_add, add_comm, mul_comm (matrixOperatorNorm (j x))]
            exact add_le_add (mul_le_mul_of_nonneg_right
              ((le_add_of_nonneg_left (norm_nonneg _)).trans (hb x)) (matrixOperatorNorm_nonneg _))
              (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (norm_nonneg _)).trans (hb x)) hD)
        _ ≤ _ := mul_le_mul_of_nonneg_left hJ hC
    refine (add_le_add hF ((T.le_opNorm A).trans
      (mul_le_mul_of_nonneg_left hA (ContinuousLinearMap.opNorm_nonneg T)))).trans_eq ?_
    dsimp only [K]
    ring
  · have hf : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hx
    have hA : A = 0 := by ext i k; simp only [hG, hf, hd, zero_mul,
      zero_apply, mul_zero, add_zero, Matrix.zero_apply]
    have hF : (fun i ↦ (G i).toFun x) = 0 := by funext i; simp [G, W1pFunction.ofContDiff, F, hf]
    change ‖HilbertVec.ofVec (fun i ↦ (G i).toFun x)‖ + ‖matToHilbertOperator d A‖ ≤ _
    rw [hF, hA, map_zero]
    rw [show HilbertVec.ofVec (0 : Vec d) = 0 from rfl, norm_zero, norm_zero, add_zero]
    exact mul_nonneg (mul_nonneg (add_nonneg zero_le_one (ContinuousLinearMap.opNorm_nonneg T)) hC) hχ

end AnomalousScaling.Prelim.Shell
