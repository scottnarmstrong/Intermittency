module

public import SpontaneousStochasticity.Gain.ClippedData
public import Homogenization.Geometry.SignedPermutation
import SpontaneousStochasticity.Blocks.FieldSymmetry
import Algsuperdiff.Assumptions.ShellField.SequenceLaw
import Mathlib.Tactic.Ring

/-! # Signed coordinate changes of a clipped shell block -/

public section

namespace SpontaneousStochasticity.Gain

open Homogenization Homogenization.Book.Ch02 MeasureTheory Algsuperdiff.Frozen.Assumptions Interfaces
open Algsuperdiff.Section3.Cutoff

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

theorem comparison_rotate_rotate (R S : Mat d) (hR : IsSignedPermutationMatrix R)
    (hS : IsSignedPermutationMatrix S) (hSR : S = R.transpose) (ω : ShellSequence d) :
    ShellField.rotateSequence S hS (ShellField.rotateSequence R hR ω) = ω := by
  subst S
  funext k
  apply ShellField.ext
  intro x
  let j := ω k
  have he := ShellField.rotate_apply R.transpose hS (ShellField.rotate R hR j) x
  have hf := ShellField.rotate_apply R hR j (matVecMul R.transpose x)
  change (ShellField.rotate R.transpose hS (ShellField.rotate R hR j)) x = j x
  refine he.trans ((congrArg (fun A : Mat d => matTranspose R.transpose * A * R.transpose) hf).trans ?_)
  have hRt : R * R.transpose = 1 := hR.mul_transpose_self
  change (R.transpose).transpose * (R.transpose * j (matVecMul R (matVecMul R.transpose x)) * R) *
    R.transpose = j x
  rw [Matrix.transpose_transpose, matVecMul_mul, hRt, matVecMul_one_signedPerm,
    ← Matrix.mul_assoc R (R.transpose * j x), ← Matrix.mul_assoc R R.transpose,
    hRt, one_mul, Matrix.mul_assoc, hRt, mul_one]

/-- Simultaneous signed coordinate change on the shell sequence, as a
measurable equivalence with inverse induced by the transpose. -/
@[expose] noncomputable def comparisonRotateSample (R : Mat d) (hR : IsSignedPermutationMatrix R) :
    ShellSequence d ≃ᵐ ShellSequence d where
  toFun := ShellField.rotateSequence R hR
  invFun := ShellField.rotateSequence R.transpose hR.transpose
  left_inv := comparison_rotate_rotate R R.transpose hR hR.transpose rfl
  right_inv := comparison_rotate_rotate R.transpose R hR.transpose hR
    (Matrix.transpose_transpose R).symm
  measurable_toFun := ShellField.measurable_rotateSequence R hR
  measurable_invFun := ShellField.measurable_rotateSequence R.transpose hR.transpose

theorem comparisonRotateSample_apply (R : Mat d) (hR : IsSignedPermutationMatrix R)
    (ω : ShellSequence d) : comparisonRotateSample R hR ω = ShellField.rotateSequence R hR ω :=
  rfl

theorem comparisonRotateSample_symm_apply (R : Mat d) (hR : IsSignedPermutationMatrix R)
    (ω : ShellSequence d) :
    (comparisonRotateSample R hR).symm ω = comparisonRotateSample R.transpose hR.transpose ω :=
  rfl

/-- Shell law J3 preserves probability under simultaneous signed coordinate changes. -/
theorem comparisonRotateSample_measurePreserving (hP : ShellLaw d gamma cstar P)
    (R : Mat d) (hR : IsSignedPermutationMatrix R) :
    MeasurePreserving (comparisonRotateSample R hR) P.toMeasure P.toMeasure := by
  obtain ⟨_, _, _, j3, _, _⟩ := hP
  exact ⟨(comparisonRotateSample R hR).measurable,
    congrArg ProbabilityMeasure.toMeasure (j3.hyperoctahedral R hR)⟩

/-- Rotating the sample intertwines the translation action. -/
theorem comparisonRotateSample_translate (R : Mat d) (hR : IsSignedPermutationMatrix R)
    (y : Vec d) (ω : ShellSequence d) :
    comparisonRotateSample R hR (ShellField.translateSequence y ω) =
      ShellField.translateSequence (matVecMul R.transpose y) (comparisonRotateSample R hR ω) := by
  funext k
  apply ShellField.ext
  intro x
  simp only [comparisonRotateSample_apply, ShellField.rotateSequence_apply, ShellField.rotate_apply,
    ShellField.translateSequence_apply, ShellField.translate_apply]
  have hRt : R * R.transpose = 1 := hR.mul_transpose_self
  rw [matVecMul_add, matVecMul_mul, hRt, matVecMul_one_signedPerm]

private theorem comparison_conjugation_entries (R A : Mat d) (π : Equiv.Perm (Fin d))
    (ε : Fin d → ℝ) (h : ∀ i j, R i j = if i = π j then ε j else 0) (i j : Fin d) :
    (R.transpose * A * R) i j = ε i * A (π i) (π j) * ε j := by
  have hleft (k : Fin d) : (R.transpose * A) i k = ε i * A (π i) k := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, h, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Matrix.mul_apply, hleft, h, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Signed permutation conjugation preserves the Frobenius norm used to clip. -/
theorem comparison_frobenius_signed_conjugation
    (R A : Mat d) (hR : IsSignedPermutationMatrix R) :
    matrixFrobeniusNorm (R.transpose * A * R) = matrixFrobeniusNorm A := by
  obtain ⟨π, ε, hε, h⟩ := hR
  unfold matrixFrobeniusNorm matrixFrobeniusNormSq
  congr 1
  have he (i j : Fin d) :
      ((R.transpose * A * R) i j) ^ 2 = (A (π i) (π j)) ^ 2 := by
    rw [comparison_conjugation_entries R A π ε h]
    rcases hε i with hi | hi <;> rcases hε j with hj | hj <;> rw [hi, hj] <;> ring
  simp_rw [he]
  calc
    _ = ∑ i, ∑ j, (A (π i) j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact Equiv.sum_comp π (fun j => (A (π i) j) ^ 2)
    _ = _ := Equiv.sum_comp π (fun i => ∑ j, (A i j) ^ 2)

/-- The actual clipped block is equivariant under rotation of the shell sample. -/
theorem comparison_clipped_rotate (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d gamma cstar P) (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ)
    (hd : 2 ≤ d) (ψ : ℝ → ℝ) (R : Mat d) (hR : IsSignedPermutationMatrix R)
    (ω : ShellSequence d) (x : Vec d) :
    let B := Compare.clippedComparisonSkew hd ψ (Blocks.normalizedUpperBlock P hP ν m h h0)
    B (comparisonRotateSample R hR ω) x = R.transpose * B ω (matVecMul R x) * R := by
  let L := ShellField.conjugateContinuousLinearMap R
  let B₀ := Blocks.normalizedUpperBlock P hP ν m h h0
  have he : B₀ (comparisonRotateSample R hR ω) x = R.transpose * B₀ ω (matVecMul R x) * R := by
    have hh : finiteShellIncrement (comparisonRotateSample R hR ω) (m + h0) (m + h) x =
        L (finiteShellIncrement ω (m + h0) (m + h) (matVecMul R x)) := by
      simp only [finiteShellIncrement_apply, shellReg, ShellField.forgetShell_apply, map_sum,
        comparisonRotateSample_apply, ShellField.rotateSequence_apply, ShellField.rotate_apply]
      rfl
    change _ = L (B₀ ω (matVecMul R x))
    dsimp only [B₀, Blocks.normalizedUpperBlock]
    rw [hh, ← map_smul]
  change ψ (matrixFrobeniusNorm (B₀ (comparisonRotateSample R hR ω) x) /
    Compare.comparisonRadius hd) • B₀ (comparisonRotateSample R hR ω) x = _
  rw [he, comparison_frobenius_signed_conjugation R _ hR]
  simp only [Compare.clippedComparisonSkew, Matrix.mul_smul, Matrix.smul_mul]
  rfl

end SpontaneousStochasticity.Gain
