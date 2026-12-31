module

public import QuenchedIntermittency.Separation.Background.Errors.Good
import AnomalousScaling.Block.Block.Matrix
import AnomalousScaling.Exports.LagrangianP2
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.LocalStability.Far.Equations
import AnomalousScaling.Prelim.Compare.OffGrid
import LagrangianIntermittency.Process.Negate.Sample

/-! # The sign symmetry of the background event (`08-separation.tex:123-128`)

Under the change of sign of all shells the cutoff fields become their transposes, so the errors
`ℰ_s`, the shell norms, the variables `Y_i` of Lemma 10.1 and its event do not change. -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.Separation

variable {d : ℕ}

/-- The normalized shell norms are even. -/
private theorem qigrowD_countShellSup_negate (γ : ℝ) (k : ℤ) (V : Set (Vec d)) (j : ShellField d) :
    countShellSup γ k V (ShellField.negate j) = countShellSup γ k V j := by
  have hneg (A : Mat d) : matrixOperatorNorm (-A) = matrixOperatorNorm A := by
    rw [← neg_one_smul ℝ A, Block.blk_matrixOperatorNorm_smul, abs_neg, abs_one, one_mul]
  unfold countShellSup countShellSize
  simp only [ShellField.negate_apply, ShellField.negate_deriv, ShellField.negate_secondDeriv, hneg,
    ShellField.matrixDerivativeNorm_neg,
    Algsuperdiff.Section3.Provider.Localization.matrixSecondDerivativeNorm_neg]

/-- The variables `Y_i` of Lemma 10.1 are even in the shells. -/
private theorem qigrowD_qibY_negateSequence [NeZero d] (M : ABKModel d) (ω : ℤ → ShellField d)
    (i : ℤ) : qibY M (ShellField.negateSequence ω) i = qibY M ω i := by
  have herr (y : Vec d) (l k : ℤ) :
      homogErrorS qibS 1 y l (fun z ↦ coeffField M.nu k (ShellField.negateSequence ω) z)
        (sigmaBar M k) = homogErrorS qibS 1 y l (fun z ↦ coeffField M.nu k ω z) (sigmaBar M k) := by
    rw [show (fun z ↦ coeffField M.nu k (ShellField.negateSequence ω) z) =
        fun z ↦ matTranspose (coeffField M.nu k ω z) from
      funext (LagrangianIntermittency.Process.ljnegs_coeffField M.nu k ω)]
    refine LocalStability.far_homogErrorS_transpose (one_mem _) ?_ (by norm_num [qibS])
      (Annealed.sigmaBar M k).2
    rw [compare_rotCube_one]
    exact coeffField_isUniformlyElliptic M.nu_pos k ω (cube_isDomain y l).2.1
  simp only [qibY, countZS, herr, ShellField.negateSequence_apply, qigrowD_countShellSup_negate]

/-- **The background event is symmetric.** The event of Lemma 10.1 is invariant under the change of
sign of all shells. -/
theorem qigrowD_preimage_negateSequence_event [NeZero d] (M : ABKModel d) (T : ℝ) (n hi : ℤ) :
    ShellField.negateSequence ⁻¹' {ω : ℤ → ShellField d |
        Cutoff.LowerTailGood ω ∧ ∀ i ≤ hi, QibYBound M ω T n i} =
      {ω | Cutoff.LowerTailGood ω ∧ ∀ i ≤ hi, QibYBound M ω T n i} := by
  ext ω
  have hgood : Cutoff.LowerTailGood (ShellField.negateSequence ω) ↔ Cutoff.LowerTailGood ω := by
    refine ⟨fun h ↦ ?_, Cutoff.lowerTailGood_negate⟩
    have h' := Cutoff.lowerTailGood_negate h
    rwa [show ShellField.negateSequence (ShellField.negateSequence ω) = ω from
      funext fun k ↦ ShellField.ext fun x ↦ by simp] at h'
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hgood, QibYBound, qigrowD_qibY_negateSequence]

end QuenchedIntermittency.Separation
