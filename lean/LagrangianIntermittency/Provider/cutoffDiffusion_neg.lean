module

public import AnomalousScaling.Frozen.Defs.coeffField
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
import LagrangianIntermittency.Frozen.coeffField_eq_anchoredStream_truncateShells
import LagrangianIntermittency.Frozen.cutoffDiffusion_spec
import LagrangianIntermittency.Process.Negate.Sample

/-! Proof of `LagrangianIntermittency.cutoffDiffusion_neg`: Proposition 4.4(a),
`01-statements.tex:503` and `sections/07-diffusion.tex:9–11`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess DivergenceFormProcess.Form
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Proof of `LagrangianIntermittency.cutoffDiffusion_neg`. -/
theorem cutoffDiffusion_neg (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) :
    ShellField.negateSequence ω ∈ OmegaReg d γ ∧
    (∃ K : SubMarkovKernelSemigroup (Vec d),
      IsStrongMarkovPathFamily (cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω) K) ∧
    ∀ h : truncateShells m (ShellField.negateSequence ω) ∈ OmegaReg d γ,
      ∃ K : Mat d, K.transpose = -K ∧ ∀ x : Vec d,
        ((coeffField M.nu m ω).toFun x).transpose =
          M.nu • (1 : Mat d) + anchoredStream hγ ⟨truncateShells m (ShellField.negateSequence ω), h⟩ x
            + K := by
  have hneg := Process.ljnegs_mem_omegaReg hω
  refine ⟨hneg, (((cutoffDiffusion_spec hd hγ ⟨M.nu, M.nu_pos⟩ m ω).1 hω).1).1, fun _ ↦ ?_⟩
  obtain ⟨K, hK, heq⟩ := coeffField_eq_anchoredStream_truncateShells hγ M.nu m hneg
  exact ⟨K, hK, fun x ↦ (Process.ljnegs_coeffField M.nu m ω x).symm.trans (heq x)⟩

end

end LagrangianIntermittency.Provider
