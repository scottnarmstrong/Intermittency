module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.quenchedLagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.quenchedLagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.quenchedLagStructureFn
import LagrangianIntermittency.Paths.Measurable.Observables

/-! Proof of `LagrangianIntermittency.aemeasurable_quenchedLag`.

The three integrands are Borel in `(ω, ξ)` by `Paths.measurable_quenchedLag…` (07:64–82), hence
almost everywhere measurable for every product measure `P × π`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess DivergenceFormProcess.Form
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Lemma 10.2, consequence (07:67, 07:78): the integrands of `e.path.SL` are almost everywhere
measurable in `(ω, ξ)` for `P × π`. -/
theorem aemeasurable_quenchedLag (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (p : ℝ) (hp : 1 ≤ p)
    (m n : ℤ) (π : Measure (Vec d)) [IsFiniteMeasure π] :
    AEMeasurable (fun q : (ℤ → ShellField d) × Vec d ↦
        quenchedLagStructureFn M hd hγ p m n q.2 q.1) (M.P.toMeasure.prod π) ∧
    AEMeasurable (fun q : (ℤ → ShellField d) × Vec d ↦
        quenchedLagMaxStructureFn M hd hγ p m n q.2 q.1) (M.P.toMeasure.prod π) ∧
    AEMeasurable (fun q : (ℤ → ShellField d) × Vec d ↦
        quenchedLagDissipationFn M hd hγ p m n q.2 q.1) (M.P.toMeasure.prod π) := by
  have : NeZero d := ⟨by omega⟩
  -- rotation invariance and `1 ≤ p` are part of the statement but are not needed
  have _ := And.intro hRot hp
  exact ⟨(Paths.measurable_quenchedLagStructureFn M hM hcstar.1 hd hγ p m n).aemeasurable,
    (Paths.measurable_quenchedLagMaxStructureFn M hM hcstar.1 hd hγ p m n).aemeasurable,
    (Paths.measurable_quenchedLagDissipationFn M hM hcstar.1 hd hγ p m n).aemeasurable⟩

end

end LagrangianIntermittency.Provider
