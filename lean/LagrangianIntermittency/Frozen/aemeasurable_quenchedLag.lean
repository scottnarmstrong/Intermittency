module

import LagrangianIntermittency.Provider.aemeasurable_quenchedLag
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.quenchedLagDissipationFn
public import LagrangianIntermittency.Frozen.Defs.quenchedLagMaxStructureFn
public import LagrangianIntermittency.Frozen.Defs.quenchedLagStructureFn

/-! # `aemeasurable_quenchedLag`

Source: *Lagrangian intermittency*, `sections/07-diffusion.tex:66-78`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess DivergenceFormProcess.Form
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Lemma 10.2, consequence (07:67, 07:78): under a law as in Definition 2.1, the integrands
`S^L_p(m,n;ξ,ω)`, `S^{L,*}_p(m,n;ξ,ω)` and `D^L_p(m,n;ξ,ω)` of `e.path.SL` are (almost everywhere)
measurable in `(ω, ξ)`, for the joint law of the shells and of a slope with any finite law `π`
independent of them. (The source asserts Borel measurability on `Ω × S^{d−1}` with its own Borel
representative `𝐆_ξ` of `∇u`; for AZ's `solutionGrad`, which enters `D^L_p`, the `x`-average is the
same on `Ω_♮` by Proposition 4.4(d), whence the almost-everywhere form.) -/
theorem aemeasurable_quenchedLag (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (p : ℝ) (hp : 1 ≤ p)
    (m n : ℤ) (π : Measure (Vec d)) [IsFiniteMeasure π] :
    AEMeasurable (fun q : (ℤ → ShellField d) × Vec d ↦
        quenchedLagStructureFn M hd hγ p m n q.2 q.1) (M.P.toMeasure.prod π) ∧
    AEMeasurable (fun q : (ℤ → ShellField d) × Vec d ↦
        quenchedLagMaxStructureFn M hd hγ p m n q.2 q.1) (M.P.toMeasure.prod π) ∧
    AEMeasurable (fun q : (ℤ → ShellField d) × Vec d ↦
        quenchedLagDissipationFn M hd hγ p m n q.2 q.1) (M.P.toMeasure.prod π) :=
  by exact LagrangianIntermittency.Provider.aemeasurable_quenchedLag d hd cstar hcstar γ hγ M hM hRot p hp m n π

end

end LagrangianIntermittency
