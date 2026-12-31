module

import LagrangianIntermittency.Provider.cutoffDiffusion_duality
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion

/-! # `cutoffDiffusion_duality`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:507-510`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity MarkovProcess DivergenceFormProcess.Form
open scoped ENNReal NNReal BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Proposition 4.4(c) (`01-statements.tex:507–510`), `e.process.duality`: for a bounded open cube `U`,
nonnegative Borel `φ, ψ` and `t ≥ 0`,
`∫_U ψ(x) 𝔼^x_ω[φ(X_t) 1_{t<T(U)}] dx = ∫_U φ(x) 𝔼^x_{−ω}[ψ(X_t) 1_{t<T(U)}] dx`. -/
theorem cutoffDiffusion_duality (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (M : ABKModel d) (m : ℤ) {ω : ℤ → ShellField d} (hω : ω ∈ OmegaReg d γ) {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (φ ψ : Vec d → ℝ≥0∞) (hφ : Measurable φ) (hψ : Measurable ψ) (t : ℝ≥0) :
    let U : Set (Vec d) := matVecMul R '' openCube z r
    let alive : Set (ContinuousPath (Vec d)) := {p | (t : ℝ≥0∞) < ContinuousPath.exitTime U p}
    ∫⁻ x in U, ψ x * ∫⁻ p, alive.indicator (fun p ↦ φ (p t)) p
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω x).toMeasure =
      ∫⁻ x in U, φ x * ∫⁻ p, alive.indicator (fun p ↦ ψ (p t)) p
        ∂(cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m (ShellField.negateSequence ω) x).toMeasure :=
  by exact LagrangianIntermittency.Provider.cutoffDiffusion_duality hd hγ M m hω hR z hr φ ψ hφ hψ t

end

end LagrangianIntermittency
