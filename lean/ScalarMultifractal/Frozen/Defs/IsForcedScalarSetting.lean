module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import LagrangianIntermittency.Frozen.Defs.inviscidResolvent
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import ScalarMultifractal.Frozen.Defs.IsViscousResolvent

/-! # `IsForcedScalarSetting`

Source: *The multifractal structure*, `sections/02-results.tex:269-271, sections/14-forced.tex:9-15, 36-55`.

The paper takes `θ`, `θ^ν` and `μ_θ` from Section 12 of the spontaneous stochasticity paper, which is not formalized. They
are described here by their characterizing properties; `existsUnique_forcedScalarSetting` proves that they
exist and are unique. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency LagrangianIntermittency
open SpontaneousStochasticity
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- The setting of Theorem 3.21 for one law, one `λ` and one `f` (`02-results.tex:269`,
`14-forced.tex:9-15, 36, 47-55`). Almost surely the reversed sample `-ω` is regular, `θ ω` is the continuous version
of the inviscid resolvent `(λ - L)⁻¹ f` of `-ω`, and `u ν ω`, `g ν ω` are the viscous scalar and its gradient for
every `ν > 0`; every `μθ ω` is a finite measure; and for every `χ ∈ C^∞_c(ℝ^d)` the viscous dissipation `∫ χ ν|∇θ^ν|²`
converges to `∫ χ dμθ` in probability as `ν ↓ 0`. -/
@[expose] def IsForcedScalarSetting (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (lam : ℝ) (f : Vec d → ℝ) (hf : MemLp f 2 volume) (θ : (ℤ → ShellField d) → Vec d → ℝ)
    (u : ℝ → (ℤ → ShellField d) → Vec d → ℝ) (g : ℝ → (ℤ → ShellField d) → Vec d → Vec d)
    (μθ : (ℤ → ShellField d) → Measure (Vec d)) : Prop :=
  (∀ᵐ ω ∂M.P.toMeasure, ∃ hreg : ShellField.negateSequence ω ∈ OmegaReg d γ,
    Continuous (θ ω) ∧
    θ ω =ᵐ[volume] (inviscidResolvent hd hγ (ShellField.negateSequence ω) ⊤ lam
      (MemLp.toLp f (hf.restrict _)) : Vec d → ℝ) ∧
    ∀ ν : ℝ, 0 < ν → IsViscousResolvent hγ ⟨_, hreg⟩ ν lam f (u ν ω) (g ν ω)) ∧
  (∀ ω, IsFiniteMeasure (μθ ω)) ∧
  ∀ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
    TendstoInMeasure M.P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν * ∑ i, g ν ω x i ^ 2)) (𝓝[>] 0)
      (fun ω ↦ ∫ x, χ x ∂μθ ω)

end

end ScalarMultifractal
