module

import IntermittentField.Provider.isEnergyMeasure_properties
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution

/-! # `isEnergyMeasure_properties`

Source: *The intermittent field*, `sections/01-statements.tex:191-204`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.1(d) (`01-statements.tex:192–204`), for any energy measure `M_γ` of `D̄ = □̄_0`: almost surely
its values are symmetric nonnegative; for every open cube `Q = c + (−r, r)^d ⊆ D̄` (a sup-norm ball) the
second convergence of (e.A.measure) holds and `M_γ(∂Q) = 0` almost surely; almost surely `ξ·M_γ(V)ξ > 0` for
every connected open `V ⊆ D` and every `ξ` with `u⁰_0[ξ]` not constant on `V`, and `M_γ(D)` is positive
definite; and (e.A.mean) `E M_γ(D) = (1 + δ_γ) I` with `|δ_γ| ≤ C_{d,c*} √γ |log γ|^{7/2}`. The Duchon–Robert
identity (e.A.DR) is not part of this statement; it is `energyMeasure_duchonRobert`. -/
theorem isEnergyMeasure_properties (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C γA : ℝ, 0 < C ∧ 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ E, MeasurableSet E → (μ ω E).PosSemidef) ∧
      (∀ (c : Vec d) (r : ℝ), 0 < r → Metric.ball c r ⊆ closure (cube 0 0) →
        (∀ p : ℝ, 0 < p → Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω,
          ENNReal.ofReal (Book.Ch02.matrixOperatorNorm
            ((ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) • (Matrix.of fun a b ↦
                ∫ x in Metric.ball c r,
                  ((gradMatrix ν.2 0 ω x).transpose * gradMatrix ν.2 0 ω x) a b) -
              μ ω (Metric.ball c r)) ^ p) ∂M.P.toMeasure)
          (comap Subtype.val (𝓝[>] 0)) (𝓝 0)) ∧
        ∀ᵐ ω ∂M.P.toMeasure, μ ω (frontier (Metric.ball c r)) = 0) ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ V : Set (Vec d), IsOpen V → IsConnected V → V ⊆ cube 0 0 →
        ∀ ξ : Vec d, (¬ ∃ a : ℝ, ∀ x ∈ V, inviscidSolution 0 ξ ω x = a) →
          0 < vecDot ξ (matVecMul (μ ω V) ξ)) ∧
      (∀ᵐ ω ∂M.P.toMeasure, (μ ω (cube 0 0)).PosDef) ∧
      ∃ δ : ℝ, |δ| ≤ C * Real.sqrt γ * |Real.log γ| ^ (7 / 2 : ℝ) ∧ ∀ a b : Fin d,
        Integrable (fun ω ↦ μ ω (cube 0 0) a b) M.P.toMeasure ∧
        ∫ ω, μ ω (cube 0 0) a b ∂M.P.toMeasure = (1 + δ) * (1 : Mat d) a b :=
  by exact IntermittentField.Provider.isEnergyMeasure_properties d hd cstar hcstar

end

end IntermittentField
