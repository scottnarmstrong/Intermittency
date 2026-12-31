module

import LagrangianIntermittency.Provider.dissipation_equipartition
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import LagrangianIntermittency.Frozen.Defs.dissipation

/-! # `dissipation_equipartition`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:476-480`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Lemma 4.2 (`01-statements.tex:476–480`), every `K ≥ 2`: `E max_P |D_P[ξ]/σ̄_m − 1| ≤ ε` over the `3^{dK}`
cubes `P = z + □_{m−K}`, `z ∈ 3^{m−K}ℤ^d ∩ □_m`. -/
theorem dissipation_equipartition (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∀ K : ℕ, 2 ≤ K → ∀ ε : ℝ, 0 < ε → ∃ γKε : ℝ, 0 < γKε ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γKε →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ m : ℤ, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      let X : (ℤ → ShellField d) → ℝ := fun ω ↦
        ⨆ y : cellIndex d (m - K) m,
          |dissipation M m (cube (latticePt (m - K) y) (m - K)) ξ ω / sigmaBar M m - 1|
      AEMeasurable X M.P.toMeasure ∧
      ∫⁻ ω, ENNReal.ofReal (X ω) ∂M.P.toMeasure ≤ ENNReal.ofReal ε :=
  by exact LagrangianIntermittency.Provider.dissipation_equipartition d hd cstar hcstar

end

end LagrangianIntermittency
