module

import IntermittentField.Provider.exists_isEnergyMeasure
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import SpontaneousStochasticity.Shell.Actions
public import IntermittentField.Frozen.Defs.IsEnergyMeasure

/-! # `exists_isEnergyMeasure`

Source: *The intermittent field*, `sections/01-statements.tex:191-204, sections/01-statements.tex:208`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.1(d), existence (`01-statements.tex:192`), and Definition 3.2 (`01-statements.tex:208`): for `γ ≤ γ_A`,
an energy measure exists at every outer scale `m`, and `M_{γ,m}(3^m E; ω) = 3^{dm} M_γ(E; T_m ω)` almost surely for
Borel `E ⊆ D̄` (`M_γ = M_{γ,0}`). -/
theorem exists_isEnergyMeasure (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      (∀ m : ℤ, ∃ μ, IsEnergyMeasure M m μ) ∧
      ∀ (μ₀ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure M 0 μ₀ →
      ∀ (m : ℤ) (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)), IsEnergyMeasure M m μ →
        ∀ᵐ ω ∂M.P.toMeasure, ∀ E : Set (Vec d), MeasurableSet E → E ⊆ closure (cube 0 0) →
          μ ω ((3 : ℝ) ^ m • E) =
            (3 : ℝ) ^ ((d : ℤ) * m) • μ₀ (SpontaneousStochasticity.Shell.dilate γ m ω) E :=
  by exact IntermittentField.Provider.exists_isEnergyMeasure d hd cstar hcstar

end

end IntermittentField
