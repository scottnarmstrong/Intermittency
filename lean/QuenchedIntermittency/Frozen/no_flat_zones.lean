module

import QuenchedIntermittency.Provider.no_flat_zones
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.inviscidSolution
public import SpontaneousStochasticity.Frozen.Defs.MemLocalSobolev
public import QuenchedIntermittency.Frozen.Defs.HasPropertyAN

/-! # `no_flat_zones`

Source: *Quenched intermittency*, `sections/01-statements.tex:186-194`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Theorem 3.7 (no flat zones, `01-statements.tex:186–194`), parts (a)–(c) with the "in particular" of (c)
(`M_{γ,m}(V)` positive definite; the support clause is equivalent to (c) for all open `V`). `M_{γ,m}` is an energy
measure of the law at the outer scale `m` (*The intermittent field*'s `IsEnergyMeasure M m`, `01-statements.tex:83`).
The last sentence (`T_{A_*}ξ ∉ H^{−γ/2}`) is not part of this statement; it is the separate theorem
`centralNinthLimit_not_mem`. -/
theorem no_flat_zones (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → HasPropertyAN M →
      ∀ μ : ℤ → (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d),
        (∀ m, IsEnergyMeasure M m (μ m)) →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d), Book.Ch02.vecNorm ξ = 1 →
        ∀ V : TopologicalSpace.Opens (Vec d), (V : Set (Vec d)).Nonempty →
          (V : Set (Vec d)) ⊆ cube 0 (m - 2) →
          (¬ ∃ a : ℝ, ∀ x ∈ (V : Set (Vec d)), inviscidSolution m ξ ω x = a) ∧
          ¬ SpontaneousStochasticity.MemLocalSobolev (1 - γ / 2) V (inviscidSolution m ξ ω) ∧
          0 < vecDot ξ (matVecMul (μ m ω V) ξ) ∧ (μ m ω V).PosDef :=
  by exact QuenchedIntermittency.Provider.no_flat_zones d hd cstar hcstar

end

end QuenchedIntermittency
