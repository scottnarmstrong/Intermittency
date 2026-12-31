module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.IsBoundedShell
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
import QuenchedIntermittency.Ext.Upd.Bounded.NoSeparation

/-! Proof of `QuenchedIntermittency.no_separation_bounded_shells`; the proof is in
`QuenchedIntermittency.Ext.Upd.Bounded.NoSeparation`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency.Provider

noncomputable section

/-- Corollary 3.12 (no separation as in Theorem 3.10 for bounded shells,
`01-statements.tex:265–267`). Let `ρ` be a law of `𝐣₀`, almost surely bounded as in Theorem 3.11,
such that for every `γ ∈ (0, 1/4]` the independent shells with the laws of `3^{γk} 𝐣₀(3^{−k}·)` form
a law as in Definition 2.1 (a model `M` with `IsShellModel M γ cstar`, `IsRotationInvariant M` and
shell-zero law `ρ`; `IsShellModel` fixes the law of the sequence from `ρ` and `γ`). Fix a unit `e'`.
There are no `a > 0`, `b`, `Λ_*` such that for every `Λ ≥ Λ_*` there is `γ₀' > 0` with: for every
`γ ∈ (0, γ₀']`, `p = Λ γ^{−1/2}`, (e.sep.annealed) `liminf_m log₃ 𝒮_p(m;n)/(m − n) ≥ aΛ² − b` for
every `ν > 0` and `n` with `ϱ_{n+2} ≤ 1/h`. The same with (e.sep.inviscid) in place of
(e.sep.annealed). -/
theorem no_separation_bounded_shells (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∀ M0 : ℝ, 0 < M0 → ∀ ρ : ProbabilityMeasure (ShellField d),
      (∀ᵐ j ∂ρ.toMeasure, IsBoundedShell j M0) →
      (∀ γ : ℝ, 0 < γ → γ ≤ 1 / 4 → ∃ M : ABKModel d, IsShellModel M γ cstar ∧
        IsRotationInvariant M ∧ ShellField.zeroShellLaw M.P = ρ) →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      (¬ ∃ a b Λstar : ℝ, 0 < a ∧ ∀ Λ : ℝ, Λstar ≤ Λ → ∃ γ₀' : ℝ, 0 < γ₀' ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀' →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          ShellField.zeroShellLaw M.P = ρ →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 / (blockLength κ γ : ℝ) →
          ((a * Λ ^ 2 - b : ℝ) : EReal) ≤
            lowerLogRate (fun k ↦ structureFn M e' (Λ * γ ^ (-(1 / 2 : ℝ))) (n + 2 + k) n
              (by omega))) ∧
      ¬ ∃ a b Λstar : ℝ, 0 < a ∧ ∀ Λ : ℝ, Λstar ≤ Λ → ∃ γ₀' : ℝ, 0 < γ₀' ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γ₀' →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          ShellField.zeroShellLaw M.P = ρ →
          ((a * Λ ^ 2 - b : ℝ) : EReal) ≤
            lowerLogRate (fun k ↦ inviscidStructureFn M e' (Λ * γ ^ (-(1 / 2 : ℝ)))
              ((k : ℤ) + 2) (by omega)) :=
  by exact QuenchedIntermittency.no_separation_bounded_shells_lib d hd cstar hcstar κ hκ

end

end QuenchedIntermittency.Provider
