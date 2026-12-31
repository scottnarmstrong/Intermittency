module

import IntermittentField.Provider.inviscid_selection
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import IntermittentField.Frozen.Defs.inviscidSolution

/-! # `inviscid_selection`

Source: *The intermittent field*, `sections/01-statements.tex:172-177`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.1(a) (`01-statements.tex:172–177`): the selection rates (e.A.pair), (e.A.osc) (with `C`
independent of `p`), and, almost surely, for all `m` and `ξ`: `u⁰_m[ξ]` is the inviscid limit, it is `C^α` on
`□̄_m`, and it is linear in `ξ`. `σ̄_m(0)` is any family `s₀` of limits of `σ̄_m(ν)` (it exists and is unique,
`existsUnique_tendsto_sigmaBar`); `η_m(ν) = ν / s₀ m`. `|ξ|` is Euclidean; the Hölder condition is written
with the sup norm of `Vec d` (the same space `C^α`). -/
theorem inviscid_selection (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∃ α κ₀ κ' C : ℝ, (3 / 4 ≤ α ∧ α < 1) ∧ (0 < κ₀ ∧ κ₀ < 1) ∧ (0 < κ' ∧ κ' < 1) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s₀ : ℤ → ℝ, (∀ m, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0))
          (𝓝 (s₀ m))) →
      let u : {v : ℝ // 0 < v} → ℤ → Vec d → (ℤ → ShellField d) → Vec d → ℝ := fun ν m ξ ω ↦
        TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField ν.1 m ω)
          (coeffField_isUniformlyElliptic ν.2 m ω (cube_isDomain 0 m).2.1) ξ 0
      (∀ (m : ℤ) (ξ : Vec d) (μ ν : {v : ℝ // 0 < v}), μ.1 ≤ ν.1 → ν.1 ≤ s₀ m →
        ∫⁻ ω, eLpNorm (fun x ↦ u ν m ξ ω x - u μ m ξ ω x) ⊤ (volume.restrict (cube 0 m))
          ∂M.P.toMeasure ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ m * Book.Ch02.vecNorm ξ * (ν.1 / s₀ m) ^ κ₀)) ∧
      (∀ (m : ℤ) (ξ : Vec d) (ν : {v : ℝ // 0 < v}), ν.1 ≤ s₀ m → ∀ p : ℝ, 1 ≤ p →
        (∫⁻ ω, (⨆ (t : {v : ℝ // 0 < v}) (t' : {v : ℝ // 0 < v}) (_ : t.1 ≤ ν.1 ∧ t'.1 ≤ ν.1),
          eLpNorm (fun x ↦ u t m ξ ω x - u t' m ξ ω x) ⊤ (volume.restrict (cube 0 m))) ^ p
            ∂M.P.toMeasure) ^ (1 / p) ≤
          ENNReal.ofReal (C * (3 : ℝ) ^ m * Book.Ch02.vecNorm ξ * (ν.1 / s₀ m) ^ (κ' / p))) ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d),
        IsInviscidLimit m ξ ω (inviscidSolution m ξ ω) ∧
        ∃ K : ℝ, ∀ x ∈ closure (cube 0 m), ∀ y ∈ closure (cube 0 m),
          |inviscidSolution m ξ ω x - inviscidSolution m ξ ω y| ≤ K * ‖x - y‖ ^ α) ∧
      (∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (a b : ℝ) (ξ η : Vec d),
        inviscidSolution m (a • ξ + b • η) ω =
          a • inviscidSolution m ξ ω + b • inviscidSolution m η ω) :=
  by exact IntermittentField.Provider.inviscid_selection d hd cstar hcstar

end

end IntermittentField
