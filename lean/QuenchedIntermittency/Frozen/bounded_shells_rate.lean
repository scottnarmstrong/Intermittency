module

import QuenchedIntermittency.Provider.bounded_shells_rate
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.IsBoundedShell
public import QuenchedIntermittency.Frozen.Defs.upperLogRate

/-! # `bounded_shells_rate`

Source: *Quenched intermittency*, `sections/01-statements.tex:257-262, sections/10-bounded.tex:157-161`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace QuenchedIntermittency

noncomputable section

/-- Theorem 3.11 (bounded shells, `01-statements.tex:257–262`). `C` depends only on `d, c*` (before `M₀`); `γ₀` on
`d, c*, M₀, Λ`, with `Λ γ₀^{−1/2} ≥ 2`. The common bound `γ₀ ≤ γA` places the estimate on a range where, for every
order `p ≥ 2` and unit `e'`, the cell-moment samples of `𝒮_p(m;n)` (every `ν > 0`) and of `𝒮⁰_p(N)` are integrable,
and `𝒮_p(0;−N) → 𝒮⁰_p(N)` as `ν ↓ 0` at fixed depth (the `Lᵖ` passage of `10-bounded.tex:161`). For `γ ≤ γ₀`,
`p = Λ γ^{−1/2}` and every law whose shell `𝐣₀` almost surely satisfies `|𝐣₀| + |∇𝐣₀| + |∇²𝐣₀| ≤ M₀` on `ℝ^d`: for
every `ν > 0`, `n` and unit `e'` (no molecular condition), `limsup_m log₃ 𝒮_p(m;n)/(m − n) ≤ C(1 + M₀) Λ log(2 + Λ)`,
and `limsup_N N⁻¹ log₃ 𝒮⁰_p(N) ≤ C(1 + M₀) Λ log(2 + Λ)`. The parameter `κ` does not enter. -/
theorem bounded_shells_rate (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA C : ℝ, 0 < γA ∧ 0 < C ∧
    (∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p →
      (∀ (m n : ℤ) (hmn : n + 2 ≤ m),
        Integrable (fun ω ↦ cellAvg (cellIndex d n (m - 2)) fun y ↦
          Book.Ch02.vecNorm (matVecMul (matTranspose
            (cellMatrix M.nu_pos hmn (z := 0) (z' := y) (by simp) ω)) e') ^ p)
          M.P.toMeasure) ∧
      ∀ (N : ℤ) (hN : 2 ≤ N),
        Integrable (fun ω ↦ cellAvg (cellIndex d (-N) (-2)) fun y ↦
          Book.Ch02.vecNorm (matVecMul (matTranspose
            (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p)
          M.P.toMeasure ∧
        Tendsto (fun ν : {v : ℝ // 0 < v} ↦
          structureFn { M with nu := ν.1, nu_pos := ν.2 } e' p 0 (-N) (by omega))
          (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (inviscidStructureFn M e' p N hN))) ∧
    ∀ M0 : ℝ, 0 < M0 → ∀ Λ : ℝ, 1 ≤ Λ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ γA ∧ 2 ≤ Λ * γ₀ ^ (-(1 / 2 : ℝ)) ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      let p : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ᵐ ω ∂M.P.toMeasure, IsBoundedShell (ω 0) M0) →
      (∀ (n : ℤ) (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ structureFn M e' p (n + 2 + k) n (by omega)) ≤
          ((C * (1 + M0) * Λ * Real.log (2 + Λ) : ℝ) : EReal)) ∧
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        upperLogRate (fun k ↦ inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega)) ≤
          ((C * (1 + M0) * Λ * Real.log (2 + Λ) : ℝ) : EReal) :=
  by exact QuenchedIntermittency.Provider.bounded_shells_rate d hd cstar hcstar


end

end QuenchedIntermittency
