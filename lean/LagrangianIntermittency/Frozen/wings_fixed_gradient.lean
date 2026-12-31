module

import LagrangianIntermittency.Provider.wings_fixed_gradient
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height

/-! # `wings_fixed_gradient`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:240-265`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Theorem 3.11(a) (`01-statements.tex:256–260`) for `Z = |𝔹_Q ξ|` (`F = A_d`, `t₀ = 2`,
`I(x) = (x−a)²/(2b)`), at a fixed law along a sequence of `(ν, n, m)`; `liminf`/`limsup` of
`H⁻¹ log ℙ[Z ≥ e^{xH}]` (with `log 0 = −∞`) in `ε`-form. -/
theorem wings_fixed_gradient (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧ ∀ R : ℝ, ∃ γR CR : ℝ, 0 < γR ∧ 0 ≤ CR ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γR → ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) γ cstar) → (∀ N, IsRotationInvariant (M N)) →
    (∀ N, (M N).P = (M 0).P) → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
    (∀ N, molecularRatio (M N).nu γ cstar (n N + 2) ≤ R) →
    Tendsto (fun N ↦ height (M N).nu γ cstar (m N) (n N)) atTop atTop →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      haveI : NeZero d := ⟨by omega⟩
      let a : ℝ := d / (2 * (d + 2))
      let b : ℝ := 1 / (d + 2)
      let x : ℝ := a + b * p
      let I : ℝ := (x - a) ^ 2 / (2 * b)
      let H : ℕ → ℝ := fun N ↦ height (M N).nu γ cstar (m N) (n N)
      let Pr : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2))
        fun y ↦ if Real.exp (x * H N) ≤ Book.Ch02.vecNorm
          (matVecMul (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω) ξ)
          then 1 else 0) ∂(M N).P.toMeasure
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        ENNReal.ofReal (Real.exp (H N * (-I * (1 + CR / Real.sqrt (blockLength κ γ)) - ε))) ≤
          Pr N) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I * (1 - CR / blockLength κ γ) + ε)))) :=
  by exact LagrangianIntermittency.Provider.wings_fixed_gradient d hd cstar hcstar κ hκ

end

end LagrangianIntermittency
