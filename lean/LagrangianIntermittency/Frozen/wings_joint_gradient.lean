module

import LagrangianIntermittency.Provider.wings_joint_gradient
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height

/-! # `wings_joint_gradient`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:240-265`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Theorem 3.11(b) (`01-statements.tex:262–264`) for `Z = |𝔹_Q ξ|`: along every sequence of models with
`ϱ_{n+2} ≤ R` and `H → ∞`, `H⁻¹ log ℙ[Z ≥ e^{xH}] → −I(x)` for every `x ≥ F'(2) = a + 2b`. -/
theorem wings_joint_gradient (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R)
    (hH : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop atTop)
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) :
    haveI : NeZero d := ⟨by omega⟩
    let a : ℝ := d / (2 * (d + 2))
    let b : ℝ := 1 / (d + 2)
    let H : ℕ → ℝ := fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)
    ∀ x : ℝ, a + 2 * b ≤ x →
      let I : ℝ := (x - a) ^ 2 / (2 * b)
      let Pr : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2))
        fun y ↦ if Real.exp (x * H N) ≤ Book.Ch02.vecNorm
          (matVecMul (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω) ξ)
          then 1 else 0) ∂(M N).P.toMeasure
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ENNReal.ofReal (Real.exp (H N * (-I - ε))) ≤ Pr N) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I + ε)))) :=
  by exact LagrangianIntermittency.Provider.wings_joint_gradient d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ hH ξ hξ

end

end LagrangianIntermittency
