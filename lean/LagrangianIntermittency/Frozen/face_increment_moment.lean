module

import LagrangianIntermittency.Provider.face_increment_moment
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.sphereProb
public import LagrangianIntermittency.Frozen.Defs.continuousSolution

/-! # `face_increment_moment`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:292-297`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Proposition 3.14 (`01-statements.tex:292–297`), `e.faces`: `ξ ∼ σ`, `Q = y + □_n` uniform in
`𝒞_n(□_{m−2})`, `x` uniform on the face `{x ∈ Q̄ : x₁ = y₁ − ½3^n}`, written `x = y + 3^n t'` with `t ∈ □_0`
uniform and `t'` equal to `t` with its first coordinate replaced by `−1/2`; `u_m[ξ]` is the continuous
representative. -/
theorem face_increment_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ c C γ₁ : ℝ, 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧ 0 < γ₁ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      let i₁ : Fin d := ⟨0, by omega⟩
      let e₁ : Vec d := Pi.single i₁ 1
      let E : ℝ≥0∞ := ∫⁻ ω, (∫⁻ ξ, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          ∫ t in cube (0 : Vec d) 0,
            |(3 : ℝ) ^ (-n) * (continuousSolution M m (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ω
                (latticePt n y + (3 : ℝ) ^ n • Function.update t i₁ (-1 / 2) + (3 : ℝ) ^ n • e₁) -
              continuousSolution M m (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ω
                (latticePt n y + (3 : ℝ) ^ n • Function.update t i₁ (-1 / 2)))| ^ p)
          ∂sphereProb d) ∂M.P.toMeasure
      0 < E ∧ E < ⊤ ∧
      |Real.log E.toReal - growthExponent d p * γ * (m - n) * Real.log 3| ≤
        C * p + C / blockLength κ γ * growthExponent d p * γ * (m - n) :=
  by exact LagrangianIntermittency.Provider.face_increment_moment d hd cstar hcstar κ hκ

end

end LagrangianIntermittency
