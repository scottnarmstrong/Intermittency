module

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
import LagrangianIntermittency.Peclet.Faces.Main

/-! Proof of the theorem `LagrangianIntermittency.face_increment_moment` (Proposition 3.14,
`sections/05-peclet.tex:104-126`): `lifaces_main` of `Peclet/Faces/`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Proposition 3.14 (`sections/01-statements.tex:292-297`, proof `sections/05-peclet.tex:104-126`). -/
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
  by
  intro Cmol hCmol
  obtain ⟨c, C, γ₁, hc, hc1, hC, hγ₁, H⟩ := lifaces_main d hd cstar hcstar κ hκ Cmol hCmol
  refine ⟨c, C, γ₁, hc, hc1, hC, hγ₁, ?_⟩
  intro γ hγ hγle M hM hrot n m hnm hmol p hp hpc i₁ e₁ E
  exact H γ hγ hγle M hM hrot n m hnm hmol p hp hpc i₁

end

end LagrangianIntermittency.Provider
