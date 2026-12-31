module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.tau
public import AnomalousScaling.Frozen.Defs.meanSlope
import AnomalousScaling.Proof.Recurrence.Main
import AnomalousScaling.Frozen.fresh_field
import AnomalousScaling.Frozen.inner_smallest_scale
import AnomalousScaling.Frozen.block_independence
import AnomalousScaling.Frozen.second_order
import AnomalousScaling.Frozen.coarse_slope_mean
import AnomalousScaling.Frozen.one_shell_changes
import AnomalousScaling.Frozen.local_stability
import AnomalousScaling.Frozen.coarse_slope_decoupling

/-!
# Proposition 4.1: the recurrence

Proof of `AnomalousScaling.recurrence`: `AnomalousScaling.Proof.recurrence_of_inputs` applied to the eight Section 3
statements.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

/-- AZ Proposition 4.1 (the recurrence). -/
theorem recurrence (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      structureFunction M n e e' p m < ⊤ ∧
      |(structureFunction M n e e' p m).toReal -
          Real.exp (growthExponent d p * tau M.nu γ cstar L (blockLength κ γ).toNat) *
            (structureFunction M n e e' p L).toReal -
          p * meanSlope M hs * (structureFunction M n e e' p L').toReal| ≤
        C * p ^ 2 * γ * (structureFunction M n e e' p L).toReal :=
  AnomalousScaling.Proof.recurrence_of_inputs AnomalousScaling.fresh_field AnomalousScaling.inner_smallest_scale AnomalousScaling.block_independence AnomalousScaling.second_order AnomalousScaling.coarse_slope_mean AnomalousScaling.one_shell_changes AnomalousScaling.local_stability AnomalousScaling.coarse_slope_decoupling d hd cstar hcstar κ hκ

end
end AnomalousScaling.Provider
