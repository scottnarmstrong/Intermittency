module

public import AnomalousScaling.FirstOrder.Mean.Main
public import AnomalousScaling.FirstOrder.Mean.TwoLevelInput
public import AnomalousScaling.FirstOrder.OneShell12.ReductionWeighted
import AnomalousScaling.Discharge.TwoLevel
import AnomalousScaling.TwoLevel.A2.Main
import AnomalousScaling.Weighted.Discharge.Main

/-! # Unconditional first-order estimates

Each theorem is the conditional theorem of the same name with suffix `_of_if`, with its premises
supplied by their proofs. -/

public section

section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

/-- The mean of the coarse slope. -/
theorem coarse_slope_mean
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ 1 / 256 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      (∀ i, Integrable (coarseSlope M hs i) M.P.toMeasure) ∧
      (Nat.card (pairIndex d n L' L m) : ℝ)⁻¹ •
          ∑ᶠ i : pairIndex d n L' L m, ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure =
        meanSlope M hs • (1 : Mat d) ∧
      |meanSlope M hs| ≤ ⨆ i : pairIndex d n L' L m,
        Book.Ch02.matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure) ∧
      (⨆ i : pairIndex d n L' L m,
        Book.Ch02.matrixOperatorNorm (∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure)) ≤
        C * γ * blockLength κ γ ^ 4 ∧
      |(1 + betaAt M L') * meanSlope M hs - betaAt M m + betaAt M L| ≤ C * γ :=
  coarse_slope_mean_of_if AnomalousScaling.TwoLevel.two_level_a d hd cstar hcstar κ hκ

end AnomalousScaling.FirstOrder

end

section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

end AnomalousScaling.FirstOrder

end

section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

end AnomalousScaling.FirstOrder

end
