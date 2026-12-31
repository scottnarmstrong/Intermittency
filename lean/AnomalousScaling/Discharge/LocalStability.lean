module

public import AnomalousScaling.LocalStability.Collar.Insert
public import AnomalousScaling.LocalStability.Collar.Main
public import AnomalousScaling.LocalStability.Energies.Main
public import AnomalousScaling.LocalStability.Stability.Goal
public import AnomalousScaling.LocalStability.Stability.Main
import AnomalousScaling.TwoLevel.A2.Main
import AnomalousScaling.Weighted.Discharge.Main

/-! # Unconditional local stability

Each theorem is the conditional theorem of the same name with suffix `_of_if`, with its premises
supplied by their proofs. -/

public section

section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.LocalStability

end AnomalousScaling.LocalStability

end

section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.TwoLevel AnomalousScaling.LocalStability.Whitney
open scoped ENNReal

namespace AnomalousScaling.LocalStability

end AnomalousScaling.LocalStability

end

section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.LocalStability.Whitney
open scoped ENNReal Pointwise

namespace AnomalousScaling.LocalStability

end AnomalousScaling.LocalStability

end

section

open MeasureTheory ProbabilityTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Homogenization.Book.Ch02 (vecNorm)
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.LocalStability.Whitney
open scoped ENNReal

namespace AnomalousScaling.LocalStability

end AnomalousScaling.LocalStability

end

section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

/-- Local stability of the coarse slope. -/
theorem local_stability
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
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
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
    Integrable (coarseSlope M hs i) M.P.toMeasure.completion ∧
    ∃ X : (ℤ → ShellField d) → Mat d, Measurable[farSigma M i] X ∧
      Integrable X M.P.toMeasure.completion ∧
      ∫⁻ ω, (structureFunction M n e e' p L' + ENNReal.ofReal (cellAvg (pairCells d n L' i.1)
          fun y ↦ Book.Ch02.vecNorm (obsGrand M hs e' y ω) ^ p)) *
        ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (condSlope M hs i ω - X ω))
          ∂M.P.toMeasure.completion ≤
        ENNReal.ofReal (C * p * γ) * structureFunction M n e e' p L' :=
  local_stability_of_if AnomalousScaling.TwoLevel.two_level_a d hd cstar hcstar κ hκ

end AnomalousScaling.LocalStability

end
