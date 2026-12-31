module

public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.SecondOrder.Chain23.Chain
public import AnomalousScaling.SecondOrder.Chain23.Slope
public import AnomalousScaling.SecondOrder.Chain23.SlopeAverage
public import AnomalousScaling.SecondOrder.Chain23.Step
public import AnomalousScaling.SecondOrder.Second.Main
public import AnomalousScaling.SecondOrder.Slopes.Lemma
public import AnomalousScaling.SecondOrder.Slopes.Sigma
import AnomalousScaling.Discharge.TwoLevel
import AnomalousScaling.TwoLevel.A2.Main
import AnomalousScaling.TwoLevel.B4.Main
import AnomalousScaling.Weighted.Discharge.Main

/-! # Unconditional two-level estimate, part (b), and second-order remainders

Each theorem is the conditional theorem of the same name with suffix `_of_if`, with its premises
supplied by their proofs. -/

public section

namespace AnomalousScaling.TwoLevel

/-- Two-level estimate, part (b). -/
theorem two_level_b : AnomalousScaling.Interfaces.TwoLevelBStmt := two_level_b_of_if two_level_a

end AnomalousScaling.TwoLevel

section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.TwoLevel AnomalousScaling.Weighted AnomalousScaling.FirstOrder
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.SecondOrder

end AnomalousScaling.SecondOrder

end

section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.Weighted AnomalousScaling.FirstOrder
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.SecondOrder

end AnomalousScaling.SecondOrder

end

section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

end AnomalousScaling.SecondOrder

end

section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

end AnomalousScaling.SecondOrder

end

section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

end AnomalousScaling.SecondOrder

end

section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.FirstOrder AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

end AnomalousScaling.SecondOrder

end

section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.SecondOrder

/-- AZ Theorem 3.14 (second-order remainders). -/
theorem second_order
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
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      (∀ q : ℝ, 2 ≤ q → q ≤ p →
        ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun i y ↦
          Real.exp (2 * p * Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1)) *
            Book.Ch02.vecNorm (obsGrand M hs e' y ω) ^ (p - q) *
            (Book.Ch02.vecNorm (obsRemV M hs e' y ω) +
              Book.Ch02.matrixOperatorNorm (coarseSlope M hs i ω) *
                Book.Ch02.vecNorm (obsGrand M hs e' y ω)) ^ q) ∂M.P.toMeasure ≤
          ENNReal.ofReal ((C * Real.sqrt (q * γ)) ^ q) * structureFunction M n e e' p L') ∧
      ∫⁻ ω, ENNReal.ofReal (pairCellAvg fun _ y ↦ Book.Ch02.vecNorm (obsRemW M hs e' y ω) ^ p)
          ∂M.P.toMeasure ≤
        ENNReal.ofReal ((C * p * γ) ^ p) * structureFunction M n e e' p L' :=
  second_order_of_if AnomalousScaling.TwoLevel.two_level_b d hd cstar hcstar κ hκ

end AnomalousScaling.SecondOrder

end
