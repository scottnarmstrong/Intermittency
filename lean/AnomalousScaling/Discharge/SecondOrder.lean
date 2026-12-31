module

public import AnomalousScaling.SecondOrder.Chain1.Endpoint
public import AnomalousScaling.SecondOrder.Chain1.First
public import AnomalousScaling.SecondOrder.Chain1.Window
public import AnomalousScaling.SecondOrder.Crude.Level
public import AnomalousScaling.SecondOrder.Window.Moments
import AnomalousScaling.Discharge.TwoLevel
import AnomalousScaling.TwoLevel.A2.Main
import AnomalousScaling.Weighted.Discharge.Main

/-! # Unconditional second-order estimates

Each theorem is the conditional theorem of the same name with suffix `_of_if`, with its premises
supplied by their proofs. -/

public section

section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal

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
open AnomalousScaling.Root AnomalousScaling.Weighted AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- The weighted moment of the chain defect. -/
theorem so_defect_weighted_p
    (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (J₀ Nstar : ℕ) (hNstar : 1 ≤ Nstar) :
    ∃ (D : ℕ) (C c₀ : ℝ), 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
    ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), AlmostMonotone M n e e' p κ r 2 b →
    ∀ (k₀ k l m : ℤ) (hs : IsTwoScales n (blockLength κ M.gamma).toNat J₀ Nstar 0 k₀ k l),
    l ≤ m → k₀ = residueScale n (blockLength κ M.gamma) r b →
    ∀ (X : cellIndex d n (m - 2) → (ℤ → ShellField d) → ℝ),
      (∀ y ω, 0 ≤ X y ω) →
      (∀ y, Measurable[sigmaGT M k₀] (X y)) →
      (∀ y z : cellIndex d n (m - 2), soCentre n k₀ y.1 = soCentre n k₀ z.1 → X y = X z) →
    ∀ (A : ℝ≥0∞),
      (∀ y, eLpNorm (fun ω ↦ ENNReal.ofReal (X y ω))
        (ENNReal.ofReal (2 * (16 * ((D : ℝ) + 3)) * p)) (completedLaw M) ≤ A) →
      (∫⁻ ω, ENNReal.ofReal (cellAvg _ (fun y : cellIndex d n (m - 2) ↦
        X y ω ^ p * vecNorm (so_chain_defect M hs.order e' y.1 ω) ^ p)) ∂completedLaw M) ≤
          (ENNReal.ofReal (C * p * γ) * A) ^ p * structureFunction M n e e' p k₀ :=
  so_defect_weighted_p_of_if AnomalousScaling.TwoLevel.two_level_c d hd cstar κ hcstar hκ J₀ Nstar hNstar

end AnomalousScaling.SecondOrder

end

section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.TwoLevel AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

end AnomalousScaling.SecondOrder

end

section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra AnomalousScaling.Weighted
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

end AnomalousScaling.SecondOrder

end
