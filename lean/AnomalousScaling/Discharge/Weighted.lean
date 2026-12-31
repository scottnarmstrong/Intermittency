module

public import AnomalousScaling.Weighted.Children.RobustMax
public import AnomalousScaling.Weighted.Children.TreeChild
public import AnomalousScaling.Weighted.Moments.Robust
import AnomalousScaling.Weighted.Discharge.Main
import AnomalousScaling.Weighted.Tree.Estimate

/-! # Unconditional auxiliary weighted estimates

Each theorem is the conditional theorem of the same name with suffix `_of_if`, with its premises
supplied by their proofs. -/

public section

section

open Homogenization Homogenization.Book.Ch02 Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

variable {d : ℕ} [NeZero d]

/-- The root of the robust maximum. -/
theorem robustMax_root_le
    (hd : 2 ≤ d) {cstar κ : ℝ} (hcstar : cstar ∈ Set.Ioc 0 (3 / 2))
    (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Csl ≥ (1 : ℝ), ∃ cb ∈ Set.Ioc (0 : ℝ) 1, ∀ cT ∈ Set.Ioc 0 cb,
    ∃ c₀ ∈ Set.Ioc (0 : ℝ) 1, ∀ c ∈ Set.Ioc 0 c₀, ∃ γ₀ ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ {γ p : ℝ}, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ h : ℕ, (h : ℤ) = blockLength κ γ →
    ∀ (n : ℤ) (r : ℕ), r < h → ∀ (e e' : Vec d), vecNorm e = 1 → vecNorm e' = 1 →
    ∀ (b : ℕ) (a : ℤ), a ≤ b →
      robustMax M M.nu γ (thetaOne cT cstar γ h) n h r e' p a ^ (1 / p) ≤
        2 + 2 * ENNReal.ofReal (chiConstant d * Csl) *
          (max (structureFunction M n e e' p (n + 2))
            ((Finset.range b).sup fun k ↦ structureFunction M n e e' p (residueScale n h r k)))
            ^ (1 / p) :=
  robustMax_root_le_of_if AnomalousScaling.Weighted.l_wt_leaf hd hcstar hκ

end AnomalousScaling.Weighted

end

section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

end AnomalousScaling.Weighted

end

section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Weighted

end AnomalousScaling.Weighted

end
