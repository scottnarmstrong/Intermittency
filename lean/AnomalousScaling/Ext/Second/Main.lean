module

public import AnomalousScaling.Ext.Second.TwoLevel
public import AnomalousScaling.Ext.Second.Defect
public import AnomalousScaling.Ext.Tree.PressureRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.obsRemV
public import AnomalousScaling.Frozen.Defs.obsRemW
public import AnomalousScaling.Frozen.Defs.pairCellAvg
import AnomalousScaling.SecondOrder.Second.Main

/-!
# Second-order remainders on the range `𝓡₁`

AZ Theorem 3.14 (`sections/11-second-order.tex`) for the pairs `(γ, p)` with `1 ≤ p`, in the range of
*The multifractal structure* (`sections/06-pressure.tex`), with (a) for `1 ≤ q ≤ p`. The proof is
`SecondOrder.second_order_of_order` at the order one, from Theorem 9.2 (a), (b), (c) at the order
one (`Ext/Second/TwoLevel.lean`); the premise `CellDefectFrom 1` is the cell-defect lemma
l.blk.defect at the order one (`Ext/Second/Defect.lean`).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.Second

/-- **AZ Theorem 3.14** at the range `𝓡₁`, given the cell defect at the order one. -/
theorem second_order_of_one_le (hCD : Interfaces.CellDefectFrom 1)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ pressureRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m,
      (∀ q : ℝ, 1 ≤ q → q ≤ p →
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
  AnomalousScaling.SecondOrder.second_order_of_order 1 le_rfl AnomalousScaling.TwoLevel.two_level_a_of_one_le
    AnomalousScaling.TwoLevel.two_level_b_of_one_le AnomalousScaling.TwoLevel.two_level_c_of_one_le hCD d hd cstar hcstar κ hκ

end AnomalousScaling.Second
