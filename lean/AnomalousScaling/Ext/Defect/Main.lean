module

public import AnomalousScaling.Ext.Second.Defect
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.obsRemV
public import AnomalousScaling.Frozen.Defs.obsRemW
public import AnomalousScaling.Frozen.Defs.pairCellAvg
import AnomalousScaling.Ext.Second.Main

/-!
# The cell defect and second-order remainders on the pressure range

The cell defect (AZ Lemma l.blk.defect) on the range from order one supplies the bottom
estimate for the pressure-range form of AZ Theorem 3.14.
-/

public section

namespace AnomalousScaling.Interfaces

/-- The cell defect bound on the range from order one. -/
theorem cellDefectFrom_one : CellDefectFrom 1 := by
  intro d _ hd cstar hcstar κ hκ J₀
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀max, hdefect⟩ :=
    Block.blk_exists_cell_defect_of_sqrt_bound d hd cstar hcstar.1 κ hκ J₀
  refine ⟨C, 1, hC, one_pos, le_rfl, ?_⟩
  intro c hc hc1
  refine ⟨γ₀, hγ₀, hγ₀max, ?_⟩
  intro γ p hr
  have hsqrt := (Second.orderRange_blockLength_range le_rfl hκ.1 hc hc1 hγ₀max hr).2.2.2.2.1
  exact hdefect γ p hr.1 hr.2.1 hr.2.2.1 hsqrt

end AnomalousScaling.Interfaces

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Second

/-- **AZ Theorem 3.14** on the pressure range, with part (a) for every `1 ≤ q ≤ p`. -/
theorem second_order_pressure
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
  second_order_of_one_le Interfaces.cellDefectFrom_one d hd cstar hcstar κ hκ

end AnomalousScaling.Second
