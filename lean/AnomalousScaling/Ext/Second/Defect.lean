module

public import AnomalousScaling.Ext.Second.Range
public import AnomalousScaling.Block.Defect3.CellDefect

/-!
# The cell defect as a premise, from the order `a`

`Interfaces.CellDefectFrom a` is the statement of `AnomalousScaling.Block.blk_exists_cell_defect`
(AZ Lemma l.blk.defect, `sections/10-block.tex:51-53`) with the range `orderRange a` in place of
`admissibleRange`. For `a = 2` it is that lemma (`CellDefectFrom_two`). The bottom estimate of AZ
Section 11 is proved from it for every `a ≥ 1`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Block

namespace AnomalousScaling.Interfaces

/-- Lemma l.blk.defect for `a ≤ p ≤ c (γh)^{-1/2}`; `blk_exists_cell_defect` is the case `a = 2`. -/
@[expose] def CellDefectFrom (a : ℝ) : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ cstar : ℝ, (0 < cstar ∧ cstar ≤ 3 / 2) →
    ∀ κ : ℝ, (2 / 3 < κ ∧ κ < 1) → ∀ J₀ : ℕ,
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ Second.orderRange a κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (g : ℕ) (hg : 1 ≤ g), (g : ℤ) ≤ J₀ * blockLength κ γ →
    ∀ (z z' : Fin d → ℤ) (hz : z' - z ∈ cellIndex d n (n + 2 + (g : ℤ) - 2)),
      let hl : n + 2 ≤ n + 2 + (g : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg g)
      let hD := (blk_cell_geometry (by omega : n + 3 ≤ n + 2 + (g : ℤ)) hz).2
      let Q := cellMatrix M.nu_pos hl hz
      let T := freshMatrix M (latticePt n z) (n + 2 + (g : ℤ)) g (cube (latticePt n z') n) hD
      let Qc := innerMatrix M.nu_pos (n + 2) (latticePt n z')
      ∀ q : ℝ, 1 ≤ q → q ≤ 16 * p →
        eLpNorm (fun ω ↦ matrixOperatorNorm (Q ω - Qc ω * (1 + T ω))) (ENNReal.ofReal q)
          M.P.toMeasure ≤ ENNReal.ofReal (C * Real.sqrt (q * γ))

/-- At the order two, `CellDefectFrom` is the lemma `blk_exists_cell_defect`. -/
theorem CellDefectFrom_two : CellDefectFrom 2 :=
  fun d _ hd cstar hcstar κ hκ J₀ ↦ AnomalousScaling.Block.blk_exists_cell_defect d hd cstar hcstar κ hκ J₀

end AnomalousScaling.Interfaces
