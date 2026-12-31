module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import ScalarMultifractal.Frozen.Defs.cellDensityAvg
public import ScalarMultifractal.Frozen.Defs.energyCellMass
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Inviscid.Cells.Structure
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Frozen.cubeCells_nonempty
import ScalarMultifractal.Pressure.Energy.Compare
import ScalarMultifractal.Pressure.Energy.Moment

/-!
# The annealed energy: measurability and finite mean

The cell averages `E_N(q)` of Theorem 3.6(a) of *The multifractal structure* are measurable in the shells and have
finite mean, for the trace and for every direction (`sections/06-pressure.tex:135-141`,
`sections/01-setting.tex:31-35`).
-/

public section

open MeasureTheory Filter Topology Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField ScalarMultifractal.Cells
open scoped ENNReal

namespace ScalarMultifractal.Pressure.Energy

variable {d : ℕ}

/-- An average over the cell indices of a cube, in `ℝ≥0∞`. -/
theorem ofReal_cellAvg_eq_sum_div (z : Fin d → ℤ) {k n : ℤ} (h : n ≤ k) {g : (Fin d → ℤ) → ℝ} (hg : ∀ y, 0 ≤ g y) :
    ENNReal.ofReal (cellAvg (cellIndex d n k) fun y ↦ g y) =
      (∑ y ∈ (finite_cellIndex d n k).toFinset, ENNReal.ofReal (g y)) / ((cubeCells z k n h).card : ℝ≥0∞) := by
  have hc : (cubeCells z k n h).card = Nat.card (cellIndex d n k) := by
    rw [Finset.card_eq_sum_ones, sum_cubeCells, ← Finset.card_eq_sum_ones,
      ← Set.ncard_eq_toFinset_card _ (finite_cellIndex d n k), Nat.card_coe_set_eq]
  have hpos : (0 : ℝ) < Nat.card (cellIndex d n k) := by
    rw [← hc]
    exact_mod_cast (cubeCells_nonempty _ _ _ _).card_pos
  rw [cellAvg, finsum_set_coe_eq_finsum_mem (cellIndex d n k),
    finsum_mem_eq_finite_toFinset_sum _ (finite_cellIndex d n k),
    ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast, hc,
    ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hg y]

/-- An average over the cell indices of `A_*`, in `ℝ≥0∞`. -/
theorem ofReal_cellAvg_cellIndex {n : ℤ} (hn : n ≤ -2) {g : (Fin d → ℤ) → ℝ} (hg : ∀ y, 0 ≤ g y) :
    ENNReal.ofReal (cellAvg (cellIndex d n (-2)) fun y ↦ g y) =
      (∑ y ∈ (finite_cellIndex d n (-2)).toFinset, ENNReal.ofReal (g y)) /
        ((cubeCells (d := d) 0 (-2) n hn).card : ℝ≥0∞) :=
  ofReal_cellAvg_eq_sum_div 0 hn hg

/-- The mean of `E_N(q)` is the average over the cells of the means. -/
theorem lintegral_cellDensityAvg {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : ∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E) (P : Measure (ℤ → ShellField d))
    (s : Option {ξ : Vec d // vecNorm ξ = 1}) {q : ℝ} (hq : 0 < q) (n : ℤ) (hn : n ≤ -2) :
    Measurable (fun ω ↦ cellDensityAvg (energyCellMass s (μ ω)) q hq 0 (-2) n hn) ∧
    ∫⁻ ω, cellDensityAvg (energyCellMass s (μ ω)) q hq 0 (-2) n hn ∂P =
      (∑ y ∈ (finite_cellIndex d n (-2)).toFinset, ∫⁻ ω, (energyCellMass s (μ ω) (cube (latticePt n y) n) /
        volume (cube (latticePt n y) n)) ^ q ∂P) / ((cubeCells (d := d) 0 (-2) n hn).card : ℝ≥0∞) := by
  have hm (y : Fin d → ℤ) : Measurable fun ω ↦ (energyCellMass s (μ ω) (cube (latticePt n y) n) /
      volume (cube (latticePt n y) n)) ^ q :=
    ((measurable_energyCellMass hμ s (measurableSet_cube _ _)).div_const _).pow_const _
  simp only [cellDensityAvg, sum_cubeCells, TwoLevel.latticePt_zero, zero_add, div_eq_mul_inv] at hm ⊢
  refine ⟨(Finset.measurable_fun_sum _ fun y _ ↦ hm y).mul_const _, ?_⟩
  rw [lintegral_mul_const _ (Finset.measurable_fun_sum _ fun y _ ↦ hm y), lintegral_finsetSum _ fun y _ ↦ hm y]

/-- **The annealed energy: measurability and finite mean.** For `N ≥ 2` and every order `q > 0` the average `E_N(q)` of
the trace, or of the direction `ξ`, is measurable in the shells and its mean is at most `B 3^{dNq}`, with `B` depending
on `d, c⋆, γ, q` only; in particular the mean is finite, uniformly in the direction. -/
theorem exists_lintegral_cellDensityAvg_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 → ∀ (q : ℝ) (hq : 0 < q), ∃ B : ℝ≥0∞, B < ⊤ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ (s : Option {ξ : Vec d // vecNorm ξ = 1}) (n : ℤ) (hn : n ≤ -2),
        Measurable (fun ω ↦ cellDensityAvg (energyCellMass s (μ ω)) q hq 0 (-2) n hn) ∧
        ∫⁻ ω, cellDensityAvg (energyCellMass s (μ ω)) q hq 0 (-2) n hn ∂M.P.toMeasure ≤
          ENNReal.ofReal ((((3 : ℝ) ^ n) ^ d)⁻¹ ^ q) * B := by
  obtain ⟨γ0, h0, H⟩ := exists_energyCellMass_moment_le d hd cstar hcstar
  refine ⟨γ0, h0, fun γ hγ hle q hq ↦ ?_⟩
  obtain ⟨B, hB, HB⟩ := H γ hγ hle q hq
  refine ⟨B, hB, fun M hM hrot μ hμ s n hn ↦ ?_⟩
  obtain ⟨h1, h2⟩ := lintegral_cellDensityAvg hμ.2.1 M.P.toMeasure s hq n hn
  refine ⟨h1, h2.trans_le (ENNReal.div_le_of_le_mul ?_)⟩
  have hc : (cubeCells (d := d) 0 (-2) n hn).card = (finite_cellIndex d n (-2)).toFinset.card := by
    rw [Finset.card_eq_sum_ones, sum_cubeCells, ← Finset.card_eq_sum_ones]
  rw [hc, mul_comm, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun y hy ↦ HB M hM hrot μ hμ s _ n ?_
  exact ivcells_cell_subset hn ((Set.Finite.mem_toFinset _).1 hy)

end ScalarMultifractal.Pressure.Energy
