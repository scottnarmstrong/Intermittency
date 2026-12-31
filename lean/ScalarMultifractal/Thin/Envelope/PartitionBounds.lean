module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cube
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import MatrixChaos.Frozen.Defs.partitionExponent
public import ScalarMultifractal.Frozen.Defs.energyCellMass
public import ScalarMultifractal.Frozen.Defs.energyMeasureOf
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import ScalarMultifractal.Frozen.energyMeasureOf_apply
import ScalarMultifractal.Thin.Envelope.EnergyRates
import ScalarMultifractal.Thin.Envelope.Partition
import ScalarMultifractal.Thin.Envelope.Rates
import ScalarMultifractal.Thin.Envelope.TreeBounds

/-! # The envelopes of the partition exponents on `(0, 1/2]` (Theorem 3.12)

Source: `sections/09-thin.tex:170`. The lower bound comes from the fractional moments, the upper bound
from the trees at the exponents `x_q = x_* + 4q/(d + 2) ∈ [x_*, 0]`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Thin.Envelope

/-- The partition sums of `τ`, `μ_ξ` are those of the cell masses. -/
theorem sum_energyMeasureOf {d : ℕ} (s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1})
    {A : VectorMeasure (Vec d) (Mat d)} (hA : ∀ E, MeasurableSet E → (A E).PosSemidef) (q : ℝ)
    (z : Fin d → ℤ) (k n : ℤ) (h : n ≤ k) :
    ∑ Q ∈ cubeCells z k n h, energyMeasureOf s A hA Q ^ q =
      ∑ Q ∈ cubeCells z k n h, energyCellMass s A Q ^ q :=
  Finset.sum_congr rfl fun Q hQ ↦ by
    rw [energyMeasureOf_apply s hA (cubeCells_measurableSet _ _ _ _ Q hQ)]

/-- **(e.thin.envelope), lower bound**, almost surely for all `q ∈ (0, 1/2]` at once. -/
theorem exists_le_liminf_partitionExponent (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        ∀ᵐ ω ∂M.P.toMeasure, ∀ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          ∀ (q : ℝ) (hq : 0 < q), q ≤ 1 / 2 →
          ((d * (q - 1) - 2 * γ / ((d : ℝ) + 2) * q * (q - 1) - ε * γ : ℝ) : EReal) ≤
            liminf (fun N : ℕ ↦ partitionExponent (energyMeasureOf s (μ ω) hA) q
                (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega) hq.ne'
                (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop := by
  obtain ⟨γ0, h0, H⟩ := exists_energy_upper_rates d hd cstar hcstar κ hκ hε
  refine ⟨γ0, h0, fun γ hγ hle M hM hrot μ hμ s ↦ ?_⟩
  filter_upwards [(H γ hγ hle M hM hrot μ hμ s).2] with ω hω hA q hq hq2
  have h := upperLogRate_partition_le (d := d) (q := q)
    (fun N ↦ partitionSum_eq (energyCellMass s (μ ω)) hq N) (hω q hq hq2)
  rw [(partitionExponent_rates _ hq.ne').1]
  simp only [sum_energyMeasureOf]
  refine le_trans (le_of_eq ?_) (EReal.neg_le_neg_iff.2 h)
  rw [← EReal.coe_neg]
  congr 1
  ring

/-- **(e.thin.envelope), upper bound**, almost surely on `{μ(A_*) > 0}` for all `q ∈ (0, 1/2]` at once. -/
theorem exists_limsup_partitionExponent_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ γ0 : ℝ, 0 < γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ s : Option {ξ : Vec d // Book.Ch02.vecNorm ξ = 1},
        ∀ᵐ ω ∂M.P.toMeasure, ∀ hA : ∀ E, MeasurableSet E → (μ ω E).PosSemidef,
          0 < energyMeasureOf s (μ ω) hA (cube 0 (-2)) → ∀ (q : ℝ) (hq : 0 < q), q ≤ 1 / 2 →
            limsup (fun N : ℕ ↦ partitionExponent (energyMeasureOf s (μ ω) hA) q
                (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2) (by omega) hq.ne'
                (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop ≤
          ((d * (q - 1) - 2 * γ / ((d : ℝ) + 2) * q * (q - 1) + ε * γ : ℝ) : EReal) := by
  obtain ⟨γ0, h0, H⟩ := exists_tree_bounds d hd cstar hcstar κ hκ
    (isCompact_Icc (a := -(2 / ((d : ℝ) + 2))) (b := 0)) Set.Icc_subset_Ici_self hε
  refine ⟨γ0, h0, fun γ hγ hle M hM hrot μ hμ s ↦ ?_⟩
  filter_upwards [H γ hγ hle M hM hrot μ hμ s] with ω hω hA hpos q hq hq2
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  refine ((hω hA hpos ((4 * q - 2) / ((d : ℝ) + 2)) ⟨?_, ?_⟩).2 q hq.ne').trans_eq ?_
  · rw [← neg_div]
    gcongr
    linarith
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd2.le
  · congr 1
    field_simp
    ring

end ScalarMultifractal.Thin.Envelope
