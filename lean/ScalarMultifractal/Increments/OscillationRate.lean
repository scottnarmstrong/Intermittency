module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Topology.Instances.EReal.Lemmas
public import ScalarMultifractal.Frozen.Defs.cubeCells
public import ScalarMultifractal.Increments.Cells
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.Window.Objects
import AnomalousScaling.TwoLevel.WindowAB.GridExpansion
import QuenchedIntermittency.Common.Rates.LogRate
import ScalarMultifractal.Cells.Family
import ScalarMultifractal.Increments.Rates
import ScalarMultifractal.Increments.Upper

/-!
# The logarithmic rate of the oscillations

`sections/06-pressure.tex:104`. The averages of `(3^N osc_Q u)^p` over the cells of `A_*` are
`3^{pN} |A_*|⁻¹ ∑_Q |Q| (osc_Q u)^p`; so their logarithmic rate is `a + p`, if `a` is the rate of the sums.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Increments

variable {d : ℕ}

private theorem average_eq (u : Vec d → ℝ) {p : ℝ} (hp : 0 ≤ p) (N : ℕ) (h : -(N : ℤ) ≤ -2) :
    (∑ Q ∈ cubeCells 0 (-2) (-(N : ℤ)) h, (ENNReal.ofReal ((3 : ℝ) ^ N) * Metric.ediam (u '' Q)) ^ p) /
        ((cubeCells (d := d) 0 (-2) (-(N : ℤ)) h).card : ℝ≥0∞) =
      (volume (cube (0 : Vec d) (-2)))⁻¹ * 3 ^ (p * N) * oscSum u p (-2) (-(N : ℤ)) := by
  have hc : (cubeCells (d := d) 0 (-2) (-(N : ℤ)) h).card = (cellIndex d (-(N : ℤ)) (-2)).ncard := by
    rw [Cells.card_cubeCells, TwoLevel.ncard_cellIndex_eq_pow h]
  have h3N : ENNReal.ofReal ((3 : ℝ) ^ N) ^ p = 3 ^ (p * N) := by
    rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm]
  set v := volume (cube (0 : Vec d) (-(N : ℤ)))
  have hv0 : v ≠ 0 := (volume_cube_pos _ _).ne'
  have hvt : v ≠ ⊤ := (volume_cube_lt_top _ _).ne
  have hosc : oscSum u p (-2) (-(N : ℤ)) = v * ∑ y ∈ (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset,
      Metric.ediam (u '' cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ^ p := by
    rw [oscSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [volume_cube_eq _ 0]
  rw [hc, Cells.sum_cubeCells, hosc, volume_cube_eq_ncard_mul h 0,
    ENNReal.mul_inv (.inr hvt) (.inr hv0)]
  simp only [TwoLevel.latticePt_zero, zero_add, ENNReal.mul_rpow_of_nonneg _ _ hp, h3N]
  rw [← Finset.mul_sum, div_eq_mul_inv]
  set T := ∑ y ∈ (finite_cellIndex d (-(N : ℤ)) (-2)).toFinset, Metric.ediam (u '' cube (latticePt (-(N : ℤ)) y) (-(N : ℤ))) ^ p
  set c : ℝ≥0∞ := ((cellIndex d (-(N : ℤ)) (-2)).ncard : ℝ≥0∞)
  calc 3 ^ (p * N) * T * c⁻¹ = c⁻¹ * 3 ^ (p * N) * T * 1 := by ring
    _ = c⁻¹ * 3 ^ (p * N) * T * (v⁻¹ * v) := by rw [ENNReal.inv_mul_cancel hv0 hvt]
    _ = _ := by ring

/-- **The rate of the oscillations** in the form of the statement, from the bounds of `oscSum`. -/
theorem tendsto_oscillation_rate {u : Vec d → ℝ} {p a : ℝ} (hp : 0 ≤ p)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      3 ^ ((a - ε) * N) ≤ oscSum u p (-2) (-(N : ℤ)) ∧ oscSum u p (-2) (-(N : ℤ)) ≤ 3 ^ ((a + ε) * N)) :
    Tendsto (fun N : ℕ ↦ ENNReal.log
        ((∑ Q ∈ cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega),
            (ENNReal.ofReal ((3 : ℝ) ^ (N + 2)) * Metric.ediam (u '' Q)) ^ p) /
          ((cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega)).card : ℝ≥0∞)) *
        ((((N : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 ((a + p : ℝ) : EReal)) := by
  have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3' : (3 : ℝ≥0∞) ≠ ⊤ := by norm_num
  set V := volume (cube (0 : Vec d) (-2))
  have hV0 : V ≠ 0 := (volume_cube_pos _ _).ne'
  have hVt : V ≠ ⊤ := (volume_cube_lt_top _ _).ne
  have hx (N : ℕ) : (∑ Q ∈ cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega),
      (ENNReal.ofReal ((3 : ℝ) ^ (N + 2)) * Metric.ediam (u '' Q)) ^ p) /
        ((cubeCells (d := d) 0 (-2) (-((N : ℤ) + 2)) (by omega)).card : ℝ≥0∞) =
      V⁻¹ * 3 ^ (p * (N + 2 : ℕ)) * oscSum u p (-2) (-((N + 2 : ℕ) : ℤ)) := average_eq u hp (N + 2) (by omega)
  have hpow (b : ℝ) (N : ℕ) : ENNReal.ofReal ((3 : ℝ) ^ (b * ((N : ℝ) + 2))) = 3 ^ (b * (N + 2 : ℕ)) := by
    rw [← ENNReal.ofReal_rpow_of_pos (by norm_num), ENNReal.ofReal_ofNat, Nat.cast_add, Nat.cast_ofNat]
  simp only [hx]
  refine tendsto_of_le_liminf_of_limsup_le
    (QuenchedIntermittency.Common.qicommon_liminf_logRate_ge fun ε hε ↦ ?_)
    (QuenchedIntermittency.Common.qicommon_limsup_logRate_le fun ε hε ↦ ?_)
  · filter_upwards [(tendsto_add_atTop_nat 2).eventually (h (ε / 2) (by linarith)), (tendsto_add_atTop_nat 2).eventually
      (eventually_mul_three_rpow_le (show a + p - ε < a + p - ε / 2 by linarith) hVt 0)] with N h1 h2
    rw [add_zero] at h2
    rw [hpow]
    refine (ENNReal.mul_le_mul_iff_right hV0 hVt).1 (h2.trans ?_)
    rw [show (a + p - ε / 2) * ((N + 2 : ℕ) : ℝ) = p * (N + 2 : ℕ) + (a - ε / 2) * (N + 2 : ℕ) by ring,
      ENNReal.rpow_add _ _ h3 h3', mul_assoc, ← mul_assoc V, ENNReal.mul_inv_cancel hV0 hVt, one_mul]
    exact mul_le_mul' le_rfl h1.1
  · filter_upwards [(tendsto_add_atTop_nat 2).eventually (h (ε / 2) (by linarith)), (tendsto_add_atTop_nat 2).eventually
      (eventually_mul_three_rpow_le (show a + p + ε / 2 < a + p + ε by linarith) (ENNReal.inv_ne_top.2 hV0) 0)] with N h1 h2
    rw [add_zero] at h2
    rw [hpow]
    refine (mul_le_mul' le_rfl h1.2).trans (le_trans (le_of_eq ?_) h2)
    rw [mul_assoc, ← ENNReal.rpow_add _ _ h3 h3']
    congr 2
    ring

end ScalarMultifractal.Increments
