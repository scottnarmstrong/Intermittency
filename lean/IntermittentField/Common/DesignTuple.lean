module

public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.Design
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor
import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable

/-! A tool shared by the proofs of `IntermittentField.isProbabilityMeasure_designPairLaw` and
`IntermittentField.designAverage_eq_integral_designLaw`: an auxiliary construction, not a statement of the paper. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

/-- A tool for the theorems below: for `s ≥ n_* + 2`, every cell `x + Q_j` chosen by the design lies in `□_s`, so the
rescaled tuple is a random variable. -/
theorem measurable_designTuple {r : ℕ} (M : ABKModel d) (D : Design d r) (s : ℤ)
    (hs : D.ambient + 2 ≤ s) (x : cellIndex d D.ambient (s - 2))
    (T : (j : Fin r) → cellIndex d (D.slot j) D.ambient) :
    haveI := neZero_of_model M
    Measurable fun ω j ↦ (meanFactor M s)⁻¹ • cubeMatrix M.nu_pos s 0
      (cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
        (D.slot j)) ω := by
  have := neZero_of_model M
  have h3 : ∀ k : ℤ, (0 : ℝ) < 3 ^ k := fun k ↦ zpow_pos (by norm_num) _
  have hle : ∀ {k l : ℤ}, k ≤ l → (3 : ℝ) ^ k ≤ 3 ^ l := fun h ↦
    zpow_le_zpow_right₀ (by norm_num) h
  have h9 : (3 : ℝ) ^ s = 9 * 3 ^ (s - 2) := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num), add_sub_cancel]
  refine Measurable.of_eval fun j ↦ ?_
  have hsub : cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
      (D.slot j) ⊆ cube 0 s := by
    intro w hw
    rw [mem_cube_iff_norm_sub_lt] at hw ⊢
    rw [sub_zero]
    refine (pi_norm_lt_iff (by positivity)).2 fun i ↦ ?_
    have hwi := (pi_norm_lt_iff (by positivity)).1 hw i
    have hx := (mem_openCubeSet_originCube_iff.1 x.2) i
    have hT := (mem_openCubeSet_originCube_iff.1 (T j).2) i
    have h1 := hle (D.slot_le j)
    have h2 : (3 : ℝ) ^ D.ambient ≤ 3 ^ (s - 2) := hle (by lia)
    simp only [latticePt, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_lt] at hwi hx hT ⊢
    constructor <;> linarith only [hwi.1, hwi.2, hx.1, hx.2, hT.1, hT.2, h1, h2, h9, h3 (s - 2)]
  have hc : Measurable fun ω ↦ cubeMatrix M.nu_pos s 0
      (cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
        (D.slot j)) ω :=
    Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ measurable_cubeAverage_of M.nu_pos s 0
      (fun z _ i k ↦ (measurable_apply_entry z i k).comp (measurable_coeffField _ s))
      (measurableSet_cube _ _) hsub _ a
  exact hc.const_smul ((meanFactor M s)⁻¹ : ℝ)

end IntermittentField
