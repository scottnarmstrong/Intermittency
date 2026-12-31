module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf

/-! Proof of the theorem `IntermittentField.cellOf_eq_of_mem` (`sections/01-statements.tex:287`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem cellOf_eq_of_mem {n : ℤ} {x : Vec d} {z : Fin d → ℤ} (hx : x ∈ cube (latticePt n z) n) :
    cellOf n x = z := by
  funext i
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  rw [cube, Set.mem_vadd_set_iff_neg_vadd_mem, mem_openCubeSet_originCube_iff] at hx
  have hi := hx i
  simp only [vadd_eq_add, Pi.add_apply, Pi.neg_apply, latticePt, Pi.smul_apply,
    smul_eq_mul] at hi
  have hlo : (z i : ℝ) - 1 / 2 < x i / 3 ^ n := by
    rw [lt_div_iff₀ h3]; linarith only [hi.1]
  have hhi : x i / 3 ^ n < (z i : ℝ) + 1 / 2 := by
    rw [div_lt_iff₀ h3]; linarith only [hi.2]
  rw [cellOf, round_eq, Int.floor_eq_iff]
  constructor <;> linarith only [hlo, hhi]

end IntermittentField.Provider
