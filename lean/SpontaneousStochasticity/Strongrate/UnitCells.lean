module

public import SpontaneousStochasticity.Frozen.Defs.TriadicCube
public import Homogenization.Geometry.TriadicPartition
import Homogenization.Geometry.CubeMeasure

/-! # The cell geometry on the side-three cube -/

public section

namespace SpontaneousStochasticity.Strongrate

open Homogenization MeasureTheory

/-- Identify the side-three carrier used by the resolvent with the
centered coarse-graining cube at level one. -/
theorem strongrate_unitCube_eq (d : ℕ) :
    openCube (0 : Vec d) 3 = openCubeSet (originCube d 1) := by
  ext x
  rw [openCubeSet_eq_pi_Ioo, cubeScaleFactor_originCube, zpow_one]
  simp only [openCube, originCube, Set.mem_pi, Set.mem_univ, true_implies, Pi.zero_apply,
    Int.cast_zero, zero_sub, zero_add]
  constructor <;> intro hx i <;> obtain ⟨hl, hu⟩ := hx i <;>
    exact ⟨by linarith only [hl], by linarith only [hu]⟩

/-- Mesh side and cell count at level `n ≤ 0` in the side-three domain. -/
theorem strongrate_unitCells_scale (d : ℕ) (n : ℤ) (hn : n ≤ 0) :
    let Q := originCube d 1
    let m := (1 - n).toNat
    cubeScaleFactor Q / (3 : ℝ) ^ m = (3 : ℝ) ^ n ∧
      ((descendantsAtDepth Q m).card : ℝ) = (3 : ℝ) ^ d * (3 : ℝ) ^ (-(d : ℤ) * n) := by
  intro Q m
  have hm : (m : ℤ) = 1 - n := Int.toNat_of_nonneg (by omega)
  constructor
  · rw [show Q = originCube d 1 from rfl, cubeScaleFactor_originCube,
      ← zpow_natCast, ← zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), hm]
    congr 1
    omega
  · rw [descendantsAtDepth_card, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      ← pow_mul, ← zpow_natCast, Nat.cast_mul, hm, ← zpow_natCast (3 : ℝ) d,
      ← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    ring

end SpontaneousStochasticity.Strongrate
