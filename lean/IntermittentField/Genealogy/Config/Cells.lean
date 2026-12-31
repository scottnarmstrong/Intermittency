module

public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
import AnomalousScaling.Prelim.CountGeo.Paths
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Arithmetic of the cells `cellOf` (Step 3 of Lemma 9.2, 06:76)

The cell index of a lattice translate, the cells inside a cube, measurability and volume of the cells. -/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The cell index is measurable. -/
theorem gnsplit_measurable_cellOf (n : ℤ) : Measurable (cellOf n : Vec d → Fin d → ℤ) := by
  refine Measurable.of_eval fun i ↦ ?_
  simp only [cellOf, round_eq]
  exact Int.measurable_floor.comp (((measurable_pi_apply i).div_const _).add_const _)

/-- Cells of scale `n` of a lattice translate: the index of `3^{n'} z + y` is `3^{n'-n} z` plus
the index of `y`, for `n ≤ n'`. -/
theorem gnsplit_cellOf_lattice_add {n n' : ℤ} (hn : n ≤ n') (z : Fin d → ℤ) (y : Vec d) :
    cellOf n (latticePt n' z + y) = (3 ^ (n' - n).toNat : ℤ) • z + cellOf n y := by
  funext i
  have h3 : (3 : ℝ) ^ n' / 3 ^ n = ((3 ^ (n' - n).toNat : ℤ) : ℝ) := by
    rw [← zpow_sub₀ (by norm_num)]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have : (latticePt n' z + y) i / (3 : ℝ) ^ n =
      y i / 3 ^ n + (((3 ^ (n' - n).toNat : ℤ) * z i : ℤ) : ℝ) := by
    simp only [latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at h3 ⊢
    rw [← h3]
    ring
  show round ((latticePt n' z + y) i / (3 : ℝ) ^ n) = (3 ^ (n' - n).toNat : ℤ) * z i +
    round (y i / (3 : ℝ) ^ n)
  rw [this, round_add_intCast]
  ring

/-- A point of `□_{n_*}` lies in a cell of scale `n ≤ n_*` of `□_{n_*}` (the cell is indexed by
`cellOf`). -/
theorem gnsplit_cellOf_mem {n nst : ℤ} (hn : n ≤ nst) {y : Vec d}
    (hy : ‖y‖ < (3 : ℝ) ^ nst / 2) : cellOf n y ∈ cellIndex d n nst := by
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  obtain ⟨a, ha⟩ : ∃ a : ℕ, 3 ^ (nst - n).toNat = 2 * a + 1 := Odd.pow (by decide)
  have hq : (3 : ℝ) ^ nst = 3 ^ n * (2 * a + 1) := by
    have : ((3 ^ (nst - n).toNat : ℕ) : ℝ) = 2 * a + 1 := by exact_mod_cast ha
    rw [← this]
    push_cast
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ (by norm_num)]
    congr 1
    ring
  refine mem_openCubeSet_originCube_iff.2 fun i ↦ ?_
  have hyi := abs_lt.1 (Real.norm_eq_abs _ ▸ ((pi_norm_lt_iff (by positivity)).1 hy i))
  have hyn : -((2 * a + 1 : ℝ) / 2) < y i / 3 ^ n ∧ y i / 3 ^ n < (2 * a + 1 : ℝ) / 2 := by
    rw [div_lt_iff₀ h3, lt_div_iff₀ h3]
    constructor <;> nlinarith [hyi.1, hyi.2, hq]
  have hr := abs_le.1 (abs_sub_round (y i / 3 ^ n))
  have h1 : (round (y i / 3 ^ n) : ℝ) < a + 1 := by linarith [hyn.2]
  have h2 : -(a : ℝ) - 1 < round (y i / 3 ^ n) := by linarith [hyn.1]
  have h1' : round (y i / 3 ^ n) ≤ a := by
    have : round (y i / 3 ^ n) < a + 1 := by exact_mod_cast h1
    omega
  have h2' : -(a : ℤ) ≤ round (y i / 3 ^ n) := by
    have : -(a : ℤ) - 1 < round (y i / 3 ^ n) := by exact_mod_cast h2
    omega
  have h1'' : (round (y i / 3 ^ n) : ℝ) ≤ a := by exact_mod_cast h1'
  have h2'' : -(a : ℝ) ≤ round (y i / 3 ^ n) := by exact_mod_cast h2'
  simp only [cellOf, Pi.smul_apply, smul_eq_mul]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1'' h3.le, mul_le_mul_of_nonneg_left h2'' h3.le]

/-- The cell `{y | cellOf n y = c}` is a box of side `3^n`. -/
theorem gnsplit_volume_cellOf (n : ℤ) (c : Fin d → ℤ) :
    volume {y : Vec d | cellOf n y = c} = ENNReal.ofReal ((3 : ℝ) ^ n) ^ d := by
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  have : {y : Vec d | cellOf n y = c} = Set.pi Set.univ fun i ↦
      Set.Ico (3 ^ n * ((c i : ℝ) - 1 / 2)) (3 ^ n * ((c i : ℝ) + 1 / 2)) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico]
    refine ⟨fun hy i ↦ ?_, fun hy ↦ funext fun i ↦ ?_⟩
    · have := congrFun hy i
      simp only [cellOf, round_eq, Int.floor_eq_iff] at this
      have e : 3 ^ n * (y i / 3 ^ n) = y i := mul_div_cancel₀ _ h3.ne'
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left (by linarith [this.1] :
          (c i : ℝ) - 1 / 2 ≤ y i / 3 ^ n) h3.le]
      · nlinarith [mul_lt_mul_of_pos_left (by linarith [this.2] :
          y i / 3 ^ n < (c i : ℝ) + 1 / 2) h3]
    · simp only [cellOf, round_eq, Int.floor_eq_iff]
      have := hy i
      have a1 := (le_div_iff₀ h3).2 (by linarith [this.1] : ((c i : ℝ) - 1 / 2) * 3 ^ n ≤ y i)
      have a2 := (div_lt_iff₀ h3).2 (by linarith [this.2] : y i < ((c i : ℝ) + 1 / 2) * 3 ^ n)
      constructor <;> linarith
  rw [this, Real.volume_pi_Ico]
  have e : ∀ i : Fin d, 3 ^ n * ((c i : ℝ) + 1 / 2) - 3 ^ n * ((c i : ℝ) - 1 / 2) = 3 ^ n :=
    fun i ↦ by ring
  simp only [e, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end IntermittentField
