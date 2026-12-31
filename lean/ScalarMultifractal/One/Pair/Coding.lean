module

public import ScalarMultifractal.One.Pair.States
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-! # Triadic addresses of the points of a cell (Section 14.1, Step 4)

Source: `sections/10b-heights.tex:11-15`. An address `α ∈ ({-1, 0, 1}^d)^ℕ` names the point
`∑ 3^{-i} α_i` of `D̄`, and its first `n` digits name a cell of scale `-n`. Every `x ∈ A_*` has an
address, for which the cells are the cells `Q_{2+n}(x)`, and the point of the address is `9 x`. -/

public section

open MeasureTheory Filter Topology Set PiNat Homogenization AnomalousScaling IntermittentField

namespace ScalarMultifractal.One.Pair

variable {d : ℕ}

/-- The digits `{-1, 0, 1}^d`, numbered from zero. -/
abbrev Digit (d : ℕ) : Type := Fin d → Fin 3

/-- The value `-1`, `0` or `1` of a digit. -/
@[expose] def digitVal (a : Fin 3) : ℤ := (a : ℕ) - 1

private theorem abs_digitVal_le (a : Fin 3) : |digitVal a| ≤ 1 := by
  rw [abs_le, digitVal]
  lia

private theorem digitVal_injective : Function.Injective digitVal := fun a b h ↦ by
  rw [digitVal, digitVal] at h
  exact Fin.ext (by lia)

/-- The index of the cell of scale `-n` named by the first `n` digits. -/
@[expose] def centre (α : ℕ → Digit d) : ℕ → Fin d → ℤ
  | 0 => 0
  | n + 1 => fun i ↦ 3 * centre α n i + digitVal (α n i)

/-- The point `∑ 3^{-i} α_i` of an address. -/
@[expose] noncomputable def point (α : ℕ → Digit d) : Vec d :=
  fun i ↦ ∑' k : ℕ, (digitVal (α k i) : ℝ) / 3 ^ (k + 1)

private theorem hasSum_third : HasSum (fun k : ℕ ↦ (1 : ℝ) / 3 ^ (k + 1)) (1 / 2) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 3)
  have e : (1 / 3 : ℝ) * (1 - 1 / 3)⁻¹ = 1 / 2 := by norm_num
  rw [e] at h
  exact h.congr_fun fun k ↦ by rw [pow_succ, one_div_pow]; ring

private theorem norm_term_le (α : ℕ → Digit d) (i : Fin d) (k : ℕ) :
    ‖(digitVal (α k i) : ℝ) / 3 ^ (k + 1)‖ ≤ 1 / 3 ^ (k + 1) := by
  rw [norm_div, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ (k + 1)), Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (by exact_mod_cast abs_digitVal_le _) (by positivity)

private theorem summable_term (α : ℕ → Digit d) (i : Fin d) :
    Summable fun k : ℕ ↦ (digitVal (α k i) : ℝ) / 3 ^ (k + 1) :=
  hasSum_third.summable.of_norm_bounded (norm_term_le α i)

theorem abs_point_le (α : ℕ → Digit d) (i : Fin d) : |point α i| ≤ 1 / 2 :=
  tsum_of_norm_bounded hasSum_third (norm_term_le α i)

theorem continuous_point : Continuous (point (d := d)) := by
  refine continuous_pi fun i ↦ continuous_tsum (u := fun k : ℕ ↦ (1 : ℝ) / 3 ^ (k + 1)) (fun k ↦ ?_)
    hasSum_third.summable fun k α ↦ norm_term_le α i k
  exact (continuous_of_discreteTopology (f := fun a : Digit d ↦ (digitVal (a i) : ℝ) / 3 ^ (k + 1))).comp
    (continuous_apply k)

private theorem point_eq_first (α : ℕ → Digit d) (i : Fin d) :
    3 * point α i = digitVal (α 0 i) + point (shift 1 α) i := by
  rw [point, (summable_term α i).tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  congr 1
  · ring
  · refine tsum_congr fun k ↦ ?_
    rw [shift, add_comm 1 k, pow_succ _ (k + 1)]
    field_simp

/-- The point of an address lies in the cell of its first `n` digits, at the place given by the
other digits. -/
theorem pow_mul_point (α : ℕ → Digit d) (n : ℕ) (i : Fin d) :
    3 ^ n * point α i = centre α n i + point (shift n α) i := by
  induction n with
  | zero =>
    have : shift 0 α = α := funext fun k ↦ by simp only [shift, zero_add]
    simp [centre, this]
  | succ n ih =>
    have h := point_eq_first (shift n α) i
    have h0 : shift n α 0 = α n := by simp only [shift, add_zero]
    have hs : shift 1 (shift n α) = shift (n + 1) α := funext fun k ↦ by simp only [shift, add_assoc]
    rw [h0, hs] at h
    rw [pow_succ, mul_right_comm, ih, centre]
    push_cast
    linarith

theorem centre_eq_iff {α β : ℕ → Digit d} {n : ℕ} : centre β n = centre α n ↔ β ∈ cylinder α n := by
  induction n with
  | zero => simp [centre]
  | succ n ih =>
    constructor
    · intro h
      have h' (i : Fin d) : centre β n i = centre α n i ∧ digitVal (β n i) = digitVal (α n i) := by
        have hi := congrFun h i
        simp only [centre] at hi
        have h1 := abs_le.1 (abs_digitVal_le (β n i))
        have h2 := abs_le.1 (abs_digitVal_le (α n i))
        lia
      have hn := ih.1 (funext fun i ↦ (h' i).1)
      refine mem_cylinder_iff.2 fun i hi ↦ ?_
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact mem_cylinder_iff.1 hn i hi
      · exact funext fun j ↦ digitVal_injective (h' j).2
    · intro h
      have hn := ih.2 (cylinder_anti α n.le_succ h)
      have hd := mem_cylinder_iff.1 h n n.lt_succ_self
      exact funext fun i ↦ by simp only [centre, hn, hd]

/-- The address of a point of `A_*`. -/
noncomputable def address (x : Vec d) (k : ℕ) : Digit d :=
  fun i ↦ Fin.ofNat 3 (cellOf (-2 - ((k + 1 : ℕ) : ℤ)) x i - 3 * cellOf (-2 - (k : ℤ)) x i + 1).toNat

theorem measurable_address : Measurable (address (d := d)) := by
  refine Measurable.of_eval fun k ↦ Measurable.of_eval fun i ↦ ?_
  have h (n : ℤ) : Measurable fun x : Vec d ↦ cellOf n x i := by
    have : (fun x : Vec d ↦ cellOf n x i) = fun x ↦ ⌊x i / (3 : ℝ) ^ n + 1 / 2⌋ :=
      funext fun x ↦ round_eq _
    exact this ▸ (((measurable_pi_apply i).div_const _).add_const _).floor
  exact (measurable_of_countable fun p : ℤ × ℤ ↦ Fin.ofNat 3 (p.1 - 3 * p.2 + 1).toNat).comp
    ((h _).prodMk (h _))

private theorem digitVal_address (x : Vec d) (k : ℕ) (i : Fin d) :
    digitVal (address x k i) = cellOf (-2 - ((k + 1 : ℕ) : ℤ)) x i - 3 * cellOf (-2 - (k : ℤ)) x i := by
  have h3 : (3 : ℝ) ^ (-2 - (k : ℤ)) = 3 * 3 ^ (-2 - ((k + 1 : ℕ) : ℤ)) := by
    rw [← zpow_one_add₀ (by norm_num)]; congr 1; push_cast; ring
  have h0 : (0 : ℝ) < 3 ^ (-2 - ((k + 1 : ℕ) : ℤ)) := by positivity
  set y := x i / (3 : ℝ) ^ (-2 - (k : ℤ)) with hy
  have hy' : x i / (3 : ℝ) ^ (-2 - ((k + 1 : ℕ) : ℤ)) = 3 * y := by rw [hy, h3]; field_simp
  have hb : -1 ≤ round (3 * y) - 3 * round y ∧ round (3 * y) - 3 * round y ≤ 1 := by
    rw [round_eq, round_eq]
    have h1 := Int.floor_le (y + 1 / 2)
    have h2 := Int.lt_floor_add_one (y + 1 / 2)
    have h3 := Int.floor_le (3 * y + 1 / 2)
    have h4 := Int.lt_floor_add_one (3 * y + 1 / 2)
    constructor
    · have : (3 * ⌊y + 1 / 2⌋ - 2 : ℤ) < ⌊3 * y + 1 / 2⌋ := by
        have : ((3 * ⌊y + 1 / 2⌋ - 2 : ℤ) : ℝ) < ⌊3 * y + 1 / 2⌋ := by push_cast; linarith
        exact_mod_cast this
      lia
    · have : ⌊3 * y + 1 / 2⌋ < (3 * ⌊y + 1 / 2⌋ + 2 : ℤ) := by
        have : (⌊3 * y + 1 / 2⌋ : ℝ) < ((3 * ⌊y + 1 / 2⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      lia
  have hc1 : cellOf (-2 - ((k + 1 : ℕ) : ℤ)) x i = round (3 * y) := by rw [← hy']; rfl
  have hc2 : cellOf (-2 - (k : ℤ)) x i = round y := rfl
  rw [digitVal, address, hc1, hc2, Fin.val_ofNat]
  lia

/-- The cells of the address of `x ∈ A_*` are those of `x`. -/
theorem centre_address {x : Vec d} (hx : cellOf (-2) x = 0) (n : ℕ) :
    centre (address x) n = cellOf (-2 - (n : ℤ)) x := by
  induction n with
  | zero => simp [centre, hx]
  | succ n ih =>
    funext i
    change 3 * centre (address x) n i + digitVal (address x n i) = _
    rw [digitVal_address, ih]
    ring

/-- The point of the address of `x ∈ A_*` is `9 x`. -/
theorem point_address {x : Vec d} (hx : cellOf (-2) x = 0) (i : Fin d) :
    point (address x) i = 9 * x i := by
  have hb (n : ℕ) : |9 * x i - point (address x) i| ≤ ((3 : ℝ) ^ n)⁻¹ := by
    have h3 : (0 : ℝ) < 3 ^ n := by positivity
    have h1 := pow_mul_point (address x) n i
    rw [centre_address hx] at h1
    have h2 := abs_point_le (shift n (address x)) i
    have h4 := abs_sub_round (x i / (3 : ℝ) ^ (-2 - (n : ℤ)))
    have h5 : x i / (3 : ℝ) ^ (-2 - (n : ℤ)) = 3 ^ n * (9 * x i) := by
      rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_neg]
      field_simp
      norm_num
    rw [h5] at h4
    have h6 : (cellOf (-2 - (n : ℤ)) x i : ℝ) = round (3 ^ n * (9 * x i)) := by rw [← h5]; rfl
    have h7 : 3 ^ n * |9 * x i - point (address x) i| ≤ 1 := by
      rw [← abs_of_pos h3, ← abs_mul, mul_sub, h1, h6]
      rw [abs_le] at *
      constructor <;> linarith
    rwa [← one_div, le_div_iff₀' h3]
  have hlim : Tendsto (fun n : ℕ ↦ ((3 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have := ge_of_tendsto' hlim hb
  linarith [abs_nonpos_iff.1 this]

/-- The point of the remaining digits is the position of `x` in its cell. -/
theorem point_shift_address {x : Vec d} (hx : cellOf (-2) x = 0) (n : ℕ) (i : Fin d) :
    point (shift n (address x)) i = 3 ^ n * (9 * x i) - cellOf (-2 - (n : ℤ)) x i := by
  have h := pow_mul_point (address x) n i
  rw [centre_address hx, point_address hx] at h
  linarith

end ScalarMultifractal.One.Pair
