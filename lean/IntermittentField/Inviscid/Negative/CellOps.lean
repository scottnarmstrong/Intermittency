module

public import IntermittentField.Inviscid.Negative.Cells
import IntermittentField.Genealogy.Config.Cells

/-!
# Algebra of the cell averages `P_n`: self-adjointness and `P_{n-1} P_n = P_n`

`sections/07-inviscid.tex:160-162`. The pairing identity `∫_D (P_n g) h = ∫_D g (P_n h)` follows from Fubini
for the symmetric kernel `1[cellOf n x = cellOf n y]`; `cellOf n` is a function of `cellOf (n-1)`, so `P_n g`
is constant on the cells of `𝒞_{n-1}(D)`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- The cell index at scale `n` is a function of the cell index at scale `n - 1`. -/
theorem ivneg_cellOf_succ (n : ℤ) (x : Vec d) :
    cellOf n x = fun i ↦ (cellOf (n - 1) x i + 1) / 3 := by
  funext i
  have h3 : (0 : ℝ) < 3 ^ n := zpow_pos (by norm_num) _
  have e : x i / (3 : ℝ) ^ (n - 1) = 3 * (x i / 3 ^ n) := by
    rw [zpow_sub₀ (by norm_num), zpow_one]; field_simp
  simp only [cellOf, round_eq, e]
  set t := x i / (3 : ℝ) ^ n
  have hj := Int.floor_le (t + 1 / 2)
  have hj' := Int.lt_floor_add_one (t + 1 / 2)
  have hk := Int.floor_le (3 * t + 1 / 2)
  have hk' := Int.lt_floor_add_one (3 * t + 1 / 2)
  have a1 : 3 * ⌊t + 1 / 2⌋ ≤ ⌊3 * t + 1 / 2⌋ + 1 := by
    have : (3 * ⌊t + 1 / 2⌋ : ℝ) < ⌊3 * t + 1 / 2⌋ + 1 + 1 := by linarith
    have : 3 * ⌊t + 1 / 2⌋ < ⌊3 * t + 1 / 2⌋ + 1 + 1 := by exact_mod_cast this
    omega
  have a2 : ⌊3 * t + 1 / 2⌋ + 1 ≤ 3 * ⌊t + 1 / 2⌋ + 2 := by
    have : (⌊3 * t + 1 / 2⌋ : ℝ) < 3 * ⌊t + 1 / 2⌋ + 2 := by linarith
    have : ⌊3 * t + 1 / 2⌋ < 3 * ⌊t + 1 / 2⌋ + 2 := by exact_mod_cast this
    omega
  omega

/-- The cell of `x` at scale `n - 1` lies in its cell at scale `n`. -/
theorem ivneg_cellOf_eq_of_succ {n : ℤ} {x y : Vec d} (h : cellOf (n - 1) y = cellOf (n - 1) x) :
    cellOf n y = cellOf n x := by
  rw [ivneg_cellOf_succ n y, ivneg_cellOf_succ n x, h]

private theorem ivneg_cell_integral (n : ℤ) (g : Vec d → ℂ) (x : Vec d) :
    ∫ y in ivneg_cell n x, g y =
      ∫ y, {y | cellOf n y = cellOf n x}.indicator g y ∂(volume.restrict (cube (0 : Vec d) 0)) :=
  (setIntegral_indicator ((gnsplit_measurable_cellOf n) (measurableSet_singleton _))).symm

/-- **`P_{n-1} P_n = P_n`** on `D`. -/
theorem ivneg_avg_avg {n : ℤ} (hn : n ≤ 0) (h : Vec d → ℂ) {x : Vec d}
    (hx : x ∈ cube (0 : Vec d) 0) : ivneg_avg (n - 1) (ivneg_avg n h) x = ivneg_avg n h x := by
  have hc : ∀ y ∈ ivneg_cell (n - 1) x, ivneg_avg n h y = ivneg_avg n h x := fun y hy ↦ by
    have := ivneg_cellOf_eq_of_succ hy.2
    simp only [ivneg_avg, ivneg_cell, this]
  rw [ivneg_avg, setIntegral_congr_fun (ivneg_measurableSet_cell _ _) hc, setIntegral_const,
    Measure.real, ivneg_volume_cell (by omega) hx, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

/-- **Self-adjointness**: `∫_D (P_n g) h = ∫_D g (P_n h)` for `g, h ∈ L¹(D)` with integrable
products (here `g, h ∈ L²(D)` suffice, as `D` has finite measure). -/
theorem ivneg_avg_pairing (n : ℤ) {g h : Vec d → ℂ}
    (hg : Integrable g (volume.restrict (cube (0 : Vec d) 0)))
    (hh : Integrable h (volume.restrict (cube (0 : Vec d) 0))) :
    ∫ x in cube (0 : Vec d) 0, ivneg_avg n g x * h x =
      ∫ x in cube (0 : Vec d) 0, g x * ivneg_avg n h x := by
  set μ := volume.restrict (cube (0 : Vec d) 0) with hμ
  set c : ℂ := (((((3 : ℝ) ^ n) ^ d)⁻¹ : ℝ) : ℂ) with hc
  have hS : MeasurableSet {p : Vec d × Vec d | cellOf n p.2 = cellOf n p.1} :=
    (measurableSet_eq_fun ((gnsplit_measurable_cellOf n).comp measurable_snd)
      ((gnsplit_measurable_cellOf n).comp measurable_fst))
  have hG : Integrable ({p : Vec d × Vec d | cellOf n p.2 = cellOf n p.1}.indicator
      fun p ↦ g p.1 * h p.2) (μ.prod μ) := (hg.mul_prod hh).indicator hS
  have hL : ∀ x, ivneg_avg n g x * h x =
      c * ∫ y, (if cellOf n y = cellOf n x then g y * h x else 0) ∂μ := fun x ↦ by
    rw [ivneg_avg, ivneg_cell_integral, Complex.real_smul, mul_assoc, ← integral_mul_const]
    congr 2
    funext y
    by_cases hy : cellOf n y = cellOf n x <;> simp [hy]
  have hR : ∀ x, g x * ivneg_avg n h x =
      c * ∫ y, (if cellOf n y = cellOf n x then g x * h y else 0) ∂μ := fun x ↦ by
    rw [ivneg_avg, ivneg_cell_integral, Complex.real_smul, mul_left_comm, ← integral_const_mul]
    congr 2
    funext y
    by_cases hy : cellOf n y = cellOf n x <;> simp [hy]
  simp_rw [hL, hR]
  rw [integral_const_mul, integral_const_mul]
  congr 1
  have := integral_integral_swap (f := fun x y ↦
    if cellOf n y = cellOf n x then g x * h y else 0) (μ := μ) (ν := μ) (by
      refine hG.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Function.uncurry])
  rw [this]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rfl

end IntermittentField
