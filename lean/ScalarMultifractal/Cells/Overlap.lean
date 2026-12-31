module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths

/-! # The overlap of the enlarged cells of a grid

The cubes `y + □_{s+k}` centred at the points `y` of a translate of `3^s ℤ^d` cover every point at most `3^{kd}`
times, so their masses add up to at most `3^{kd}` times the mass of a set which contains them. -/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace ScalarMultifractal.Cells

variable {d : ℕ}

/-- A cube `y + □_{s+k}` contains `x` for at most `3^{kd}` points `y` of a translate of `3^s ℤ^d`. -/
theorem card_filter_mem_cube_le (c x : Vec d) (s : ℤ) (k : ℕ) (T : Finset (Fin d → ℤ))
    [DecidablePred fun y : Fin d → ℤ ↦ x ∈ cube (c + latticePt s y) (s + k)] :
    (T.filter fun y ↦ x ∈ cube (c + latticePt s y) (s + k)).card ≤ (3 ^ k) ^ d := by
  have hs : (0 : ℝ) < 3 ^ s := by positivity
  let a (i : Fin d) : ℤ := ⌊(x i - c i) / 3 ^ s - 3 ^ k / 2⌋
  have h : (T.filter fun y ↦ x ∈ cube (c + latticePt s y) (s + k)) ⊆
      Fintype.piFinset fun i ↦ Finset.Icc (a i + 1) (a i + 3 ^ k) := by
    intro y hy
    have hy := (Finset.mem_filter.1 hy).2
    rw [mem_cube_iff_norm_sub_lt, zpow_add₀ three_ne_zero, zpow_natCast] at hy
    refine Fintype.mem_piFinset.2 fun i ↦ ?_
    have h1 := (norm_le_pi_norm (x - (c + latticePt s y)) i).trans_lt hy
    have h2 : (x - (c + latticePt s y)) i = 3 ^ s * ((x i - c i) / 3 ^ s - y i) := by
      simp only [latticePt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [h2, Real.norm_eq_abs, abs_mul, abs_of_pos hs, mul_div_assoc] at h1
    have h4 := abs_lt.1 (lt_of_mul_lt_mul_left h1 hs.le)
    have h5 := Int.floor_le ((x i - c i) / 3 ^ s - 3 ^ k / 2)
    have h6 := Int.lt_floor_add_one ((x i - c i) / 3 ^ s - 3 ^ k / 2)
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩
    · have : ((a i : ℤ) : ℝ) < y i := by simp only [a]; linarith
      exact Int.add_one_le_of_lt (by exact_mod_cast this)
    · have : (y i : ℝ) < ((a i + 3 ^ k + 1 : ℤ) : ℝ) := by push_cast; simp only [a]; linarith
      exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
  refine (Finset.card_le_card h).trans_eq ?_
  have h3 : ((3 : ℤ) ^ k).toNat = 3 ^ k := by exact_mod_cast Int.toNat_natCast (3 ^ k)
  rw [Fintype.card_piFinset]
  simp [h3]

/-- The cubes `y + □_{s+k}` contained in `U` have total mass at most `3^{kd} μ(U)`. -/
theorem sum_measure_cube_le (μ : Measure (Vec d)) (c : Vec d) (s : ℤ) (k : ℕ) (T : Finset (Fin d → ℤ))
    {U : Set (Vec d)} (hU : MeasurableSet U) (hT : ∀ y ∈ T, cube (c + latticePt s y) (s + k) ⊆ U) :
    ∑ y ∈ T, μ (cube (c + latticePt s y) (s + k)) ≤ (3 ^ k) ^ d * μ U := by
  classical
  have h (y : Fin d → ℤ) : μ (cube (c + latticePt s y) (s + k)) =
      ∫⁻ x, (cube (c + latticePt s y) (s + k)).indicator 1 x ∂μ :=
    (lintegral_indicator_one (measurableSet_cube _ _)).symm
  simp_rw [h]
  rw [← lintegral_finsetSum _ fun y _ ↦ measurable_one.indicator (measurableSet_cube _ _),
    ← lintegral_indicator_one hU, ← lintegral_const_mul _ (measurable_one.indicator hU)]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ U
  · have h1 := card_filter_mem_cube_le c x s k T
    simp only [Set.indicator_apply, Pi.one_apply, hx, ite_true, mul_one, Finset.sum_boole]
    exact_mod_cast h1
  · refine (Finset.sum_eq_zero fun y hy ↦ ?_).trans_le zero_le
    exact Set.indicator_of_notMem (fun h ↦ hx (hT y hy h)) _

end ScalarMultifractal.Cells
