module

public import SpontaneousStochasticity.PathModulus.Grid
public import Algsuperdiff.Section5.Support.VecGauge

/-! # Interpolation between time-grid observations -/

public section

namespace SpontaneousStochasticity.PathModulus

open Algsuperdiff.Section5.Support Homogenization Homogenization.Book.Ch02 MarkovProcess Set
open scoped NNReal

/-- Two observation times separated by at most one step fit in one two-step window. -/
theorem modulusGridGood_vecNorm_le {d : ℕ} {w : ContinuousPath (Vec d)}
    {T h : ℝ≥0} (hh : 0 < h) {r : ℝ} (hw : w ∈ modulusGridGood T h r)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ T) (hgap : (t : ℝ) - (s : ℝ) ≤ (h : ℝ)) :
    vecNorm (w t - w s) ≤ 2 * Real.sqrt d * r := by
  let i : Fin (⌊(T : ℝ) / (h : ℝ)⌋₊ + 1) :=
    ⟨⌊(s : ℝ) / (h : ℝ)⌋₊,
      Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
        (NNReal.coe_le_coe.mpr (hst.trans ht)) h.2))⟩
  let a := (i.val : ℝ≥0) * h
  have hh' : 0 < (h : ℝ) := NNReal.coe_pos.mpr hh
  have hlo : (a : ℝ) ≤ s :=
    (le_div_iff₀ hh').mp (Nat.floor_le (div_nonneg s.2 h.2))
  have hhi : (s : ℝ) < (a : ℝ) + h := by
    have := (div_lt_iff₀ hh').mp (Nat.lt_floor_add_one (a := (s : ℝ) / (h : ℝ)))
    change (s : ℝ) < ((i.val : ℝ) + 1) * (h : ℝ) at this
    rw [add_mul, one_mul] at this
    exact this
  have hupper : (t : ℝ) ≤ (a : ℝ) + (2 * h : ℝ≥0) := by
    change (t : ℝ) ≤ (a : ℝ) + 2 * (h : ℝ)
    linarith only [hgap, hhi]
  have hw' : ∀ u : ℝ≥0, a ≤ u → u ≤ a + 2 * h → dist (w u) (w a) ≤ r := by
    intro u hau hupper'
    apply le_of_not_gt
    intro hlt
    apply hw i
    refine ⟨u - a, tsub_le_iff_right.mpr (by rw [add_comm]; exact hupper'), ?_⟩
    rw [ContinuousPath.shift_apply, ContinuousPath.shift_apply, add_zero, add_comm a,
      tsub_add_cancel_of_le hau]
    exact hlt
  have hlo' : a ≤ s := NNReal.coe_le_coe.mp hlo
  have hupper' : t ≤ a + 2 * h := NNReal.coe_le_coe.mp hupper
  have hb : ‖w t - w s‖ ≤ 2 * r := by
    rw [← dist_eq_norm]
    have htri := dist_triangle (w t) (w a) (w s)
    rw [dist_comm (w a)] at htri
    linarith only [htri, hw' t (hlo'.trans hst) hupper', hw' s hlo' (hst.trans hupper')]
  exact (vecNorm_le_sqrt_dim_mul_norm _).trans
    ((mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)).trans_eq (by ring))

end SpontaneousStochasticity.PathModulus
