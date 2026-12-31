module

public import IntermittentField.Frozen.Defs.cellOf
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.cube
import AnomalousScaling.Prelim.CountGeo.Paths
import IntermittentField.Inviscid.Negative.CellOps
public import AnomalousScaling.Prelim.Defs.Seminorms
import AnomalousScaling.TwoLevel.ChainB.Oscillation
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Inviscid.Cells.Diff
import Mathlib.MeasureTheory.Integral.Average

/-!
# Cell chains and the cover for translated increments

The open cubes selected by rounding are nested. At the coarsest scale a
cube enlarged by three about the selected lattice point contains the two
cells of an increment whose displacement is shorter than one mesh width.
-/

public section

open Homogenization AnomalousScaling MeasureTheory Filter Topology
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

private theorem incUpper_round_dist (n : ℤ) (x : Vec d) :
    ‖x - latticePt n (cellOf n x)‖ ≤ (3 : ℝ) ^ n / 2 := by
  have hn : (0 : ℝ) < (3 : ℝ) ^ n := zpow_pos (by norm_num) _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
  simp only [Pi.sub_apply, Real.norm_eq_abs, latticePt, Pi.smul_apply, smul_eq_mul, cellOf]
  have e : x i - (3 : ℝ) ^ n * (round (x i / (3 : ℝ) ^ n) : ℝ) =
      (3 : ℝ) ^ n * (x i / (3 : ℝ) ^ n - (round (x i / (3 : ℝ) ^ n) : ℝ)) := by
    rw [mul_sub, mul_div_cancel₀ _ hn.ne']
  rw [e, abs_mul, abs_of_pos hn]
  exact (mul_le_mul_of_nonneg_left (abs_sub_round _) hn.le).trans_eq (mul_one_div _ _)

/-- Adjacent scales of the rounded cell chain give nested open cubes. -/
theorem incUpper_child_subset (n : ℤ) (x : Vec d) :
    cube (latticePt (n - 1) (cellOf (n - 1) x)) (n - 1) ⊆
      cube (latticePt n (cellOf n x)) n := by
  have hs : (3 : ℝ) ^ n = 3 * (3 : ℝ) ^ (n - 1) := by
    rw [← zpow_one_add₀ (by norm_num : (3 : ℝ) ≠ 0)]
    congr 1
    omega
  have hpos : (0 : ℝ) < (3 : ℝ) ^ (n - 1) := by positivity
  have hcent : ‖latticePt (n - 1) (cellOf (n - 1) x) - latticePt n (cellOf n x)‖ ≤
      (3 : ℝ) ^ (n - 1) := by
    refine (pi_norm_le_iff_of_nonneg hpos.le).2 fun i ↦ ?_
    let z := cellOf (n - 1) x i
    have hz : cellOf n x i = (z + 1) / 3 := congrFun (ivneg_cellOf_succ n x) i
    have hzi : -1 ≤ z - 3 * ((z + 1) / 3) ∧ z - 3 * ((z + 1) / 3) ≤ 1 := by omega
    have hzR : |(z : ℝ) - 3 * (((z + 1) / 3 : ℤ) : ℝ)| ≤ 1 :=
      abs_le.2 ⟨by exact_mod_cast hzi.1, by exact_mod_cast hzi.2⟩
    simp only [Pi.sub_apply, Real.norm_eq_abs, latticePt, Pi.smul_apply, smul_eq_mul, hs, hz]
    rw [show (3 : ℝ) ^ (n - 1) * (z : ℝ) -
        3 * (3 : ℝ) ^ (n - 1) * (((z + 1) / 3 : ℤ) : ℝ) =
          (3 : ℝ) ^ (n - 1) * ((z : ℝ) - 3 * (((z + 1) / 3 : ℤ) : ℝ)) by ring,
      abs_mul, abs_of_pos hpos]
    exact mul_le_of_le_one_right hpos.le hzR
  intro y hy
  rw [mem_cube_iff_norm_sub_lt] at hy ⊢
  refine (norm_sub_le_norm_sub_add_norm_sub _ (latticePt (n - 1) (cellOf (n - 1) x)) _).trans_lt ?_
  rw [hs]
  linarith only [hy, hcent]

/-- At scale `n`, the cells selected by rounding `x` and `x + w` lie in the same
cube of scale `n + 1` centred at the lattice point selected by `x`. The latter
cube lies in the scale `-1` cube when `x` lies in the scale `-2` cube. -/
theorem incUpper_shift_cover {n : ℤ} (hn : n ≤ -4) {x w : Vec d}
    (hx : x ∈ cube (0 : Vec d) (-2)) (hw : ‖w‖ < (3 : ℝ) ^ n) :
    let c := latticePt n (cellOf n x)
    cube c n ⊆ cube c (n + 1) ∧
      cube (latticePt n (cellOf n (x + w))) n ⊆ cube c (n + 1) ∧
      cube c (n + 1) ⊆ cube 0 (-1) := by
  intro c
  have hs : (3 : ℝ) ^ (n + 1) = 3 * (3 : ℝ) ^ n := by rw [zpow_add_one₀ (by norm_num)]; ring
  have hpos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hxc : ‖x - c‖ ≤ (3 : ℝ) ^ n / 2 := incUpper_round_dist n x
  have hwc : ‖x + w - c‖ < (3 : ℝ) ^ n + (3 : ℝ) ^ n / 2 := by
    rw [add_comm x w, add_sub_assoc]
    exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le hw hxc)
  have hc' : ‖latticePt n (cellOf n (x + w)) - c‖ ≤ (3 : ℝ) ^ n := by
    let y := cellOf n (x + w)
    let z := cellOf n x
    have hbound : ‖latticePt n y - c‖ < 2 * (3 : ℝ) ^ n := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (x + w) _).trans_lt ?_
      have hh := incUpper_round_dist n (x + w)
      rw [norm_sub_rev] at hh
      linarith only [hh, hwc]
    refine (pi_norm_le_iff_of_nonneg hpos.le).2 fun i ↦ ?_
    have hi := (pi_norm_lt_iff (show 0 < 2 * (3 : ℝ) ^ n by positivity)).1 hbound i
    change ‖latticePt n y i - latticePt n z i‖ < _ at hi
    change ‖latticePt n y i - latticePt n z i‖ ≤ _
    simp only [latticePt, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, ← mul_sub,
      abs_mul, abs_of_pos hpos] at hi ⊢
    have hi' : |(y i : ℝ) - z i| < 2 :=
      (mul_lt_mul_iff_right₀ hpos).1 (by simpa only [mul_comm] using hi)
    have hInt : |y i - z i| < 2 := by exact_mod_cast hi'
    have hInt' : |y i - z i| ≤ 1 := by omega
    exact mul_le_of_le_one_right hpos.le (by exact_mod_cast hInt')
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    rw [mem_cube_iff_norm_sub_lt] at hy ⊢
    linarith only [hy, hs, hpos]
  · intro y hy
    rw [mem_cube_iff_norm_sub_lt] at hy ⊢
    refine (norm_sub_le_norm_sub_add_norm_sub _ (latticePt n (cellOf n (x + w))) _).trans_lt ?_
    linarith only [hy, hc', hs]
  · intro y hy
    rw [mem_cube_iff_norm_sub_lt, sub_zero] at hx ⊢
    rw [mem_cube_iff_norm_sub_lt] at hy
    have hpow : (3 : ℝ) ^ n ≤ (3 : ℝ) ^ (-4 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) hn
    have hc0 := norm_sub_le_norm_sub_add_norm_sub c x (0 : Vec d)
    rw [norm_sub_rev c x, sub_zero, sub_zero] at hc0
    have hy0 := norm_sub_le_norm_sub_add_norm_sub y c (0 : Vec d)
    rw [sub_zero, sub_zero] at hy0
    norm_num at hpow hx ⊢
    linarith only [hpow, hx, hc0, hy0, hxc, hy, hs]

/-- The mean of a continuous function on a cube differs from its mean on a containing cube of the next scale by at most
`√(3^d)` times the normalized `L²` oscillation on the larger cube. -/
theorem incUpper_mean_sub_le {u : Vec d → ℝ} (hu : Continuous u)
    {c c' : Vec d} {n : ℤ} (hsub : cube c n ⊆ cube c' (n + 1)) :
    |volumeAverage (cube c n) u - volumeAverage (cube c' (n + 1)) u| ≤
      Real.sqrt (3 ^ d) *
        normalizedL2On (cube c' (n + 1)) (fun x ↦ u x - volumeAverage (cube c' (n + 1)) u) := by
  let m := volumeAverage (cube c' (n + 1)) u
  have hm (a : Vec d) (k : ℤ) :
      MemLp u 2 (volume.restrict (cube a k)) :=
    (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).2 (integrableOn_cube (hu.pow 2))
  have hpos (a : Vec d) (k : ℤ) : 0 < (volume (cube a k)).toReal :=
    (TwoLevel.isBox_cube a k).volume_toReal_pos
  have : IsFiniteMeasure (volume.restrict (cube c' (n + 1))) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top _ _).ne
  have hratio : (volume (cube c' (n + 1))).toReal / (volume (cube c n)).toReal =
      (3 : ℝ) ^ d := by
    rw [TwoLevel.chain_volume_cube, TwoLevel.chain_volume_cube, ← div_pow,
      zpow_add_one₀ (by norm_num), mul_div_cancel_left₀ _ (by positivity)]
  exact (TwoLevel.chain_abs_average_sub_le (volume_cube_lt_top _ _).ne (hpos _ _) (hm _ _) m).trans
    (by
      have h := normalizedL2On_le_of_subset (f := fun x ↦ u x - m) hsub (hpos _ _) (hpos _ _)
        ((hm c' (n + 1)).sub (memLp_const m)).integrable_sq
      simpa only [hratio] using h)

/-- For a continuous function, the means over the nested lattice cubes of `x` at scales `n - i` converge to `u x`. -/
theorem incUpper_mean_tendsto {u : Vec d → ℝ} (hu : Continuous u) (n : ℤ) (x : Vec d) :
    Tendsto (fun i : ℕ ↦ volumeAverage (cube (latticePt (n - i) (cellOf (n - i) x)) (n - i)) u)
      atTop (𝓝 (u x)) := by
  have hpow : Tendsto (fun i : ℕ ↦ (3 : ℝ) ^ (n - i)) atTop (𝓝 0) := by
    simpa only [zpow_sub₀ (by norm_num : (3 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, ← inv_pow,
      mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (3 : ℝ)⁻¹)
        (by norm_num)).const_mul ((3 : ℝ) ^ n)
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδu⟩ := Metric.continuousAt_iff.1 (hu.continuousAt (x := x)) (ε / 2) (by positivity)
  filter_upwards [hpow.eventually_lt_const hδ] with i hi
  let k := n - (i : ℤ)
  let c := latticePt k (cellOf k x)
  let Q := cube c k
  have : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.2 (volume_cube_lt_top _ _).ne
  have : NeZero (volume.restrict Q) := ⟨fun h ↦ (volume_cube_pos c k).ne' (by
    simpa [Q, Measure.restrict_apply_univ] using congrArg (fun μ : Measure (Vec d) ↦
      μ Set.univ) h)⟩
  have havg (f : Vec d → ℝ) : volumeAverage Q f = ⨍ y, f y ∂(volume.restrict Q) := by
    rw [volumeAverage, average_eq, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]
  have hsub : volumeAverage Q (fun y ↦ u y - u x) = volumeAverage Q u - u x := by
    simp only [havg]
    exact (average_sub (integrableOn_cube hu) (integrable_const (u x))).trans
      (congrArg (fun t ↦ _ - t) (average_const (volume.restrict Q) (u x)))
  rw [Real.dist_eq, ← hsub]
  refine (ivcells_abs_volumeAverage_le (TwoLevel.isBox_cube c k).isBounded
    (by positivity : 0 ≤ ε / 2) fun y hy ↦ ?_).trans_lt (by linarith)
  have hyc := mem_cube_iff_norm_sub_lt.1 hy
  have hxc := incUpper_round_dist k x
  have hxy := norm_sub_le_norm_sub_add_norm_sub y c x
  rw [norm_sub_rev c x] at hxy
  have hyx : dist y x < δ := by rw [dist_eq_norm]; dsimp only [k] at hyc hxc; linarith only [hi, hyc, hxc, hxy]
  exact (Real.dist_eq (u y) (u x) ▸ hδu hyx).le

/-- The two rounded chains and the common enlarged cube bound a shifted increment by local oscillations. -/
theorem incUpper_increment_le_oscillations {u : Vec d → ℝ} (hu : Continuous u)
    {n : ℤ} (hn : n ≤ -4) {x w : Vec d} (hx : x ∈ cube (0 : Vec d) (-2))
    (hw : ‖w‖ < (3 : ℝ) ^ n) :
    let O (a : Vec d) (k : ℤ) := ENNReal.ofReal
      (normalizedL2On (cube a k) (fun y ↦ u y - volumeAverage (cube a k) u))
    let c (k : ℤ) (y : Vec d) := latticePt k (cellOf k y)
    ENNReal.ofReal |u (x + w) - u x| ≤ ENNReal.ofReal (Real.sqrt (3 ^ d)) *
      ((∑' i : ℕ, O (c (n - i) x) (n - i)) +
        (∑' i : ℕ, O (c (n - i) (x + w)) (n - i)) + 2 * O (c n x) (n + 1)) := by
  intro O c
  let Q (a : ℤ) (y : Vec d) := cube (c a y) a
  let m (i : ℕ) (y : Vec d) := volumeAverage (Q (n - i) y) u
  let K := ENNReal.ofReal (Real.sqrt (3 ^ d))
  have hchain (y : Vec d) :
      ENNReal.ofReal |u y - m 0 y| ≤ K * ∑' i : ℕ, O (c (n - i) y) (n - i) := by
    have hlim := (ENNReal.continuous_ofReal.comp (continuous_id.sub (continuous_const (y := m 0 y))).abs)
      |>.continuousAt |>.tendsto.comp (incUpper_mean_tendsto hu n y)
    refine le_of_tendsto hlim (Eventually.of_forall fun j ↦ ?_)
    change ENNReal.ofReal |m j y - m 0 y| ≤ _
    have htel := dist_le_range_sum_dist (fun i ↦ m i y) j
    simp only [Real.dist_eq] at htel
    rw [abs_sub_comm] at htel
    refine (ENNReal.ofReal_le_ofReal htel).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _), ← ENNReal.tsum_mul_left]
    refine (Finset.sum_le_sum (fun i _ ↦ ?_)).trans (ENNReal.sum_le_tsum _)
    have hscale : n - (↑(i + 1) : ℤ) + 1 = n - (i : ℤ) := by omega
    have hsub := incUpper_child_subset (n - i) y
    rw [show n - (i : ℤ) - 1 = n - (↑(i + 1) : ℤ) by omega] at hsub
    have hstep := incUpper_mean_sub_le hu (n := n - (↑(i + 1) : ℤ))
      (show Q (n - (↑(i + 1) : ℤ)) y ⊆ cube (c (n - i) y) (n - (↑(i + 1) : ℤ) + 1) by
        rw [hscale]; exact hsub)
    rw [hscale] at hstep
    rw [abs_sub_comm, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hstep
  obtain ⟨hleft, hright, -⟩ := incUpper_shift_cover hn hx hw
  let b := volumeAverage (cube (c n x) (n + 1)) u
  have hmid : ENNReal.ofReal |m 0 x - m 0 (x + w)| ≤ K * (2 * O (c n x) (n + 1)) := by
    have hL := incUpper_mean_sub_le hu hleft
    have hR := incUpper_mean_sub_le hu hright
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have htri := abs_sub_le (m 0 x) b (m 0 (x + w))
    rw [abs_sub_comm b] at htri
    exact htri.trans (by simpa only [m, Nat.cast_zero, sub_zero, Q, c, b] using
      (show |volumeAverage (cube (latticePt n (cellOf n x)) n) u - b| +
        |volumeAverage (cube (latticePt n (cellOf n (x + w))) n) u - b| ≤ _ by
          linarith only [hL, hR]))
  have htri : |u (x + w) - u x| ≤
      |u x - m 0 x| + |u (x + w) - m 0 (x + w)| + |m 0 x - m 0 (x + w)| := by
    have h1 := abs_sub_le (u x) (m 0 x) (u (x + w))
    have h2 := abs_sub_le (m 0 x) (m 0 (x + w)) (u (x + w))
    rw [abs_sub_comm (u x) (u (x + w)), abs_sub_comm (m 0 (x + w)) (u (x + w))] at *
    linarith only [h1, h2]
  refine (ENNReal.ofReal_le_ofReal htri).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (abs_nonneg _), ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
    mul_add, mul_add]
  exact add_le_add (add_le_add (hchain _) (hchain _)) hmid

end IntermittentField
