module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Defs.Seminorms
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Exponents.Oscillation.Limit.Meas
import IntermittentField.Inviscid.Cells.Diff
import QuenchedIntermittency.Ext.UpdB.LocalDim.Cells
import QuenchedIntermittency.Ext.UpdB.LocalDim.Orders
import ScalarMultifractal.Cells.Cover

/-!
# The pointwise and the mean-square exponents

Source: `sections/08-points.tex:7-13` (proof of Theorem 3.9). If the oscillation of a continuous function in
the cubes `9I` is at most a power of `m` times its mean-square deviation on `27I`, then the logarithmic orders
of the oscillation and of the mean-square deviation on the balls about a point of `D` agree.
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Section4.Support
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Points

variable {d : ℕ}

/-- The mean-square deviation on a ball is at most the oscillation. -/
private theorem deviation_le_ediam {u : Vec d → ℝ} (hu : Continuous u) {x : Vec d} {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (normalizedL2On (Metric.ball x r) fun y ↦ u y - volumeAverage (Metric.ball x r) u) ≤
      Metric.ediam (u '' Metric.ball x r) := by
  have hb : Bornology.IsBounded (u '' Metric.ball x r) :=
    ((isCompact_closedBall x r).image hu).isBounded.subset (Set.image_mono Metric.ball_subset_closedBall)
  have hm := exosc_memLp_of_continuous measurableSet_ball Metric.isBounded_ball hu (U := Metric.ball x r)
  rw [← ENNReal.ofReal_toReal hb.ediam_ne_top]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.2 ⟨ENNReal.toReal_nonneg, (compare_average_sq_sub_le
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne).ne'
    measure_ball_lt_top.ne hm (u x)).trans ((le_abs_self _).trans
    (ivcells_abs_volumeAverage_le Metric.isBounded_ball (by positivity) fun z hz ↦ ?_))⟩)
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, ← Real.dist_eq]
  exact pow_le_pow_left₀ dist_nonneg (Metric.dist_le_diam_of_mem hb ⟨z, hz, rfl⟩ ⟨x, Metric.mem_ball_self hr, rfl⟩) 2

/-- The oscillation on a small ball is at most a power of the depth times the deviation on `B(x, 14 r)`. -/
private theorem eventually_ediam_le {u : Vec d → ℝ} (hu : Continuous u) {C : ℝ}
    (H : ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 → ∀ᶠ m : ℕ in atTop, ∀ y : Fin d → ℤ,
      latticePt (-(m : ℤ)) y ∈ K →
        Metric.ediam (u '' cube (latticePt (-(m : ℤ)) y) (2 - (m : ℤ))) ≤ ENNReal.ofReal ((m : ℝ) ^ C *
          normalizedL2On (cube (latticePt (-(m : ℤ)) y) (3 - (m : ℤ)))
            fun x ↦ u x - volumeAverage (cube (latticePt (-(m : ℤ)) y) (3 - (m : ℤ))) u))
    {x : Vec d} (hx : x ∈ cube 0 0) : ∀ᶠ r in 𝓝[>] (0 : ℝ), Metric.ediam (u '' Metric.ball x r) ≤
      ENNReal.ofReal (4 ^ d * (((⌈Real.logb 3 r⁻¹⌉ : ℤ) : ℝ) + 3) ^ ⌈C⌉₊ *
        normalizedL2On (Metric.ball x (14 * r)) fun y ↦ u y - volumeAverage (Metric.ball x (14 * r)) u) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ((cube_isDomain (0 : Vec d) 0).1.mem_nhds hx)
  have hL : Tendsto (fun r : ℝ ↦ Real.logb 3 r⁻¹) (𝓝[>] 0) atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_inv_nhdsGT_zero
  filter_upwards [(tendsto_nat_ceil_atTop.comp hL).eventually (H _ (isCompact_closedBall x ρ) hball),
    hL.eventually_ge_atTop 1, Ioo_mem_nhdsGT hρ] with r hr hL1 hr0
  change ∀ y : Fin d → ℤ, _ at hr
  simp only [Function.comp_apply] at hr
  have hjc : ((⌈Real.logb 3 r⁻¹⌉ : ℤ) : ℝ) = (⌈Real.logb 3 r⁻¹⌉₊ : ℕ) := by
    rw [natCast_ceil_eq_intCast_ceil (by linarith)]
  have hj₁ := Nat.le_ceil (Real.logb 3 r⁻¹)
  have hj₂ := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 3 r⁻¹ by linarith)
  rw [hjc]
  have hre : r = (3 : ℝ) ^ (-Real.logb 3 r⁻¹) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.2 hr0.1), inv_inv]
  set m := ⌈Real.logb 3 r⁻¹⌉₊
  have hm1 : (1 : ℝ) ≤ m := hL1.trans hj₁
  set δ : ℝ := (3 : ℝ) ^ (-(m : ℤ)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδe : δ = (3 : ℝ) ^ (-(m : ℝ)) := by rw [hδ, ← Real.rpow_intCast]; push_cast; rfl
  have hr1 : δ ≤ r := by
    rw [hδe, hre]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hr2 : r < 3 * δ := by
    have e : 3 * δ = (3 : ℝ) ^ (1 + -(m : ℝ)) := by rw [Real.rpow_add (by norm_num), Real.rpow_one, hδe]
    rw [e, hre]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h9 : (3 : ℝ) ^ (2 - (m : ℤ)) = 9 * δ := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]; norm_num [hδ]
  have h27 : (3 : ℝ) ^ (3 - (m : ℤ)) = 27 * δ := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num)]; norm_num [hδ]
  have hc := Cells.mem_closure_cube_cellOf (-(m : ℤ)) x
  rw [Dimension.closure_cube_eq, Metric.mem_closedBall, ← hδ] at hc
  set c := latticePt (-(m : ℤ)) (cellOf (-(m : ℤ)) x)
  have h := hr (cellOf (-(m : ℤ)) x) (Metric.mem_closedBall.2 (by rw [dist_comm]; linarith [hr0.2]))
  rw [Dimension.cube_eq_ball, Dimension.cube_eq_ball, h9, h27] at h
  have hsub : Metric.ball c (27 * δ / 2) ⊆ Metric.ball x (14 * r) :=
    Metric.ball_subset_ball' (by rw [dist_comm]; linarith)
  have hosc := qidim_ball_oscillation_mono hu (by linarith [hr0.1] : 0 < 14 * r) (by positivity : 0 < 27 * δ / 2) hsub
  refine (Metric.ediam_mono (Set.image_mono (Metric.ball_subset_ball' (by linarith)))).trans
    (h.trans (ENNReal.ofReal_le_ofReal ?_))
  have hpow : (m : ℝ) ^ C ≤ ((m : ℝ) + 3) ^ ⌈C⌉₊ := by
    rw [← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le hm1 (Nat.le_ceil C)).trans
      (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))
  have hrat : (14 * r / (27 * δ / 2)) ^ d ≤ (4 ^ d) ^ 2 := by
    refine (pow_le_pow_left₀ (div_nonneg (by linarith [hr0.1]) (by positivity)) ((div_le_iff₀ (by positivity)).2 (by linarith : _ ≤ 4 * (27 * δ / 2))) d).trans ?_
    exact le_self_pow₀ (one_le_pow₀ (by norm_num)) two_ne_zero
  have hdev := abs_le_of_sq_le_sq (hosc.trans ((mul_le_mul_of_nonneg_right hrat (sq_nonneg _)).trans_eq
    (mul_pow _ _ 2).symm)) (mul_nonneg (by positivity) (normalizedL2On_nonneg _ _))
  rw [mul_comm ((4 : ℝ) ^ d), mul_assoc]
  exact mul_le_mul hpow ((le_abs_self _).trans hdev) (normalizedL2On_nonneg _ _) (by positivity)

/-- Two extended reals such that every real below one is at most the other are equal. -/
private theorem eq_of_forall_coe_lt {a b : EReal} (h₁ : ∀ q : ℝ, (q : EReal) < a → (q : EReal) ≤ b)
    (h₂ : ∀ q : ℝ, (q : EReal) < b → (q : EReal) ≤ a) : a = b :=
  le_antisymm (EReal.ge_of_forall_gt_iff_ge.1 h₁) (EReal.ge_of_forall_gt_iff_ge.1 h₂)

/-- **The squeeze** `δ(B(x,r)) ≤ osc_{B(x,r)} u ≤ C m^C δ(B(x, 14 r))` gives the equality of the lower and
of the upper orders, in `[-∞, ∞]`. -/
theorem osc_order_eq {u : Vec d → ℝ} (hu : Continuous u) {C : ℝ}
    (H : ∀ K : Set (Vec d), IsCompact K → K ⊆ cube 0 0 → ∀ᶠ m : ℕ in atTop, ∀ y : Fin d → ℤ,
      latticePt (-(m : ℤ)) y ∈ K →
        Metric.ediam (u '' cube (latticePt (-(m : ℤ)) y) (2 - (m : ℤ))) ≤ ENNReal.ofReal ((m : ℝ) ^ C *
          normalizedL2On (cube (latticePt (-(m : ℤ)) y) (3 - (m : ℤ)))
            fun x ↦ u x - volumeAverage (cube (latticePt (-(m : ℤ)) y) (3 - (m : ℤ))) u))
    {x : Vec d} (hx : x ∈ cube 0 0) :
    let f : ℝ → EReal := fun r ↦ ENNReal.log (Metric.ediam (u '' Metric.ball x r)) / (Real.log r : EReal)
    let g : ℝ → EReal := fun r ↦ ENNReal.log (ENNReal.ofReal (normalizedL2On (Metric.ball x r)
      fun y ↦ u y - volumeAverage (Metric.ball x r) u)) / (Real.log r : EReal)
    liminf f (𝓝[>] 0) = liminf g (𝓝[>] 0) ∧ limsup f (𝓝[>] 0) = limsup g (𝓝[>] 0) := by
  have H₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), Metric.ediam (u '' Metric.ball x r) ^ (1 : ℝ) ≤
      ENNReal.ofReal (r ^ (0 - ε)) * ENNReal.ofReal (normalizedL2On (Metric.ball x (14 * r))
        fun y ↦ u y - volumeAverage (Metric.ball x (14 * r)) u) ^ (1 : ℝ) := by
    intro ε hε
    filter_upwards [eventually_ediam_le hu H hx, qidim_polylog_le (4 ^ d) ⌈C⌉₊ hε, self_mem_nhdsWithin]
      with r hr hp (hr0 : 0 < r)
    rw [ENNReal.rpow_one, ENNReal.rpow_one, zero_sub, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _)]
    exact hr.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hp (normalizedL2On_nonneg _ _)))
  have H₂ : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal (normalizedL2On (Metric.ball x r)
      fun y ↦ u y - volumeAverage (Metric.ball x r) u) ^ (1 : ℝ) ≤
        ENNReal.ofReal (r ^ (0 - ε)) * Metric.ediam (u '' Metric.ball x (1 * r)) ^ (1 : ℝ) := by
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with r hr
    rw [ENNReal.rpow_one, ENNReal.rpow_one, one_mul]
    refine (deviation_le_ediam hu hr.1).trans (le_mul_of_one_le_left zero_le ?_)
    rw [ENNReal.one_le_ofReal]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr.1 hr.2.le (by linarith)
  constructor <;> refine eq_of_forall_coe_lt (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · simpa using qidim_lowerOrder_le one_pos one_pos one_pos H₂ hq
  · simpa using qidim_lowerOrder_le (by norm_num) one_pos one_pos H₁ hq
  · simpa using qidim_upperOrder_le one_pos one_pos one_pos H₂ hq
  · simpa using qidim_upperOrder_le (by norm_num) one_pos one_pos H₁ hq

end ScalarMultifractal.Points
