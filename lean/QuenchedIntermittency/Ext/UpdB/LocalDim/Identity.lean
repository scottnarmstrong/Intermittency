module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import QuenchedIntermittency.Ext.UpdB.LocalDim.Orders
public import QuenchedIntermittency.Frozen.Defs.lowerOscillationOrder
import IntermittentField.Inviscid.Cells.Diff

/-! # The dimension identities at a point (Theorem 3.17, Steps 3 and 4)

The two ball inequalities give the local dimensions from the orders of the oscillation, and a Hölder
bound of order `α` gives the order `α` (`sections/11-large.tex:55-57`).
-/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Section4.Support IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Step 3 (`11-large.tex:55`): the two ball inequalities at a point give the identities (e.l.identity). -/
theorem qidim_dim_eq_order {m : Measure (Vec d)} {O : ℝ → ℝ} {x : Vec d} {β C : ℝ}
    (hO : ∀ r, 0 ≤ O r)
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      m (Metric.ball x r) ≤ ENNReal.ofReal
        (C * (((⌈Real.logb 3 r⁻¹⌉ : ℤ) : ℝ) + 3) ^ 24 * r ^ β * O (6 * r) ^ 2) ∧
      ENNReal.ofReal (O r ^ 2) ≤ ENNReal.ofReal
        (C * (((⌈Real.logb 3 r⁻¹⌉ : ℤ) : ℝ) + 3) ^ 12 * r ^ (-β)) * m (Metric.ball x (5 * r))) :
    MatrixChaos.lowerLocalDim m x = (β : EReal) + 2 * liminf
        (fun r : ℝ ↦ ENNReal.log (ENNReal.ofReal (O r)) / (Real.log r : EReal)) (𝓝[>] 0) ∧
      MatrixChaos.upperLocalDim m x = (β : EReal) + 2 * limsup
        (fun r : ℝ ↦ ENNReal.log (ENNReal.ofReal (O r)) / (Real.log r : EReal)) (𝓝[>] 0) := by
  have H₁ : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), m (Metric.ball x r) ^ (1 : ℝ) ≤
      ENNReal.ofReal (r ^ (β - ε)) * ENNReal.ofReal (O (6 * r)) ^ (2 : ℝ) := by
    intro ε hε
    filter_upwards [h, qidim_polylog_le C 24 hε, self_mem_nhdsWithin] with r hr hp (hr₀ : 0 < r)
    rw [ENNReal.rpow_one, ENNReal.rpow_two, ← ENNReal.ofReal_pow (hO _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr₀.le _)]
    refine hr.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
    rw [sub_eq_neg_add, Real.rpow_add hr₀]
    exact mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hr₀.le _)
  have H₂ : ∀ ε : ℝ, 0 < ε → ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal (O r) ^ (2 : ℝ) ≤
      ENNReal.ofReal (r ^ (-β - ε)) * m (Metric.ball x (5 * r)) ^ (1 : ℝ) := by
    intro ε hε
    filter_upwards [h, qidim_polylog_le C 12 hε, self_mem_nhdsWithin] with r hr hp (hr₀ : 0 < r)
    rw [ENNReal.rpow_one, ENNReal.rpow_two, ← ENNReal.ofReal_pow (hO _)]
    refine hr.2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    rw [sub_eq_neg_add, Real.rpow_add hr₀]
    exact mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hr₀.le _)
  constructor <;> refine qidim_eq_add_two_mul (fun q hq ↦ ?_) (fun q hq ↦ ?_)
  · have := qidim_lowerOrder_le (f := fun r ↦ m (Metric.ball x r)) (by norm_num) one_pos two_pos H₁ hq
    rw [div_one] at this
    exact this
  · have := qidim_lowerOrder_le (g := fun r ↦ m (Metric.ball x r)) (by norm_num) two_pos one_pos H₂ hq
    rwa [one_mul, neg_add_eq_sub] at this
  · have := qidim_upperOrder_le (f := fun r ↦ m (Metric.ball x r)) (by norm_num) one_pos two_pos H₁ hq
    rw [div_one] at this
    exact this
  · have := qidim_upperOrder_le (g := fun r ↦ m (Metric.ball x r)) (by norm_num) two_pos one_pos H₂ hq
    rwa [one_mul, neg_add_eq_sub] at this

/-- The normalized oscillation on a ball is at most twice a bound of the increments from its centre. -/
private theorem qidim_oscillation_le_of_bound {u : Vec d → ℝ} (hu : Continuous u) {x : Vec d}
    {r B : ℝ} (hr : 0 < r) (hB : ∀ z ∈ Metric.ball x r, |u z - u x| ≤ B) :
    normalizedL2On (Metric.ball x r) (fun z ↦ u z - volumeAverage (Metric.ball x r) u) ≤ 2 * B := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x (Metric.mem_ball_self hr))
  have hV : (volume (Metric.ball x r)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (Metric.measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne).ne'
  have havg : volumeAverage (Metric.ball x r) (fun z ↦ u z - u x) =
      volumeAverage (Metric.ball x r) u - u x := by
    unfold volumeAverage
    rw [integral_sub ((hu.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
      Metric.ball_subset_closedBall) (integrableOn_const (C := u x) measure_ball_lt_top.ne
      enorm_ne_top), setIntegral_const, smul_eq_mul, mul_sub, measureReal_def,
      inv_mul_cancel_left₀ hV]
  have h₁ := ivcells_abs_volumeAverage_le Metric.isBounded_ball hB0 hB
  rw [havg] at h₁
  refine Real.sqrt_le_iff.2 ⟨by positivity, (le_abs_self _).trans
    (ivcells_abs_volumeAverage_le Metric.isBounded_ball (by positivity) fun z hz ↦ ?_)⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  refine sq_le_sq' ?_ ?_ <;> linarith only [abs_le.1 (hB z hz), abs_le.1 h₁]

/-- Step 4 (`11-large.tex:57`): a Hölder bound of order `α` near a point gives lower order at least `α` there. -/
theorem qidim_le_order_of_holder {u : Vec d → ℝ} (hu : Continuous u) {x : Vec d} {S : Set (Vec d)}
    (hS : S ∈ 𝓝 x) {K α : ℝ} (hα : 0 < α)
    (hH : ∀ z ∈ S, |u z - u x| ≤ K * ‖z - x‖ ^ α) :
    (α : EReal) ≤ liminf (fun r : ℝ ↦ ENNReal.log (ENNReal.ofReal (normalizedL2On (Metric.ball x r)
      fun z ↦ u z - volumeAverage (Metric.ball x r) u)) / (Real.log r : EReal)) (𝓝[>] 0) := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun q hq ↦ ?_
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT hρ, Ioo_mem_nhdsGT (zero_lt_one (α := ℝ)),
    qidim_const_mul_rpow_le (C := 2 * |K|) (sub_pos.2 (EReal.coe_lt_coe_iff.1 hq))] with r hr hr₁ hs
  rw [qidim_le_logQuot_iff hr₁.1 hr₁.2]
  refine ENNReal.ofReal_le_ofReal ((qidim_oscillation_le_of_bound hu hr.1
    (B := |K| * r ^ α) fun z hz ↦ ?_).trans ?_)
  · refine (hH z (hball (Metric.ball_subset_ball hr.2.le hz))).trans
      (mul_le_mul (le_abs_self K) (Real.rpow_le_rpow (norm_nonneg _) ?_ hα.le) (by positivity)
        (abs_nonneg K))
    exact (mem_ball_iff_norm.1 hz).le
  · have e : r ^ α = r ^ (α - q) * r ^ q := by rw [← Real.rpow_add hr.1, sub_add_cancel]
    rw [e, ← mul_assoc, ← mul_assoc]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hr.1.le _) hs

end

end QuenchedIntermittency
