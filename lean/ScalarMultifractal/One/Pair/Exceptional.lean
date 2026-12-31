module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import ScalarMultifractal.One.Pair.Partition
import AnomalousScaling.Prelim.Defs.Seminorms
import MatrixChaos.Common.Dimension.Local
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # The exceptional cells carry no mass (Section 14.1, Step 2f)

Source: `sections/14b-one.tex:130`. If the expected number of the exceptional cells of the scale
`-2 - kH` is at most `C 3^{dkH} e^{-k}` and the lower local dimension of the random measure is larger
than `α = d - 1 / (2H log 3)` almost everywhere, then almost every point lies in finitely many
exceptional cells: a cell of small mass has mass at most `3^{-kHα}`, and the sum of these masses over the
exceptional cells has a finite expectation. -/

public section

open MeasureTheory Filter Topology Set Homogenization AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.One.Pair

variable {d : ℕ}

/-- At a point of large lower local dimension the cells have small mass. -/
private theorem eventually_measure_halfCell_le {τ : Measure (Vec d)} {x : Vec d} {α : ℝ}
    (h : (α : EReal) < lowerLocalDim τ x) {H : ℕ} (hH : 0 < H) :
    ∀ᶠ k : ℕ in atTop, τ (halfCell (-2 - ((k * H : ℕ) : ℤ)) (cellOf (-2 - ((k * H : ℕ) : ℤ)) x)) ≤
      ENNReal.ofReal (((3 : ℝ) ^ (k * H))⁻¹ ^ α) := by
  have hlim : Tendsto (fun k : ℕ ↦ ((3 : ℝ) ^ (k * H))⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).comp
        (tendsto_id.atTop_mul_const' hH)), .of_forall fun k ↦ ?_⟩
    exact inv_pos.2 (by positivity)
  filter_upwards [hlim.eventually (eventually_ballMass_le_rpow h)] with k hk
  refine (measure_mono ((halfCell_subset_closedBall _ x).trans fun y hy ↦ ?_)).trans
    (hk.trans_eq (ENNReal.ofReal_rpow_of_pos (by positivity)))
  refine (Metric.mem_closedBall.1 hy).trans_lt ?_
  have h3 : (0 : ℝ) < ((3 : ℝ) ^ (k * H))⁻¹ := by positivity
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_neg, div_eq_mul_inv]
  calc _ < 1 * ((3 : ℝ) ^ (k * H))⁻¹ := mul_lt_mul_of_pos_right (by norm_num) h3
    _ = _ := one_mul _

/-- **The exceptional cells carry no mass.** -/
theorem ae_eventually_notMem_exceptional {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : Ω → Measure (Vec d)} {H : ℕ} (hH : 0 < H)
    (hdim : ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω, (((d : ℝ) - 1 / (2 * H * Real.log 3) : ℝ) : EReal) <
      lowerLocalDim (τ ω) x)
    {U : Set (Vec d)} (I : ℕ → Finset (Fin d → ℤ))
    (hI : ∀ k, ∀ x ∈ U, cellOf (-2 - ((k * H : ℕ) : ℤ)) x ∈ I k)
    (E : ℕ → (Fin d → ℤ) → Set Ω) {C : ℝ}
    (hE : ∀ k, ∑ z ∈ I k, P (E k z) ≤ ENNReal.ofReal (C * 3 ^ (d * (k * H)) * Real.exp (-k))) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω, x ∈ U → ∀ᶠ k : ℕ in atTop, ω ∉ E k (cellOf (-2 - ((k * H : ℕ) : ℤ)) x) := by
  classical
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hH' : (0 : ℝ) < H := Nat.cast_pos.2 hH
  set α : ℝ := (d : ℝ) - 1 / (2 * H * Real.log 3) with hαdef
  let c (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((3 : ℝ) ^ (k * H))⁻¹ ^ α)
  let N (k : ℕ) (ω : Ω) : ℝ≥0∞ := ∑ z ∈ I k, (toMeasurable P (E k z)).indicator 1 ω
  have hNm (k : ℕ) : Measurable (N k) := Finset.measurable_fun_sum _ fun z _ ↦
    measurable_one.indicator (measurableSet_toMeasurable _ _)
  have hint (k : ℕ) : ∫⁻ ω, c k * N k ω ∂P ≤ ENNReal.ofReal (C * Real.exp (-(1 / 2)) ^ k) := by
    rw [lintegral_const_mul _ (hNm k), lintegral_finsetSum _ fun z _ ↦
      measurable_one.indicator (measurableSet_toMeasurable _ _)]
    simp only [lintegral_indicator_one (measurableSet_toMeasurable _ _), measure_toMeasurable]
    refine (mul_le_mul_right (hE k) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h3 : ((3 : ℝ) ^ (k * H))⁻¹ ^ α = ((3 : ℝ) ^ (d * (k * H)))⁻¹ * Real.exp (k / 2) := by
      rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num),
        ← Real.exp_neg, ← Real.exp_neg, ← Real.exp_add]
      congr 1
      rw [hαdef]
      push_cast
      field_simp
      ring
    have h4 : Real.exp (-(1 / 2)) ^ k = Real.exp (k / 2) * Real.exp (-k) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [h3, h4]
    field_simp
  have hsum : ∫⁻ ω, ∑' k, c k * N k ω ∂P ≠ ∞ := by
    rw [lintegral_tsum fun k ↦ ((hNm k).const_mul _).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hint)
    have hs : Summable fun k : ℕ ↦ |C| * Real.exp (-(1 / 2)) ^ k :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by norm_num))).mul_left _
    refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun k ↦ ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  filter_upwards [hdim, ae_lt_top (Measurable.tsum fun k ↦ (hNm k).const_mul _) hsum] with ω hω hωs
  let m (k : ℕ) : ℤ := -2 - ((k * H : ℕ) : ℤ)
  -- the points of the exceptional cells of small mass
  let B (k : ℕ) : Set (Vec d) := ⋃ z ∈ {z ∈ I k | ω ∈ E k z ∧ τ ω (halfCell (m k) z) ≤ c k}, halfCell (m k) z
  have hB (k : ℕ) : τ ω (B k) ≤ c k * N k ω := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun z hz ↦ (Finset.mem_filter.1 hz).2.2).trans ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    split_ifs with h
    · rw [indicator_of_mem (subset_toMeasurable P _ h.1), Pi.one_apply, mul_one]
    · exact zero_le
  have hBs : ∑' k, τ ω (B k) ≠ ∞ := ne_top_of_le_ne_top hωs.ne (ENNReal.tsum_le_tsum hB)
  filter_upwards [hω, ae_eventually_notMem hBs] with x hx hxB hxU
  filter_upwards [hxB, eventually_measure_halfCell_le hx hH] with k hk hck hkE
  exact hk (mem_iUnion₂.2 ⟨cellOf (m k) x, Finset.mem_filter.2 ⟨hI k x hxU, hkE, hck⟩,
    mem_halfCell_self _ x⟩)

end ScalarMultifractal.One.Pair
