module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import ScalarMultifractal.One.Pair.Coding
import MatrixChaos.Spectra.Addresses.Radii

/-! # From cylinders to balls (Section 14.1, Step 4)

Source: `sections/10b-heights.tex`, the comparison of a cell with its neighbours. For a law `q` of the
addresses, the mass of the cells which touch the cell of `α` is at most `3^{εn}` times the mass of the
cell, for `q`-almost every `α` and all large `n`: the sum over the cells of the neighbour sums is
`3^d`. So if `-n⁻¹ log q(α₁ … α_n)` converges, then the two local dimensions of the law of the point
of the address agree. -/

public section

open MeasureTheory Filter Topology Set PiNat Homogenization MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.One.Pair

variable {d : ℕ}

private theorem measurable_centre (n : ℕ) : Measurable fun α : ℕ → Digit d ↦ centre α n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_of_countable fun p : (Fin d → ℤ) × Digit d ↦
      fun i ↦ 3 * p.1 i + digitVal (p.2 i)).comp (ih.prodMk (measurable_pi_apply n))

/-- The addresses whose cell of scale `-n` touches the cell of `α`. -/
private def near (α : ℕ → Digit d) (n : ℕ) : Set (ℕ → Digit d) :=
  {β | ∀ i, |centre β n i - centre α n i| ≤ 1}

private theorem point_ball_subset (α : ℕ → Digit d) (n : ℕ) :
    point ⁻¹' Metric.ball (point α) (1 / 3 ^ n) ⊆ near α n := by
  intro β hβ i
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  have h1 := (dist_le_pi_dist (point β) (point α) i).trans_lt hβ
  rw [Real.dist_eq, lt_div_iff₀' h3, ← abs_of_pos h3, ← abs_mul, mul_sub,
    pow_mul_point, pow_mul_point] at h1
  have h2 := abs_le.1 (abs_point_le (shift n α) i)
  have h4 := abs_le.1 (abs_point_le (shift n β) i)
  have h5 := abs_lt.1 h1
  have h6 : |(centre β n i - centre α n i : ℤ)| < 2 := by
    have : |((centre β n i - centre α n i : ℤ) : ℝ)| < 2 := by
      push_cast
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    exact_mod_cast this
  lia

private theorem cylinder_subset (α : ℕ → Digit d) (n : ℕ) :
    cylinder α n ⊆ point ⁻¹' Metric.ball (point α) (2 * 1 / 3 ^ n) := by
  intro β hβ
  have h3 : (0 : ℝ) < 3 ^ n := by positivity
  refine (dist_pi_lt_iff (by positivity)).2 fun i ↦ ?_
  rw [Real.dist_eq, lt_div_iff₀' h3, ← abs_of_pos h3, ← abs_mul, mul_sub,
    pow_mul_point, pow_mul_point, centre_eq_iff.2 hβ]
  have h2 := abs_le.1 (abs_point_le (shift n α) i)
  have h4 := abs_le.1 (abs_point_le (shift n β) i)
  exact abs_lt.2 ⟨by linarith, by linarith⟩

variable (q : Measure (ℕ → Digit d)) [IsProbabilityMeasure q]

/-- The addresses with a heavy neighbourhood have small mass. -/
private theorem measure_heavy_le (n : ℕ) {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ∞) :
    q {α | t * q (cylinder α n) < q (near α n)} ≤ t⁻¹ * 3 ^ d := by
  classical
  let ρ : Measure (Fin d → ℤ) := q.map fun α ↦ centre α n
  have : IsProbabilityMeasure ρ := ⟨by
    rw [Measure.map_apply (measurable_centre n) .univ, preimage_univ, measure_univ]⟩
  let N : Finset (Fin d → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-1) 1
  have hcard : N.card = 3 ^ d := by simp [N]
  have hcyl (α : ℕ → Digit d) : q (cylinder α n) = ρ {centre α n} := by
    rw [Measure.map_apply (measurable_centre n) (measurableSet_singleton _)]
    exact congrArg q (Set.ext fun β ↦ centre_eq_iff.symm)
  have hnear (α : ℕ → Digit d) : q (near α n) ≤ ∑ e ∈ N, ρ {centre α n + e} := by
    refine (measure_mono (t := (fun β ↦ centre β n) ⁻¹' ⋃ e ∈ N, {centre α n + e}) fun β hβ ↦ ?_).trans ?_
    · refine mem_iUnion₂.2 ⟨centre β n - centre α n, Fintype.mem_piFinset.2 fun i ↦ ?_, by simp⟩
      exact Finset.mem_Icc.2 (abs_le.1 (hβ i))
    · rw [← Measure.map_apply (measurable_centre n) (MeasurableSet.of_discrete)]
      exact measure_biUnion_finset_le _ _
  have hsum (e : Fin d → ℤ) : ∑' z, ρ {z + e} = 1 := by
    refine ((Equiv.addRight e).tsum_eq fun z ↦ ρ {z}).trans ?_
    have := ρ.tsum_indicator_apply_singleton univ .univ
    simpa using this
  let S : Set (Fin d → ℤ) := {z | t * ρ {z} < ∑ e ∈ N, ρ {z + e}}
  calc q {α | t * q (cylinder α n) < q (near α n)}
    _ ≤ q ((fun α ↦ centre α n) ⁻¹' S) := measure_mono fun α hα ↦ by
        have h := (show t * q (cylinder α n) < q (near α n) from hα).trans_le (hnear α)
        rwa [hcyl] at h
    _ = ρ S := (Measure.map_apply (measurable_centre n) .of_discrete).symm
    _ = ∑' z, S.indicator (fun z ↦ ρ {z}) z := (ρ.tsum_indicator_apply_singleton S .of_discrete).symm
    _ ≤ ∑' z, t⁻¹ * ∑ e ∈ N, ρ {z + e} := by
        refine ENNReal.tsum_le_tsum fun z ↦ ?_
        by_cases hz : z ∈ S
        · rw [indicator_of_mem hz, ← ENNReal.mul_le_iff_le_inv ht ht']
          exact (show _ < _ from hz).le
        · rw [indicator_of_notMem hz]
          exact zero_le
    _ = t⁻¹ * 3 ^ d := by
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ ↦ ENNReal.summable]
        simp [hsum, hcard]

/-- For almost every address the neighbourhood of its cell has at most `3^{εn}` times the mass of the
cell, for all large `n`. -/
private theorem ae_near_le {ε : ℝ} (hε : 0 < ε) : ∀ᵐ α ∂q, ∀ᶠ n : ℕ in atTop,
    q (near α n) ≤ ENNReal.ofReal ((3 : ℝ) ^ ε) ^ n * q (cylinder α n) := by
  have h1 : 1 < (3 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  set r := ENNReal.ofReal ((3 : ℝ) ^ ε) with hr
  have hr1 : 1 < r := by rw [hr, ← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h1
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hrt : r ≠ ∞ := ENNReal.ofReal_ne_top
  have hs : ∑' n : ℕ, q {α | r ^ n * q (cylinder α n) < q (near α n)} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n ↦
      measure_heavy_le q n (pow_ne_zero n hr0) (ENNReal.pow_ne_top hrt))
    rw [ENNReal.tsum_mul_right]
    simp only [ENNReal.inv_pow]
    rw [ENNReal.tsum_geometric]
    refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 (ENNReal.inv_lt_one.2 hr1)).ne') ?_
    finiteness
  filter_upwards [ae_eventually_notMem hs] with α hα
  exact hα.mono fun n hn ↦ not_lt.1 hn

/-- **Cylinder rates bound the local dimensions.** For almost every address, a limit `l` of
`-n⁻¹ log q(α₁ … α_n)` lies between `log 3` times the lower and the upper local dimension of the law of the point. -/
theorem ae_localDim_bounds_of_cylinder (h0 : ∀ᵐ α ∂q, ∀ n, q (cylinder α n) ≠ 0) :
    ∀ᵐ α ∂q, ∀ l : EReal, Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ * -Real.log (q.real (cylinder α n)) : ℝ) : EReal))
      atTop (𝓝 l) → (∀ s : ℝ, ((s * Real.log 3 : ℝ) : EReal) < l → (s : EReal) ≤ lowerLocalDim (q.map point) (point α)) ∧
        ∀ s : ℝ, l < ((s * Real.log 3 : ℝ) : EReal) → upperLocalDim (q.map point) (point α) ≤ (s : EReal) := by
  have hm : Measurable (point (d := d)) := continuous_point.measurable
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hN : ∀ᵐ α ∂q, ∀ m : ℕ, ∀ᶠ n : ℕ in atTop,
      q (near α n) ≤ ENNReal.ofReal ((3 : ℝ) ^ (1 / ((m : ℝ) + 1))) ^ n * q (cylinder α n) :=
    ae_all_iff.2 fun m ↦ ae_near_le q (by positivity)
  filter_upwards [h0, hN] with α hα hn l hl
  have hpos (n : ℕ) : 0 < q.real (cylinder α n) := ENNReal.toReal_pos (hα n) (measure_ne_top _ _)
  have hreal (n : ℕ) : q (cylinder α n) = ENNReal.ofReal (q.real (cylinder α n)) := by simp
  -- the comparison of a mass with a power
  have hpow (n : ℕ) (s : ℝ) : (1 / (3 : ℝ) ^ n) ^ s = Real.exp (-(n * (s * Real.log 3))) := by
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_neg (by norm_num), Real.rpow_def_of_pos (by norm_num)]
    congr 1; ring
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · obtain ⟨u, hu1, hu2⟩ := EReal.exists_between_coe_real hs
    obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (K := ℝ)
      (div_pos (sub_pos.2 (EReal.coe_lt_coe_iff.1 hu1)) hl3)
    refine Spectra.Addresses.le_lowerLocalDim_of_triadic one_pos ?_
    filter_upwards [hl.eventually_const_lt hu2, hn m, eventually_gt_atTop 0] with n h1 h2 hn0
    rw [Measure.map_apply hm measurableSet_ball, ENNReal.ofReal_rpow_of_pos (by positivity), hpow]
    refine (measure_mono (point_ball_subset α n)).trans (h2.trans ?_)
    rw [hreal n, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have h3 : (n : ℝ) * u < -Real.log (q.real (cylinder α n)) := by
      have := EReal.coe_lt_coe_iff.1 h1
      rwa [← div_eq_inv_mul, lt_div_iff₀' hn0'] at this
    have h4 : 1 / ((m : ℝ) + 1) * Real.log 3 < u - s * Real.log 3 := (lt_div_iff₀ hl3).1 hm'
    rw [← Real.exp_log (hpos n), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_lt_mul_of_pos_left h4 hn0'
    linarith
  · refine Spectra.Addresses.upperLocalDim_le_of_scaled_triadic one_pos two_pos ?_
    filter_upwards [hl.eventually_lt_const hs, eventually_gt_atTop 0] with n h1 hn0
    rw [Measure.map_apply hm measurableSet_ball, ENNReal.ofReal_rpow_of_pos (by positivity), hpow]
    refine le_trans ?_ (measure_mono (cylinder_subset α n))
    rw [hreal n]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have h3 : -Real.log (q.real (cylinder α n)) < n * (s * Real.log 3) := by
      have := EReal.coe_lt_coe_iff.1 h1
      rwa [← div_eq_inv_mul, div_lt_iff₀' hn0'] at this
    rw [← Real.exp_log (hpos n)]
    exact Real.exp_le_exp.2 (by linarith)
/-- **Convergent cylinder rates give equal local dimensions.** If `-n⁻¹ log q(α₁ … α_n)` converges for
almost every address, then the lower and the upper local dimension of the law of the point agree
almost everywhere. -/
theorem ae_localDim_eq_of_cylinder
    (h : ∀ᵐ α ∂q, ∃ l : EReal, Tendsto (fun n : ℕ ↦ (((n : ℝ)⁻¹ * -Real.log (q.real (cylinder α n)) : ℝ) :
      EReal)) atTop (𝓝 l)) (h0 : ∀ᵐ α ∂q, ∀ n, q (cylinder α n) ≠ 0) :
    ∀ᵐ α ∂q, lowerLocalDim (q.map point) (point α) = upperLocalDim (q.map point) (point α) := by
  filter_upwards [h, ae_localDim_bounds_of_cylinder q h0] with α ⟨l, hl⟩ hα
  obtain ⟨hlow, hupp⟩ := hα l hl
  refine le_antisymm liminf_le_limsup (not_lt.1 fun hlt ↦ ?_)
  obtain ⟨s, hs1, hs2⟩ := EReal.exists_between_coe_real hlt
  obtain ⟨t, ht1, ht2⟩ := EReal.exists_between_coe_real hs2
  rcases lt_or_ge ((s * Real.log 3 : ℝ) : EReal) l with hc | hc
  · exact hs1.not_ge (hlow s hc)
  · refine ht2.not_ge (hupp t (hc.trans_lt (EReal.coe_lt_coe_iff.2 ?_)))
    exact mul_lt_mul_of_pos_right (EReal.coe_lt_coe_iff.1 ht1) (Real.log_pos (by norm_num))

end ScalarMultifractal.One.Pair
