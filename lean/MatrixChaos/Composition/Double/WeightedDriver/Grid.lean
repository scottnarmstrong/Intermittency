module

public import MatrixChaos.Composition.Double.WeightedDriver.Covariance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Weighted sums on dyadic grids and the limits of their covariances -/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Grid points on the dyadic partition of `[0,r]`. -/
@[expose] noncomputable def wGrid (r : ℝ≥0) (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) * r / (2 ^ n : ℕ)

private theorem wGrid_mono (r : ℝ≥0) (n : ℕ) : Monotone (wGrid r n) :=
  fun i j h => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (show 0 ≤ r from zero_le)) (by positivity)

@[simp] theorem wGrid_zero (r : ℝ≥0) (n : ℕ) : wGrid r n 0 = 0 := by simp [wGrid]

@[simp] theorem wGrid_last (r : ℝ≥0) (n : ℕ) : wGrid r n (2 ^ n) = r := by
  have hn : ((2 ^ n : ℕ) : ℝ≥0) ≠ 0 := by positivity
  simp only [wGrid]
  exact mul_div_cancel_left₀ r hn

private theorem wGrid_length (r : ℝ≥0) (n j : ℕ) :
    (wGrid r n (j + 1) : ℝ) - (wGrid r n j : ℝ) = (r : ℝ) / (2 ^ n : ℕ) := by
  simp only [wGrid, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  rw [← sub_div, add_mul, add_sub_cancel_left, one_mul]

private noncomputable def wGridCoeff (w : ℝ → ℝ) (r : ℝ≥0) (n : ℕ) :=
  wStepCoeff (Finset.range (2 ^ n)) (fun j => w (wGrid r n j)) (wGrid r n) (fun j => wGrid r n (j + 1))

private theorem wGridCoeff_measurable (w : ℝ → ℝ) (r : ℝ≥0) (n : ℕ) :
    Measurable (wGridCoeff w r n) := by
  unfold wGridCoeff wStepCoeff
  exact Finset.measurable_sum _ fun _ _ => measurable_const.indicator measurableSet_Ioc

private theorem wGrid_cell_exists {t : ℕ → ℝ} {s : ℝ} (hs : t 0 < s) :
    ∀ N, s ≤ t N → ∃ j < N, s ∈ Ioc (t j) (t (j + 1)) := by
  intro N
  induction N with
  | zero => intro h; exact (hs.not_ge h).elim
  | succ N ih =>
    intro h
    rcases le_or_gt s (t N) with hN | hN
    · obtain ⟨j, hj, hj'⟩ := ih hN
      exact ⟨j, hj.trans_le (Nat.le_succ N), hj'⟩
    · exact ⟨N, Nat.lt_succ_self N, hN, h⟩

private theorem wGridCoeff_outside (w : ℝ → ℝ) (r : ℝ≥0) (n : ℕ)
    {s : ℝ} (hs : s ∉ Ioc (0 : ℝ) r) : wGridCoeff w r n s = 0 := by
  unfold wGridCoeff wStepCoeff
  refine Finset.sum_eq_zero fun j hj => ?_
  apply indicator_of_notMem
  intro h
  apply hs
  have ht := wGrid_mono r n
  have hright : wGrid r n (j + 1) ≤ r := by
    simpa only [wGrid_last] using ht (show j + 1 ≤ 2 ^ n from Finset.mem_range.mp hj)
  exact ⟨(wGrid r n j).coe_nonneg.trans_lt h.1, h.2.trans (NNReal.coe_le_coe.mpr hright)⟩

private theorem wGridCoeff_eq (w : ℝ → ℝ) (r : ℝ≥0) (n : ℕ)
    {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) r) :
    ∃ j < 2 ^ n, s ∈ Ioc (wGrid r n j : ℝ) (wGrid r n (j + 1) : ℝ) ∧
      wGridCoeff w r n s = w (wGrid r n j) := by
  have ht : Monotone fun j => (wGrid r n j : ℝ) :=
    fun i j hij => NNReal.coe_le_coe.mpr (wGrid_mono r n hij)
  obtain ⟨j, hj, hjs⟩ := wGrid_cell_exists (t := fun j => (wGrid r n j : ℝ))
    (by simpa only [wGrid_zero, NNReal.coe_zero] using hs.1)
    (2 ^ n) (by simpa only [wGrid_last] using hs.2)
  refine ⟨j, hj, hjs, ?_⟩
  unfold wGridCoeff wStepCoeff
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj) ?_, indicator_of_mem hjs]
  intro k _ hkj
  refine indicator_of_notMem (fun hks => ?_) _
  rcases lt_or_gt_of_ne hkj with h | h
  · exact hjs.1.not_ge (hks.2.trans (ht h))
  · exact hks.1.not_ge (hjs.2.trans (ht h))

private theorem wGridCoeff_bound {w : ℝ → ℝ} (hw : Continuous w) (r : ℝ≥0) :
    ∃ C ≥ 0, ∀ n s, ‖wGridCoeff w r n s‖ ≤ (Ioc (0 : ℝ) r).indicator (fun _ => C) s := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.image hw.norm (s := Icc (0 : ℝ) r)).bddAbove
  refine ⟨C, (norm_nonneg (w 0)).trans (hC ⟨0, ⟨le_rfl, r.coe_nonneg⟩, rfl⟩), fun n s => ?_⟩
  by_cases hs : s ∈ Ioc (0 : ℝ) r
  · obtain ⟨j, _, hjs, he⟩ := wGridCoeff_eq w r n hs
    rw [he, indicator_of_mem hs]
    exact hC ⟨wGrid r n j, ⟨(wGrid r n j).coe_nonneg, hjs.1.le.trans hs.2⟩, rfl⟩
  · rw [wGridCoeff_outside w r n hs, indicator_of_notMem hs, norm_zero]

private theorem wGridCoeff_limit {w : ℝ → ℝ} (hw : Continuous w) (r : ℝ≥0) (s : ℝ) :
    Tendsto (fun n => wGridCoeff w r n s) atTop (𝓝 ((Ioc (0 : ℝ) r).indicator w s)) := by
  by_cases hs : s ∈ Ioc (0 : ℝ) r
  · rw [indicator_of_mem hs]
    choose j _ hj he using fun n => wGridCoeff_eq w r n hs
    have hm : Tendsto (fun n : ℕ => (r : ℝ) / (2 ^ n : ℕ)) atTop (𝓝 0) := by
      push_cast
      simpa only [← inv_pow, div_eq_mul_inv, mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2 : ℝ)⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul (r : ℝ)
    have hgrid : Tendsto (fun n => (wGrid r n (j n) : ℝ)) atTop (𝓝 s) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hm.eventually_lt_const hε] with n hn
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hj n).1.le), neg_sub]
      exact ((sub_le_sub_right (hj n).2 _).trans_eq (wGrid_length r n (j n))).trans_lt hn
    exact (hw.continuousAt.tendsto.comp hgrid).congr fun n => (he n).symm
  · simp only [wGridCoeff_outside w r _ hs, indicator_of_notMem hs]
    exact tendsto_const_nhds

/-- Scalar left-endpoint weighted sums on the dyadic grid. -/
@[expose] noncomputable def wGridSum (w : ℝ → ℝ) (U : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (2 ^ n), w (wGrid r n j) * (U (wGrid r n (j + 1)) ω - U (wGrid r n j) ω)

/-- Square integrability of each weighted sum. -/
theorem memLp_wGridSum {U : ℝ≥0 → Ω → ℝ} (hU : ∀ t, MemLp (U t) 2 P)
    (w : ℝ → ℝ) (r : ℝ≥0) (n : ℕ) : MemLp (wGridSum w U r n) 2 P :=
  memLp_finsetSum _ fun _ _ => ((hU _).sub (hU _)).const_mul _

omit [MeasurableSpace Ω] in
/-- With constant weight one, the dyadic sum is the increment from zero. -/
theorem wGridSum_one (U : ℝ≥0 → Ω → ℝ) (r : ℝ≥0) (n : ℕ) (ω : Ω) :
    wGridSum (fun _ => 1) U r n ω = U r ω - U 0 ω := by
  simp only [wGridSum, one_mul]
  have h (N : ℕ) :
      ∑ j ∈ Finset.range N, (U (wGrid r n (j + 1)) ω - U (wGrid r n j) ω) =
        U (wGrid r n N) ω - U (wGrid r n 0) ω := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  simpa only [wGrid_zero, wGrid_last] using h (2 ^ n)

/-- Covariances of dyadic sums converge when both mesh sizes tend to zero independently. -/
theorem tendsto_integral_wGridSum_mul {U V : ℝ≥0 → Ω → ℝ} {w v K : ℝ → ℝ}
    (hw : Continuous w) (hv : Continuous v) (hK : Continuous K)
    (hU : ∀ t, MemLp (U t) 2 P) (hV : ∀ t, MemLp (V t) 2 P)
    (hUV : ∀ r r', (∫ ω, U r ω * V r' ω ∂P) =
      ∫ s in (0 : ℝ)..(min r r' : ℝ≥0), K s)
    (r r' : ℝ≥0) {ι : Type*} {L : Filter ι} [L.IsCountablyGenerated]
    {f g : ι → ℕ} (hf : Tendsto f L atTop) (hg : Tendsto g L atTop) :
    Tendsto (fun n => ∫ ω, wGridSum w U r (f n) ω * wGridSum v V r' (g n) ω ∂P)
      L (𝓝 (∫ s in (0 : ℝ)..(min r r' : ℝ≥0), (w s * v s) * K s)) := by
  obtain ⟨C, hC, hwb⟩ := wGridCoeff_bound hw r
  obtain ⟨D, hD, hvb⟩ := wGridCoeff_bound hv r'
  let A := Ioc (0 : ℝ) (min r r' : ℝ≥0)
  have hA : MeasurableSet A := measurableSet_Ioc
  have hbound : Integrable (A.indicator fun s => C * D * ‖K s‖) := by
    exact ((hK.norm.const_mul (C * D)).intervalIntegrable 0 (min r r' : ℝ≥0)).1.integrable_indicator hA
  have hlim :
      Tendsto (fun n => ∫ s, (wGridCoeff w r (f n) s * wGridCoeff v r' (g n) s) * K s)
        L (𝓝 (∫ s, ((Ioc (0 : ℝ) r).indicator w s * (Ioc (0 : ℝ) r').indicator v s) * K s)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun n => ?_)
      (.of_forall fun n => .of_forall fun s => ?_) hbound
      (.of_forall fun s => (((wGridCoeff_limit hw r s).comp hf).mul
        ((wGridCoeff_limit hv r' s).comp hg)).mul_const (K s))
    · exact (((wGridCoeff_measurable w r _).fun_mul (wGridCoeff_measurable v r' _)).fun_mul
        hK.measurable).aestronglyMeasurable
    · by_cases hs : s ∈ Ioc (0 : ℝ) r <;> by_cases ht : s ∈ Ioc (0 : ℝ) r'
      · have hAs : s ∈ A := ⟨hs.1, by simpa only [NNReal.coe_min] using le_min hs.2 ht.2⟩
        rw [norm_mul, norm_mul, indicator_of_mem hAs]
        exact mul_le_mul_of_nonneg_right (mul_le_mul
          ((hwb _ s).trans_eq (indicator_of_mem hs _))
          ((hvb _ s).trans_eq (indicator_of_mem ht _)) (norm_nonneg _) hC) (norm_nonneg _)
      · rw [wGridCoeff_outside v r' _ ht, mul_zero, zero_mul, norm_zero]
        exact (indicator_nonneg (s := A) (f := fun s => C * D * ‖K s‖) fun _ _ => by positivity) s
      · rw [wGridCoeff_outside w r _ hs, zero_mul, zero_mul, norm_zero]
        exact (indicator_nonneg (s := A) (f := fun s => C * D * ‖K s‖) fun _ _ => by positivity) s
      · rw [wGridCoeff_outside w r _ hs, zero_mul, zero_mul, norm_zero]
        exact (indicator_nonneg (s := A) (f := fun s => C * D * ‖K s‖) fun _ _ => by positivity) s
  have hInt : (∫ s, ((Ioc (0 : ℝ) r).indicator w s * (Ioc (0 : ℝ) r').indicator v s) * K s) =
      ∫ s in (0 : ℝ)..(min r r' : ℝ≥0), (w s * v s) * K s := by
    rw [intervalIntegral.integral_of_le (min r r').coe_nonneg, ← integral_indicator hA]
    refine integral_congr_ae (.of_forall fun s => ?_)
    by_cases hs : s ∈ Ioc (0 : ℝ) r <;> by_cases ht : s ∈ Ioc (0 : ℝ) r'
    all_goals
      simp only [mem_Ioc] at hs ht
      have hh : (0 < s ∧ s ≤ (r : ℝ) ∧ s ≤ (r' : ℝ)) ↔
          (0 < s ∧ s ≤ (r : ℝ)) ∧ (0 < s ∧ s ≤ (r' : ℝ)) := by tauto
      simp [indicator, A, mem_Ioc, NNReal.coe_min, hh, hs, ht]
  rw [← hInt]
  refine hlim.congr fun n => ?_
  exact (integral_wStep_mul hK hU hV hUV _ _ _ _
    (fun j _ => wGrid_mono r _ (Nat.le_succ j))
    (fun j _ => wGrid_mono r' _ (Nat.le_succ j))).symm

end MatrixChaos
