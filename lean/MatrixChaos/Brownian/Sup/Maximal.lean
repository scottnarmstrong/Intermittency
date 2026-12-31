module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A continuous-time maximal estimate from Doob's discrete inequality -/

public section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Brownian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem sqrt_max_bound {K : ℝ} (hK : 0 ≤ K) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {f : ℕ → Ω → ℝ} {𝒢 : Filtration ℕ ‹MeasurableSpace Ω›}
      (n : ℕ), Submartingale f 𝒢 P → 0 ≤ f → (∫ ω, f n ω ∂P) ≤ K →
      ∫⁻ ω, ENNReal.ofReal (Real.sqrt ((Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one fun j => f j ω)) ∂P ≤ B := by
  let g : ℝ → ℝ := (Ioc 0 1).indicator (fun _ => 1) +
    (Ioi 1).indicator (fun r => K * (r ^ 2)⁻¹)
  have hg : Integrable g volume := by
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioc 0 1) volume :=
      (integrableOn_const (μ := volume) (C := (1 : ℝ))
        (isCompact_Icc (α := ℝ) (a := 0) (b := 1)).measure_lt_top.ne).mono_set Ioc_subset_Icc_self
    refine (hconst.integrable_indicator measurableSet_Ioc).add ?_
    apply IntegrableOn.integrable_indicator _ measurableSet_Ioi
    have H := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1)
      (by norm_num : (0 : ℝ) < 1)
    refine (integrableOn_congr_fun (fun r hr => ?_) measurableSet_Ioi).1 (H.const_mul K)
    have hr0 : 0 ≤ r := zero_le_one.trans (le_of_lt hr)
    simp only [Real.rpow_neg hr0, Real.rpow_two]
  have hgn (r : ℝ) : 0 ≤ g r :=
    add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) r)
      (indicator_nonneg (fun _ _ => mul_nonneg hK (inv_nonneg.mpr (sq_nonneg _))) r)
  refine ⟨∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g r), ?_, ?_⟩
  · exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ hgn)).1 hg.integrableOn.2
  intro f 𝒢 n hf hn hend
  let M (ω : Ω) := (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun j => f j ω
  have hm : Measurable M := Finset.measurable_range_sup'' fun j _ =>
    (hf.stronglyMeasurable j).measurable.le (𝒢.le j)
  have hMn (ω : Ω) : 0 ≤ M ω :=
    (hn 0 ω).trans (Finset.le_sup' (fun j => f j ω) (by simp))
  rw [lintegral_eq_lintegral_meas_lt P (ae_of_all _ fun _ => Real.sqrt_nonneg _)
    hm.sqrt.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with r hr
  have hr0 : 0 < r := hr
  by_cases hr1 : r ≤ 1
  · have hsmall : r ∈ Ioc (0 : ℝ) 1 := ⟨hr0, hr1⟩
    have hout : r ∉ Ioi (1 : ℝ) := not_lt_of_ge hr1
    simpa only [g, Pi.add_apply, indicator_of_mem hsmall, indicator_of_notMem hout, add_zero,
      ENNReal.ofReal_one, measure_univ] using
      (measure_mono (subset_univ {ω | r < Real.sqrt (M ω)}) :
        P {ω | r < Real.sqrt (M ω)} ≤ P univ)
  · have hlarge : r ∈ Ioi (1 : ℝ) := lt_of_not_ge hr1
    have hout : r ∉ Ioc (0 : ℝ) 1 := fun h => hr1 h.2
    let ε : ℝ≥0 := ⟨r ^ 2, sq_nonneg r⟩
    let S := {ω | (ε : ℝ) ≤ M ω}
    have hsub : {ω | r < Real.sqrt (M ω)} ⊆ S := by
      intro ω hω
      change r < Real.sqrt (M ω) at hω
      change r ^ 2 ≤ M ω
      rw [← Real.sq_sqrt (hMn ω)]
      exact pow_le_pow_left₀ hr0.le hω.le 2
    have htail : ENNReal.ofReal (r ^ 2) * P S ≤ ENNReal.ofReal K :=
      by
        change ENNReal.ofReal (ε : ℝ) * P S ≤ _
        rw [ENNReal.ofReal_coe_nnreal]
        exact (maximal_ineq hf hn (ε := ε) n).trans (ENNReal.ofReal_le_ofReal
          ((setIntegral_le_integral (hf.integrable n) (ae_of_all _ (hn n))).trans hend))
    calc
      _ ≤ P S := measure_mono hsub
      _ = (ENNReal.ofReal (r ^ 2))⁻¹ * (ENNReal.ofReal (r ^ 2) * P S) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (r ^ 2))⁻¹ * ENNReal.ofReal K := mul_le_mul_right htail _
      _ = ENNReal.ofReal (g r) := by
        rw [← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hr0), mul_comm, ← ENNReal.ofReal_mul hK]
        simp only [g, Pi.add_apply, indicator_of_notMem hout, indicator_of_mem hlarge, zero_add]

private noncomputable def grid (t : ℝ≥0) (k n : ℕ) : ℝ≥0 :=
  min ((n : ℝ≥0) / 2 ^ k) 1 * t

private theorem grid_mono (t : ℝ≥0) (k : ℕ) : Monotone (grid t k) := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (min_le_min (div_le_div_of_nonneg_right
    (by exact_mod_cast hij) (by positivity)) le_rfl) (zero_le : 0 ≤ t)

private theorem grid_right (t : ℝ≥0) (k : ℕ) : grid t k (2 ^ k) = t := by
  simp [grid]

private theorem grid_double (t : ℝ≥0) (k n : ℕ) : grid t (k + 1) (2 * n) = grid t k n := by
  unfold grid
  push_cast
  rw [pow_succ', mul_div_mul_left _ _ (two_ne_zero : (2 : ℝ≥0) ≠ 0)]

private theorem tendsto_grid (t s : ℝ≥0) (hs : s ≤ t) :
    Tendsto (fun k : ℕ => grid t k ⌊(s / t : ℝ≥0) * 2 ^ k⌋₊) atTop (𝓝 s) := by
  by_cases ht : t = 0
  · have h : s = 0 := le_antisymm (ht ▸ hs) zero_le
    simp [grid, ht, h]
  have hpow : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have ha := (tendsto_nat_floor_mul_div_atTop (a := (s : ℝ) / t) (by positivity)).comp hpow
  have hb : (s : ℝ) / t ≤ 1 := (div_le_one (by exact_mod_cast pos_iff_ne_zero.mpr ht)).2
    (by exact_mod_cast hs)
  rw [← NNReal.tendsto_coe]
  have hfloor (x : ℝ≥0) : ⌊x⌋₊ = ⌊(x : ℝ)⌋₊ := rfl
  simpa only [grid, NNReal.coe_mul, NNReal.coe_min, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_one, NNReal.coe_ofNat, hfloor,
    Function.comp_def, min_eq_left hb, div_mul_cancel₀ _ (by exact_mod_cast ht : (t : ℝ) ≠ 0)] using
    (ha.min (tendsto_const_nhds (x := (1 : ℝ)))).mul_const (t : ℝ)

/-- The supremum of the square root of a nonnegative continuous submartingale on a
bounded time interval has finite integral. -/
theorem lintegral_iSup_sqrt_submartingale_lt_top {f : ℝ≥0 → Ω → ℝ}
    {𝒢 : Filtration ℝ≥0 ‹MeasurableSpace Ω›} (hf : Submartingale f 𝒢 P)
    (hn : 0 ≤ f) (hc : ∀ ω, Continuous fun s => f s ω) (t : ℝ≥0) :
    ∫⁻ ω, ⨆ s ≤ t, ENNReal.ofReal (Real.sqrt (f s ω)) ∂P < ⊤ := by
  let K := ∫ ω, f t ω ∂P
  obtain ⟨B, hB, hbound⟩ := sqrt_max_bound (P := P) (K := K) (integral_nonneg (hn t))
  let M (k : ℕ) (ω : Ω) :=
    (Finset.range (2 ^ k + 1)).sup' Finset.nonempty_range_add_one fun j => f (grid t k j) ω
  have hmean (k : ℕ) : ∫⁻ ω, ENNReal.ofReal (Real.sqrt (M k ω)) ∂P ≤ B := by
    let 𝒢' : Filtration ℕ ‹MeasurableSpace Ω› :=
      ⟨fun n => 𝒢 (grid t k n), fun _ _ h => 𝒢.mono (grid_mono t k h), fun n => 𝒢.le _⟩
    have hsub : Submartingale (fun n => f (grid t k n)) 𝒢' P :=
      ⟨fun n => hf.stronglyMeasurable _, fun i j hij => hf.ae_le_condExp (grid_mono t k hij),
        fun n => hf.integrable _⟩
    apply hbound (2 ^ k) hsub (fun n => hn (grid t k n))
    rw [grid_right]
  have hmono : Monotone M := monotone_nat_of_le_succ fun k ω =>
    Finset.sup'_le _ _ fun n hn' => by
      have hmem : 2 * n ∈ Finset.range (2 ^ (k + 1) + 1) := by
        rw [Finset.mem_range, Nat.lt_succ_iff] at hn' ⊢
        rw [pow_succ']
        exact Nat.mul_le_mul_left _ hn'
      have h := Finset.le_sup' (fun j => f (grid t (k + 1) j) ω) hmem
      rwa [grid_double] at h
  have hm (k : ℕ) : Measurable (M k) := Finset.measurable_range_sup'' fun n _ =>
    (hf.stronglyMeasurable _).measurable.le (𝒢.le _)
  refine lt_of_le_of_lt (lintegral_mono (g := fun ω => ⨆ k, ENNReal.ofReal (Real.sqrt (M k ω)))
    fun ω => ?_) (lt_of_le_of_lt ?_ hB)
  · refine iSup₂_le fun s hs => ?_
    let u : ℕ → ℕ := fun k => ⌊(s / t : ℝ≥0) * 2 ^ k⌋₊
    have hlim := (ENNReal.continuous_ofReal.comp (Real.continuous_sqrt.comp (hc ω))).continuousAt
      |>.tendsto.comp (tendsto_grid t s hs)
    refine isClosed_Iic.mem_of_tendsto hlim (.of_forall fun k => ?_)
    have hu : u k ∈ Finset.range (2 ^ k + 1) := by
      rw [Finset.mem_range, Nat.lt_succ_iff]
      apply Nat.floor_le_of_le
      push_cast
      exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ hs (zero_le : 0 ≤ t))
    have hk : f (grid t k (u k)) ω ≤ M k ω :=
      Finset.le_sup' (fun j => f (grid t k j) ω) hu
    exact (ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hk)).trans
      (le_iSup (fun j => ENNReal.ofReal (Real.sqrt (M j ω))) k)

  · rw [lintegral_iSup (fun k => (hm k).sqrt.ennreal_ofReal)
      (fun i j hij ω => ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hmono hij ω)))]
    exact iSup_le hmean

end MatrixChaos.Brownian
