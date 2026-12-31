module

public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
import MatrixChaos.Common.Partition.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Order.Archimedean.Basic

/-! # Interpolation of mass bounds between triadic radii

Monotonicity transfers the bounds to intermediate radii with a fixed factor.
An arbitrarily small exponent slack absorbs that factor.
-/

public section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra.Addresses

private theorem triadic_bracket {A : ℝ} (hA : 0 < A) {r : ℝ} (hr : 0 < r)
    {N : ℕ} (hsmall : r < A / 3 ^ N) :
    ∃ n ≥ N, A / 3 ^ (n + 1) ≤ r ∧ r ≤ A / 3 ^ n ∧ A / 3 ^ n ≤ 3 * r ∧
      r ≤ 3 * (A / 3 ^ (n + 1)) := by
  let B : ℝ := A / 3 ^ N
  have hB : 0 < B := by dsimp [B]; positivity
  obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hB)
    ((div_le_iff₀ hB).2 (by simpa only [one_mul] using hsmall.le))
    (by norm_num : (0 : ℝ) < 3⁻¹) (by norm_num : (3 : ℝ)⁻¹ < 1)
  have he (m : ℕ) : B * (3 : ℝ)⁻¹ ^ m = A / 3 ^ (N + m) := by
    dsimp [B]
    rw [pow_add, inv_pow, ← div_eq_mul_inv, div_div]
  have hl := (lt_div_iff₀ hB).1 hk
  have hu := (div_le_iff₀ hB).1 hk'
  rw [mul_comm _ B, he, ← Nat.add_assoc] at hl
  rw [mul_comm _ B, he] at hu
  have he' : 3 * (A / 3 ^ (N + k + 1)) = A / 3 ^ (N + k) := by
    rw [pow_succ, ← div_div, mul_comm, div_mul_cancel₀ _ (by norm_num)]
  exact ⟨N + k, Nat.le_add_right _ _, hl.le, hu,
    he'.symm.trans_le (mul_le_mul_of_nonneg_left hl.le (by norm_num)), he' ▸ hu⟩

private theorem eventually_const_mul_radius_rpow_le_one {C : ℝ≥0∞}
    (hC : C ≠ ⊤) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), C * (ENNReal.ofReal r) ^ s ≤ 1 := by
  have ht : Tendsto (fun r : ℝ => C * ENNReal.ofReal r ^ s) (𝓝 0) (𝓝 0) := by
    have hc := (ENNReal.continuous_rpow_const (y := s).comp ENNReal.continuous_ofReal).tendsto (0 : ℝ)
    rw [Function.comp_apply, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos hs] at hc
    simpa only [mul_zero, Function.comp_apply] using ENNReal.Tendsto.const_mul (a := C) hc (Or.inr hC)
  exact ((ht.mono_left nhdsWithin_le_nhds).eventually (eventually_lt_nhds zero_lt_one)).mono
    fun _ h => h.le

private theorem pow_bound_right {u v : ℝ} (huv : u ≤ v) (hvu : v ≤ 3 * u) (s : ℝ) :
    ENNReal.ofReal v ^ s ≤ max 1 ((3 : ℝ≥0∞) ^ s) * ENNReal.ofReal u ^ s := by
  by_cases hs : 0 ≤ s
  · have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hvu) hs
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.mul_rpow_of_ne_top
      ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.ofReal_ofNat] at h
    exact h.trans (mul_le_mul' (le_max_right _ _) le_rfl)
  · have h := ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal huv) (neg_nonneg.2 (le_of_not_ge hs))
    have hi := ENNReal.inv_le_inv.2 h
    rw [← ENNReal.rpow_neg, ← ENNReal.rpow_neg, neg_neg] at hi
    exact hi.trans (le_mul_of_one_le_left' (le_max_left _ _))

/-- An upper power bound along triadic radii yields the upper bound at every sufficiently
small radius with an arbitrarily small loss in the exponent. -/
theorem eventually_mass_le_rpow_of_triadic {f : ℝ → ℝ≥0∞} (hf : Monotone f)
    {A : ℝ} (hA : 0 < A) {s t : ℝ} (hts : t < s)
    (h : ∀ᶠ n : ℕ in atTop, f (A / 3 ^ n) ≤ ENNReal.ofReal (A / 3 ^ n) ^ s) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ≤ ENNReal.ofReal r ^ t := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let C := max 1 ((3 : ℝ≥0∞) ^ s)
  have hC : C ≠ ⊤ := (max_lt_iff.2 ⟨by simp, lt_top_iff_ne_top.2
    (ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by simp))⟩).ne
  filter_upwards [(nhdsGT_basis _).mem_of_mem (show 0 < A / 3 ^ N by positivity),
    eventually_const_mul_radius_rpow_le_one hC (sub_pos.2 hts)] with r hr hsmall
  have hr' : r ∈ Ioo (0 : ℝ) (A / 3 ^ N) := hr
  obtain ⟨n, hn, _, hru, hur, _⟩ := triadic_bracket hA hr'.1 hr'.2
  calc
    f r ≤ f (A / 3 ^ n) := hf hru
    _ ≤ ENNReal.ofReal (A / 3 ^ n) ^ s := hN _ hn
    _ ≤ C * ENNReal.ofReal r ^ s := pow_bound_right hru hur _
    _ ≤ ENNReal.ofReal r ^ t := by
      rw [show s = (s - t) + t by ring, ENNReal.rpow_add _ _
        (ENNReal.ofReal_ne_zero_iff.2 hr'.1) ENNReal.ofReal_ne_top, ← mul_assoc]
      exact mul_le_of_le_one_left' hsmall

/-- A lower power bound along triadic radii yields the lower bound at every sufficiently
small radius with an arbitrarily small increase in the exponent. -/
theorem eventually_rpow_le_mass_of_triadic {f : ℝ → ℝ≥0∞} (hf : Monotone f)
    {A : ℝ} (hA : 0 < A) {s t : ℝ} (hst : s < t)
    (h : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (A / 3 ^ n) ^ s ≤ f (A / 3 ^ n)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal r ^ t ≤ f r := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let C := max 1 ((3 : ℝ≥0∞) ^ s)
  have hC : C ≠ ⊤ := (max_lt_iff.2 ⟨by simp, lt_top_iff_ne_top.2
    (ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by simp))⟩).ne
  filter_upwards [(nhdsGT_basis _).mem_of_mem (show 0 < A / 3 ^ N by positivity),
    eventually_const_mul_radius_rpow_le_one hC (sub_pos.2 hst)] with r hr hsmall
  have hr' : r ∈ Ioo (0 : ℝ) (A / 3 ^ N) := hr
  obtain ⟨n, hn, hvr, _, _, hrv⟩ := triadic_bracket hA hr'.1 hr'.2
  calc
    ENNReal.ofReal r ^ t = ENNReal.ofReal r ^ (t - s) * ENNReal.ofReal r ^ s := by
      rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_ne_zero_iff.2 hr'.1) ENNReal.ofReal_ne_top,
        sub_add_cancel]
    _ ≤ ENNReal.ofReal r ^ (t - s) * (C * ENNReal.ofReal (A / 3 ^ (n + 1)) ^ s) :=
      mul_le_mul' le_rfl (pow_bound_right hvr hrv _)
    _ ≤ ENNReal.ofReal (A / 3 ^ (n + 1)) ^ s := by
      rw [← mul_assoc, mul_comm _ C]
      exact mul_le_of_le_one_left' hsmall
    _ ≤ f (A / 3 ^ (n + 1)) := hN _ (hn.trans (Nat.le_succ _))
    _ ≤ f r := hf hvr

section LocalDimension

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable {μ : Measure X} {x : X}

private theorem log_div_log_eq_neg_div (u : ℝ≥0∞) (r : ℝ) :
    ENNReal.log u / (Real.log r : EReal) = -ENNReal.log u / ((-Real.log r : ℝ) : EReal) := by
  rw [EReal.coe_neg, div_eq_mul_inv, div_eq_mul_inv, EReal.inv_neg, neg_mul_neg]

theorem le_lowerLocalDim_of_eventually_ballMass_le {s : ℝ}
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (Metric.ball x r) ≤ ENNReal.ofReal r ^ s) :
    (s : EReal) ≤ lowerLocalDim μ x := by
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h, (nhdsGT_basis _).mem_of_mem (zero_lt_one : (0 : ℝ) < 1)] with r hr hnear
  have hnear' : r ∈ Ioo (0 : ℝ) 1 := hnear
  have hlog := ENNReal.log_le_log_iff.2 hr
  rw [ENNReal.log_rpow, ENNReal.log_ofReal_of_pos hnear'.1] at hlog
  rw [log_div_log_eq_neg_div, EReal.le_div_iff_mul_le
    (EReal.coe_pos.2 (neg_pos.2 (Real.log_neg hnear'.1 hnear'.2))) (EReal.coe_ne_top _),
    EReal.coe_neg, mul_neg]
  exact EReal.neg_le_neg_iff.2 hlog

theorem upperLocalDim_le_of_eventually_rpow_le_ballMass {s : ℝ}
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ENNReal.ofReal r ^ s ≤ μ (Metric.ball x r)) :
    upperLocalDim μ x ≤ (s : EReal) := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h, (nhdsGT_basis _).mem_of_mem (zero_lt_one : (0 : ℝ) < 1)] with r hr hnear
  have hnear' : r ∈ Ioo (0 : ℝ) 1 := hnear
  have hlog := ENNReal.log_le_log_iff.2 hr
  rw [ENNReal.log_rpow, ENNReal.log_ofReal_of_pos hnear'.1] at hlog
  rw [log_div_log_eq_neg_div, EReal.div_le_iff_le_mul
    (EReal.coe_pos.2 (neg_pos.2 (Real.log_neg hnear'.1 hnear'.2))) (EReal.coe_ne_top _),
    EReal.coe_neg, neg_mul, mul_comm (Real.log r : EReal)]
  exact EReal.neg_le_neg_iff.2 hlog

theorem le_lowerLocalDim_of_triadic {A s : ℝ} (hA : 0 < A)
    (h : ∀ᶠ n : ℕ in atTop,
      μ (Metric.ball x (A / 3 ^ n)) ≤ ENNReal.ofReal (A / 3 ^ n) ^ s) :
    (s : EReal) ≤ lowerLocalDim μ x := by
  by_contra! hlt
  obtain ⟨t, hlt', ht⟩ := EReal.exists_between_coe_real hlt
  refine hlt'.not_ge (le_lowerLocalDim_of_eventually_ballMass_le ?_)
  exact eventually_mass_le_rpow_of_triadic
    (fun _ _ hle => measure_mono (Metric.ball_subset_ball hle)) hA (EReal.coe_lt_coe_iff.1 ht) h

theorem upperLocalDim_le_of_scaled_triadic {A D s : ℝ} (hA : 0 < A) (hD : 0 < D)
    (h : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (A / 3 ^ n) ^ s ≤ μ (Metric.ball x ((D * A) / 3 ^ n))) :
    upperLocalDim μ x ≤ (s : EReal) := by
  by_contra! hlt
  obtain ⟨t, ht, hlt'⟩ := EReal.exists_between_coe_real hlt
  let q : ℝ := (s + t) / 2
  have hst := EReal.coe_lt_coe_iff.1 ht
  have hsq : s < q := by dsimp [q]; linarith
  have hqt : q < t := by dsimp [q]; linarith
  refine hlt'.not_ge (upperLocalDim_le_of_eventually_rpow_le_ballMass
    (eventually_rpow_le_mass_of_triadic
      (fun _ _ hle => measure_mono (Metric.ball_subset_ball hle)) (mul_pos hD hA) hqt ?_))
  let C := (ENNReal.ofReal D) ^ q
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero
    (ENNReal.ofReal_ne_zero_iff.2 hD) ENNReal.ofReal_ne_top
  let A₀ : ℝ≥0 := ⟨A, hA.le⟩
  have hlim : Tendsto (fun n : ℕ => A / 3 ^ n) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (fun n => show 0 < A / 3 ^ n by positivity)⟩
    exact (NNReal.continuous_coe.tendsto 0).comp
      ((tendsto_nhdsWithin_iff.1 (tendsto_triadicRadius (show 0 < A₀ from hA))).1)
  have hrpow (B : ℝ) (hB : 0 ≤ B) (n : ℕ) :
      ENNReal.ofReal (B / 3 ^ n) ^ q =
        (ENNReal.ofReal B) ^ q * (3 : ℝ≥0∞) ^ (-(n : ℝ) * q) := by
    let B₀ : ℝ≥0 := ⟨B, hB⟩
    have he := triadicRadius_rpow B₀ n q
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_div,
      NNReal.coe_pow, NNReal.coe_ofNat] at he
    exact he
  filter_upwards [h, hlim.eventually (eventually_const_mul_radius_rpow_le_one hC (sub_pos.2 hsq))]
    with n hn hsmall
  have hbase : ENNReal.ofReal (A / 3 ^ n) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.2 (by positivity)
  have heq : ENNReal.ofReal ((D * A) / 3 ^ n) ^ q =
      C * ENNReal.ofReal (A / 3 ^ n) ^ q := by
    rw [hrpow _ (mul_nonneg hD.le hA.le), hrpow _ hA.le, ENNReal.ofReal_mul hD.le,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, mul_assoc]
  calc
    _ = C * ENNReal.ofReal (A / 3 ^ n) ^ q := heq
    _ ≤ ENNReal.ofReal (A / 3 ^ n) ^ s := by
      nth_rw 1 [show q = (q - s) + s by ring]
      rw [ENNReal.rpow_add _ _ hbase ENNReal.ofReal_ne_top, ← mul_assoc]
      exact mul_le_of_le_one_left' hsmall
    _ ≤ _ := hn

end LocalDimension

end MatrixChaos.Spectra.Addresses
