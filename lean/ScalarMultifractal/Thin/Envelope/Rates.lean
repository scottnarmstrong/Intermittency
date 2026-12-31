module

public import AnomalousScaling.Frozen.Defs.cube
public import MatrixChaos.Frozen.Defs.partitionExponent
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate
public import QuenchedIntermittency.Frozen.Defs.upperLogRate
public import ScalarMultifractal.Frozen.cubeCells_measurableSet
public import ScalarMultifractal.Frozen.cubeCells_nonempty
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import QuenchedIntermittency.Common.Rates.LogRate

/-! # Logarithmic rates in the depth (Section 9.4)

Source: `sections/09-thin.tex:165-172`. The lower and upper logarithmic rates of a sequence indexed by
the depth `N = k + 2`: thresholds in powers of three, factors of subexponential size, Hölder's
inequality between two orders, interpolation of a parabola from a grid of orders, the passage from the
bounds on an event of positive probability to the means, and the partition exponents as rates. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling MatrixChaos QuenchedIntermittency
open scoped ENNReal

namespace ScalarMultifractal.Thin.Envelope

private theorem logRate_rpow (t : ℝ) (k : ℕ) :
    ENNReal.log (ENNReal.ofReal ((3 : ℝ) ^ (t * ((k : ℝ) + 2)))) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) = (t : EReal) := by
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [ENNReal.log_ofReal_of_pos (by positivity), Real.log_rpow (by norm_num), ← EReal.coe_mul]
  congr 1
  field_simp

variable {x y z : ℕ → ℝ≥0∞} {r s t : ℝ}

/-- Above the upper rate the powers of three are eventually upper bounds. -/
theorem eventually_le_rpow (h : upperLogRate x ≤ s) (hst : s < t) :
    ∀ᶠ k : ℕ in atTop, x k ≤ ENNReal.ofReal ((3 : ℝ) ^ (t * ((k : ℝ) + 2))) := by
  filter_upwards [eventually_lt_of_limsup_lt (h.trans_lt (EReal.coe_lt_coe_iff.2 hst))] with k hk
  by_contra hc
  exact hk.not_ge ((logRate_rpow t k).symm.le.trans (Common.qicommon_logRate_mono (le_of_not_ge hc) k))

/-- Below the lower rate the powers of three are eventually lower bounds. -/
theorem eventually_rpow_le (h : (s : EReal) ≤ lowerLogRate x) (hts : t < s) :
    ∀ᶠ k : ℕ in atTop, ENNReal.ofReal ((3 : ℝ) ^ (t * ((k : ℝ) + 2))) ≤ x k := by
  filter_upwards [eventually_lt_of_lt_liminf ((EReal.coe_lt_coe_iff.2 hts).trans_le h)] with k hk
  by_contra hc
  exact hk.not_ge ((Common.qicommon_logRate_mono (le_of_not_ge hc) k).trans (logRate_rpow t k).le)

/-- A factor of rate at most `r` adds at most `r` to the upper rate. -/
theorem upperLogRate_le_add {f : ℕ → ℝ}
    (hf : ∀ u : ℝ, 0 < u → ∀ᶠ k : ℕ in atTop, f k ≤ (3 : ℝ) ^ ((r + u) * ((k : ℝ) + 2)))
    (h : ∀ᶠ k in atTop, x k ≤ ENNReal.ofReal (f k) * y k) (hy : upperLogRate y ≤ s) :
    upperLogRate x ≤ ((r + s : ℝ) : EReal) := by
  refine Common.qicommon_limsup_logRate_le fun u hu ↦ ?_
  filter_upwards [hf (u / 2) (half_pos hu), h, eventually_le_rpow hy (show s < s + u / 2 by linarith)]
    with k h1 h2 h3
  refine h2.trans ((mul_le_mul' (ENNReal.ofReal_le_ofReal h1) h3).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
  congr 2
  ring

/-- A factor of rate at least `r` adds at least `r` to the lower rate. -/
theorem le_lowerLogRate_add {f : ℕ → ℝ}
    (hf : ∀ u : ℝ, 0 < u → ∀ᶠ k : ℕ in atTop, (3 : ℝ) ^ ((r - u) * ((k : ℝ) + 2)) ≤ f k)
    (h : ∀ᶠ k in atTop, ENNReal.ofReal (f k) * y k ≤ x k) (hy : (s : EReal) ≤ lowerLogRate y) :
    ((r + s : ℝ) : EReal) ≤ lowerLogRate x := by
  refine Common.qicommon_liminf_logRate_ge fun u hu ↦ ?_
  filter_upwards [hf (u / 2) (half_pos hu), h, eventually_rpow_le hy (show s - u / 2 < s by linarith)]
    with k h1 h2 h3
  refine le_trans (le_of_eq ?_) ((mul_le_mul' (ENNReal.ofReal_le_ofReal h1) h3).trans h2)
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add (by norm_num)]
  congr 2
  ring

/-- A constant and a power of the depth are absorbed by an exponential. -/
theorem eventually_const_mul_poly_le (C L : ℝ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ k : ℕ in atTop, C * ((k : ℝ) + 2 + 3) ^ L ≤ (3 : ℝ) ^ (u * ((k : ℝ) + 2)) := by
  have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2 + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hl : 0 < u * Real.log 3 := mul_pos hu (Real.log_pos (by norm_num))
  have h2 := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero L _ hl).comp h1).const_mul
    (C * (3 : ℝ) ^ (u * 3))
  rw [mul_zero] at h2
  filter_upwards [h2.eventually (ge_mem_nhds one_pos)] with k hk
  have e : Real.exp (-(u * Real.log 3) * ((k : ℝ) + 2 + 3)) =
      ((3 : ℝ) ^ (u * 3))⁻¹ * ((3 : ℝ) ^ (u * ((k : ℝ) + 2)))⁻¹ := by
    rw [← mul_inv, ← Real.rpow_add (by norm_num), Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg]
    congr 1
    ring
  have h3 : (0 : ℝ) < 3 ^ (u * 3) := by positivity
  have h4 : (0 : ℝ) < 3 ^ (u * ((k : ℝ) + 2)) := by positivity
  rw [Function.comp_apply, e] at hk
  rw [← div_le_one h4]
  refine le_trans (le_of_eq ?_) hk
  field_simp

/-- **Hölder's inequality for the upper rates.** -/
theorem upperLogRate_interpolate {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (h : ∀ᶠ k in atTop, x k ≤ y k ^ θ * z k ^ (1 - θ)) (hy : upperLogRate y ≤ s)
    (hz : upperLogRate z ≤ t) : upperLogRate x ≤ ((θ * s + (1 - θ) * t : ℝ) : EReal) := by
  refine Common.qicommon_limsup_logRate_le fun u hu ↦ ?_
  filter_upwards [h, eventually_le_rpow hy (show s < s + u by linarith),
    eventually_le_rpow hz (show t < t + u by linarith)] with k h2 h3 h4
  refine h2.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h3 h0)
    (ENNReal.rpow_le_rpow h4 (sub_nonneg.2 h1))).trans_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) h0,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.2 h1), ← ENNReal.ofReal_mul (by positivity),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  congr 2
  ring

/-- **Interpolation from a grid.** If a sequence satisfies Hölder's inequality between the orders of
`[0, 1/2]`, and its upper rate at `i/(2m)`, `i ≤ m`, is at most `a q(q - 1) + δ`, then at every
`q ∈ [0, 1/2]` it is at most `a q(q - 1) + δ + a/(16 m²)`. -/
theorem upperLogRate_le_of_grid {A : ℕ → ℝ → ℝ≥0∞} {a δ : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : 1 ≤ m)
    (hA : ∀ (k : ℕ) (p r θ : ℝ), 0 ≤ p → 0 ≤ r → 0 ≤ θ → θ ≤ 1 →
      A k (θ * p + (1 - θ) * r) ≤ A k p ^ θ * A k r ^ (1 - θ))
    (h : ∀ i ≤ m, upperLogRate (fun k ↦ A k ((i : ℝ) / (2 * m))) ≤
      ((a * ((i : ℝ) / (2 * m)) * ((i : ℝ) / (2 * m) - 1) + δ : ℝ) : EReal)) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ 1 / 2) :
    upperLogRate (fun k ↦ A k q) ≤ ((a * q * (q - 1) + δ + a / (16 * m ^ 2) : ℝ) : EReal) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  obtain rfl | hq := hq.eq_or_lt
  · have h1 := h m le_rfl
    rw [show (m : ℝ) / (2 * m) = 1 / 2 by field_simp] at h1
    refine h1.trans (EReal.coe_le_coe_iff.2 ?_)
    have : 0 ≤ a / (16 * (m : ℝ) ^ 2) := by positivity
    linarith
  set i := ⌊2 * m * q⌋₊
  have hi1 : (i : ℝ) ≤ 2 * m * q := Nat.floor_le (by positivity)
  have hi2 : 2 * m * q < i + 1 := Nat.lt_floor_add_one _
  have him : i + 1 ≤ m := by
    have : (i : ℝ) < m := hi1.trans_lt (by nlinarith)
    exact_mod_cast this
  have h1 := h i (by omega)
  have h2 := h (i + 1) him
  set θ : ℝ := i + 1 - 2 * m * q
  have hθ0 : 0 ≤ θ := by simp only [θ]; linarith
  have hθ1 : θ ≤ 1 := by simp only [θ]; linarith
  have e : q = θ * ((i : ℝ) / (2 * m)) + (1 - θ) * (((i + 1 : ℕ) : ℝ) / (2 * m)) := by
    simp only [θ]
    push_cast
    field_simp
    ring
  refine (upperLogRate_interpolate hθ0 hθ1 (Eventually.of_forall fun k ↦ ?_) h1 h2).trans
    (EReal.coe_le_coe_iff.2 ?_)
  · have := hA k ((i : ℝ) / (2 * m)) (((i + 1 : ℕ) : ℝ) / (2 * m)) θ (by positivity) (by positivity) hθ0 hθ1
    rwa [← e] at this
  · have e2 : θ * (a * ((i : ℝ) / (2 * m)) * ((i : ℝ) / (2 * m) - 1) + δ) + (1 - θ) *
        (a * (((i + 1 : ℕ) : ℝ) / (2 * m)) * (((i + 1 : ℕ) : ℝ) / (2 * m) - 1) + δ) =
        a * q * (q - 1) + δ + a / (4 * m ^ 2) * (θ * (1 - θ)) := by
      rw [e]
      push_cast
      field_simp
      ring
    rw [e2]
    have h3 : θ * (1 - θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ a / (4 * (m : ℝ) ^ 2) by positivity)
    have e3 : a / (4 * (m : ℝ) ^ 2) * (1 / 4) = a / (16 * m ^ 2) := by field_simp; ring
    linarith

/-- **From an event to the means.** If on an event of probability at least `3/4` the variables `X_k` are
eventually at least `y_k`, then their means are eventually at least `y_k/2`. -/
theorem eventually_le_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ≥0∞}
    (hX : ∀ k, AEMeasurable (X k) P) {A : Set Ω} (hA : MeasurableSet A)
    (hP : ENNReal.ofReal (3 / 4) ≤ P A) (hy : ∀ k, y k ≠ 0 ∧ y k ≠ ⊤)
    (h : ∀ᵐ ω ∂P, ω ∈ A → ∀ᶠ k in atTop, y k ≤ X k ω) :
    ∀ᶠ k in atTop, ENNReal.ofReal (1 / 2) * y k ≤ ∫⁻ ω, X k ω ∂P := by
  have h1 : ENNReal.ofReal (3 / 4) ≤ liminf (fun k ↦ ∫⁻ ω, X k ω / y k ∂P) atTop := by
    refine le_trans ?_ (lintegral_liminf_le' fun k ↦ (hX k).div_const _)
    rw [← lintegral_indicator_one hA] at hP
    refine hP.trans (lintegral_mono_ae ?_)
    filter_upwards [h] with ω hω
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA, Pi.one_apply]
      refine le_liminf_of_le (by isBoundedDefault) ?_
      filter_upwards [hω hωA] with k hk
      rwa [ENNReal.le_div_iff_mul_le (Or.inl (hy k).1) (Or.inl (hy k).2), one_mul]
    · simp [hωA]
  have h2 : ENNReal.ofReal (1 / 2) < ENNReal.ofReal (3 / 4) :=
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  filter_upwards [eventually_lt_of_lt_liminf (h2.trans_le h1)] with k hk
  simp only [div_eq_mul_inv] at hk
  rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (hy k).1), ← div_eq_mul_inv] at hk
  exact (ENNReal.le_div_iff_mul_le (Or.inl (hy k).1) (Or.inl (hy k).2)).1 hk.le

/-- The lower rate of the means is at least a lower rate which holds on an event of probability at least
`3/4`. -/
theorem le_lowerLogRate_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → ℝ≥0∞}
    (hX : ∀ k, AEMeasurable (X k) P) {A : Set Ω} (hA : MeasurableSet A)
    (hP : ENNReal.ofReal (3 / 4) ≤ P A)
    (h : ∀ᵐ ω ∂P, ω ∈ A → (s : EReal) ≤ lowerLogRate fun k ↦ X k ω) :
    (s : EReal) ≤ lowerLogRate fun k ↦ ∫⁻ ω, X k ω ∂P := by
  refine EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ ?_
  have ht' : t < s := EReal.coe_lt_coe_iff.1 ht
  rw [show t = 0 + t by ring]
  refine le_lowerLogRate_add (f := fun _ ↦ 1 / 2) (r := 0)
    (y := fun k ↦ ENNReal.ofReal ((3 : ℝ) ^ (t * ((k : ℝ) + 2)))) (fun u hu ↦ ?_)
    (eventually_le_lintegral hX hA hP (fun k ↦ ⟨(ENNReal.ofReal_pos.2 (by positivity)).ne',
      ENNReal.ofReal_ne_top⟩) (h.mono fun ω hω hωA ↦ eventually_rpow_le (hω hωA) ht'))
    (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun k ↦ (logRate_rpow t k).symm.le))
  filter_upwards [eventually_const_mul_poly_le 2 0 hu] with k hk
  rw [Real.rpow_zero, mul_one] at hk
  rw [zero_sub, neg_mul, Real.rpow_neg (by norm_num), one_div]
  exact inv_anti₀ two_pos hk

variable {d : ℕ} (ν : Measure (Vec d)) {q : ℝ} (hq : q ≠ 0)

/-- The lower and upper limits of the partition exponents are the opposites of the upper and lower rates
of the partition sums. -/
theorem partitionExponent_rates :
    liminf (fun N : ℕ ↦ partitionExponent ν q (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2)
        (by omega) hq (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop =
      -upperLogRate (fun N : ℕ ↦ ∑ Q ∈ cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega), ν Q ^ q) ∧
    limsup (fun N : ℕ ↦ partitionExponent ν q (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2)
        (by omega) hq (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) atTop =
      -lowerLogRate (fun N : ℕ ↦ ∑ Q ∈ cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega), ν Q ^ q) := by
  have e : (fun N : ℕ ↦ partitionExponent ν q (cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega)) (N + 2)
      (by omega) hq (cubeCells_nonempty _ _ _ _) (cubeCells_measurableSet _ _ _ _)) =
      -fun N : ℕ ↦ ENNReal.log (∑ Q ∈ cubeCells 0 (-2) (-((N : ℤ) + 2)) (by omega), ν Q ^ q) *
        ((((N : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) := by
    funext N
    rw [partitionExponent, Pi.neg_apply, EReal.div_eq_inv_mul, ← EReal.coe_inv, mul_neg, mul_comm]
    push_cast
    rfl
  rw [e]
  exact ⟨EReal.liminf_neg, EReal.limsup_neg⟩

end ScalarMultifractal.Thin.Envelope
