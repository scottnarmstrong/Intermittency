module

public import MatrixChaos.Spectra.EndAnnuli.Pathwise
public import MatrixChaos.Spectra.EndTilt.Weight
public import MatrixChaos.Frozen.Defs.closedCube
import MatrixChaos.Common.Radon.Approx
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.UrysohnsLemma

/-! # Scales, and masses of open and compact sets for a vague limit (`12-spectra.tex:179`)

The outer depth `⌈N log 3 + log 4⌉` separates a root from the annulus `3^{-N}/4 < |u| < 3^{-N}` and
from the cube `(3^{-N}/2) 𝟙 + [0, 3^{-N}/4]^d`; the bands between the inner and the outer depth
cost a factor `e^{o(N)}`. A vague limit satisfies the bounds which hold for infinitely many of the
approximating measures, from above on open sets and from below on compact sets. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal ENNReal CompactlySupported

namespace MatrixChaos.Spectra

variable {d : ℕ}

/-- The depth `⌈N log 3 + log 4⌉`. -/
@[expose] noncomputable def outerDepth (N : ℕ) : ℕ := ⌈N * Real.log 3 + Real.log 4⌉₊

private theorem log_three_mul_nonneg (N : ℕ) : 0 ≤ (N : ℝ) * Real.log 3 :=
  mul_nonneg N.cast_nonneg (Real.log_nonneg (by norm_num))

theorem exp_neg_nat_mul_log_three (N : ℕ) : Real.exp (-(N * Real.log 3)) = 1 / 3 ^ N := by
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity), one_div]

theorem exp_neg_outerDepth_le (N : ℕ) : Real.exp (-(outerDepth N : ℝ)) ≤ 1 / 3 ^ N / 4 := by
  calc
    _ ≤ Real.exp (-(N * Real.log 3) + -Real.log 4) := by
      refine Real.exp_le_exp.2 ?_
      have := Nat.le_ceil (N * Real.log 3 + Real.log 4)
      change _ ≤ (outerDepth N : ℝ) at this
      linarith
    _ = _ := by
      rw [Real.exp_add, exp_neg_nat_mul_log_three, Real.exp_neg, Real.exp_log (by norm_num),
        div_eq_mul_inv _ (4 : ℝ)]

/-- The rescaled side of the cube at the outer depth is of order one. -/
theorem exp_outerDepth_mul_mem (N : ℕ) :
    1 ≤ Real.exp (outerDepth N) * (1 / 3 ^ N / 4) ∧
      Real.exp (outerDepth N) * (1 / 3 ^ N / 4) ≤ 3 := by
  have h1 := exp_neg_outerDepth_le N
  have hp := Real.exp_pos (outerDepth N : ℝ)
  have hx : 0 < 1 / (3 : ℝ) ^ N / 4 := by positivity
  constructor
  · rw [Real.exp_neg, inv_le_iff_one_le_mul₀' hp] at h1
    exact h1
  · have h2 : (outerDepth N : ℝ) ≤ N * Real.log 3 + Real.log 4 + 1 :=
      (Nat.ceil_lt_add_one (add_nonneg (log_three_mul_nonneg N)
        (Real.log_nonneg (by norm_num)))).le
    have h3 : 1 / (3 : ℝ) ^ N / 4 = Real.exp (-(N * Real.log 3 + Real.log 4)) := by
      rw [neg_add, Real.exp_add, exp_neg_nat_mul_log_three, Real.exp_neg,
        Real.exp_log (by norm_num), div_eq_mul_inv _ (4 : ℝ)]
    rw [h3, ← Real.exp_add]
    refine (Real.exp_le_exp.2 (show _ ≤ (1 : ℝ) by linarith)).trans ?_
    linarith [Real.exp_one_lt_d9]

theorem innerDepth_le_outerDepth {η : ℝ} (hη : 0 ≤ η) (N : ℕ) :
    innerDepth η N ≤ outerDepth N := by
  have h0 := log_three_mul_nonneg N
  refine (Nat.floor_le_floor (show (1 - η) * (N * Real.log 3) ≤ N * Real.log 3 + Real.log 4 from
    ?_)).trans (Nat.floor_le_ceil _)
  have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  nlinarith

theorem innerDepth_bounds {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (N : ℕ) :
    (innerDepth η N : ℝ) ≤ N * Real.log 3 ∧
      N * Real.log 3 - (η * (N * Real.log 3) + 1) ≤ innerDepth η N := by
  have h0 := log_three_mul_nonneg N
  have h1 : (innerDepth η N : ℝ) ≤ (1 - η) * (N * Real.log 3) :=
    Nat.floor_le (mul_nonneg (by linarith) h0)
  have h2 : (1 - η) * (N * Real.log 3) < innerDepth η N + 1 := Nat.lt_floor_add_one _
  exact ⟨by nlinarith, by linarith⟩

private theorem outerDepth_sub_innerDepth_le {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (N : ℕ) :
    (outerDepth N : ℝ) - innerDepth η N ≤ η * (N * Real.log 3) + 4 := by
  have h1 := (innerDepth_bounds hη hη1 N).2
  have h2 : (outerDepth N : ℝ) ≤ N * Real.log 3 + Real.log 4 + 1 :=
    (Nat.ceil_lt_add_one (add_nonneg (log_three_mul_nonneg N)
      (Real.log_nonneg (by norm_num)))).le
  have h3 : Real.log 4 ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  linarith

/-- The cost of the bands between the two depths. -/
theorem tiltCost_depths_le (hd : 2 ≤ d) {v : ℝ} {θ : ℕ → Fin d → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hθ : ∀ i, spectraK d hd v / 2 * (θ i ⬝ᵥ θ i) ≤ M) {η : ℝ} (hη : 0 ≤ η) (hη1 : η ≤ 1) (N : ℕ) :
    tiltCost d hd v θ (outerDepth N) - tiltCost d hd v θ (innerDepth η N) ≤
      M * (η * (N * Real.log 3) + 4) := by
  have h := innerDepth_le_outerDepth hη N
  rw [tiltCost, tiltCost, ← Finset.sum_Ico_eq_sub _ h]
  refine (Finset.sum_le_card_nsmul _ _ M fun i _ => hθ i).trans ?_
  rw [Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub h, mul_comm]
  exact mul_le_mul_of_nonneg_left (outerDepth_sub_innerDepth_le hη hη1 N) hM

/-- Summability over the scales. -/
theorem tsum_scales_ne_top {c D η δ : ℝ} (hD : 0 ≤ D) (hδ : 0 < δ) (h : c * η ≤ δ / 2) :
    ∑' N : ℕ, ENNReal.ofReal (Real.exp (-(δ * (N * Real.log 3)))) *
      ENNReal.ofReal (D * Real.exp (c * (η * (N * Real.log 3) + 4))) ≠ ∞ := by
  let q := Real.exp (-(δ / 2 * Real.log 3))
  have hq : q < 1 := by
    rw [Real.exp_lt_one_iff]
    have := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
    nlinarith
  have hs : Summable fun N : ℕ => D * Real.exp (c * 4) * q ^ N :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hq).mul_left _
  refine ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun N => ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hD
  have := mul_le_mul_of_nonneg_right h (log_three_mul_nonneg N)
  linarith

/-- The mass of a bounded open set for a vague limit. -/
theorem measure_le_of_frequently_setLIntegral_le {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsLocallyFiniteMeasure μ] {w : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ T, Continuous (w T))
    (hw0 : ∀ T x, 0 ≤ w T x)
    (hv : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun T => ∫ x, f x * w T x) atTop (𝓝 (∫ x, f x ∂μ)))
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hb : Bornology.IsBounded U) {c : ℝ≥0∞}
    (h : ∃ᶠ T in atTop, ∫⁻ x in U, ENNReal.ofReal (w T x) ≤ c) : μ U ≤ c := by
  obtain ⟨f, _, h01, hf0, hlim, _⟩ := exists_monotone_compactlySupported_of_isOpen hU hb
  have hk (k : ℕ) : ∫⁻ x, ENNReal.ofReal (f k x) ∂μ ≤ c := by
    rw [← ofReal_integral_eq_lintegral_ofReal (f k).integrable (.of_forall fun x => (h01 k x).1)]
    refine le_of_tendsto_of_frequently
      (ENNReal.tendsto_ofReal (hv (f k) (f k).continuous (f k).hasCompactSupport))
      (h.mono fun T hT => le_trans ?_ hT)
    have hi : Integrable fun x => f k x * w T x :=
      ((f k).continuous.mul (hw T)).integrable_of_hasCompactSupport (f k).hasCompactSupport.mul_right
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => mul_nonneg (h01 k x).1 (hw0 T x)),
      ← lintegral_indicator hU.measurableSet]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hw0 T x) (h01 k x).2)
    · simp [hf0 k x hx]
  calc
    μ U = ∫⁻ x, liminf (fun k => ENNReal.ofReal (f k x)) atTop ∂μ := by
      rw [← lintegral_indicator_one hU.measurableSet]
      refine lintegral_congr fun x => ?_
      rw [(ENNReal.tendsto_ofReal (hlim x)).liminf_eq]
      by_cases hx : x ∈ U <;> simp [hx]
    _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal (f k x) ∂μ) atTop :=
      lintegral_liminf_le fun k => (f k).continuous.measurable.ennreal_ofReal
    _ ≤ c := liminf_le_of_frequently_le' (.of_forall hk)

/-- The mass of a compact set for a vague limit. -/
theorem le_measure_of_frequently_le_setLIntegral {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsLocallyFiniteMeasure μ] {w : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ T, Continuous (w T))
    (hw0 : ∀ T x, 0 ≤ w T x)
    (hv : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun T => ∫ x, f x * w T x) atTop (𝓝 (∫ x, f x ∂μ)))
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsCompact Q) {c : ℝ≥0∞}
    (h : ∃ᶠ T in atTop, c ≤ ∫⁻ x in Q, ENNReal.ofReal (w T x)) : c ≤ μ Q := by
  rw [hQ.measure_eq_iInf_isOpen]
  refine le_iInf₂ fun V hQV => le_iInf fun hV => ?_
  obtain ⟨g, hg1, hgc, hgV, hg⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hQ hV hQV
  have hi : Integrable g μ := g.continuous.integrable_of_hasCompactSupport hgc
  calc
    c ≤ ENNReal.ofReal (∫ x, g x ∂μ) := by
      refine ge_of_tendsto_of_frequently (ENNReal.tendsto_ofReal (hv g g.continuous hgc))
        (h.mono fun T hT => hT.trans ?_)
      have hi : Integrable fun x => g x * w T x :=
        (g.continuous.mul (hw T)).integrable_of_hasCompactSupport
          (show HasCompactSupport g from hgc).mul_right
      rw [ofReal_integral_eq_lintegral_ofReal hi
        (.of_forall fun x => mul_nonneg (hg x).1 (hw0 T x)), ← lintegral_indicator hQ.measurableSet]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ Q
      · rw [indicator_of_mem hx, hg1 hx, Pi.one_apply, one_mul]
      · simp [hx]
    _ = ∫⁻ x, ENNReal.ofReal (g x) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun x => (hg x).1)
    _ ≤ ∫⁻ x, V.indicator 1 x ∂μ := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ V
      · simpa [hx] using (hg x).2
      · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hgV h)]
    _ = μ V := lintegral_indicator_one hV.measurableSet

end MatrixChaos.Spectra
