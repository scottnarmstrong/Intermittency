module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Moments of Gaussian increments, Fatou, Chebyshev

`sections/07-pf-composition.tex:15-26`: the moment bounds behind the tail bound `(e.pf.comp.tail)`.
We use Chebyshev's inequality with a large moment instead of the Gaussian tail.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- The `p`-th moment of a centred Gaussian vector of covariance `c² Id` is `K c^p`, with `K`
depending only on `d` and `p`. -/
theorem exists_lintegral_enorm_pow_hasLaw (d p : ℕ) :
    ∃ K : ℝ≥0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin d)}
      {c : ℝ}, 0 ≤ c → HasLaw X ((stdGaussian (EuclideanSpace ℝ (Fin d))).map fun z => c • z) P →
      ∫⁻ ω, ‖X ω‖ₑ ^ p ∂P ≤ K * ENNReal.ofReal c ^ p := by
  have hm := IsGaussian.memLp_id (stdGaussian (EuclideanSpace ℝ (Fin d))) p (by simp)
  have hfin : ∫⁻ z, ‖z‖ₑ ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin d)) < ⊤ := by
    rcases p.eq_zero_or_pos with rfl | hp
    · simp
    have := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := (p : ℝ≥0∞)) (by simpa using hp.ne')
      (by simp) hm.eLpNorm_lt_top
    simpa using this
  refine ⟨(∫⁻ z, ‖z‖ₑ ^ p ∂stdGaussian (EuclideanSpace ℝ (Fin d))).toNNReal, fun {Ω _ P X c} hc hX => ?_⟩
  rw [hX.lintegral_comp (f := fun z => ‖z‖ₑ ^ p) (by fun_prop),
    lintegral_map (by fun_prop) (by fun_prop), ENNReal.coe_toNNReal hfin.ne, mul_comm,
    ← lintegral_const_mul' _ _ (by simp)]
  refine le_of_eq (lintegral_congr fun z => ?_)
  simp only [enorm_smul, mul_pow, Real.enorm_eq_ofReal hc]

/-- **Fatou** for moments: if `X n → Y` almost surely and `∫⁻ ‖X n‖ₑ^p ≤ B` eventually, then
`∫⁻ ‖Y‖ₑ^p ≤ B`. -/
theorem lintegral_enorm_pow_le_of_tendsto {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] {X : ℕ → Ω → E}
    {Y : Ω → E} (p : ℕ) {B : ℝ≥0∞} (hm : ∀ n, AEMeasurable (X n) P)
    (h : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω)))
    (hB : ∀ᶠ n in atTop, ∫⁻ ω, ‖X n ω‖ₑ ^ p ∂P ≤ B) : ∫⁻ ω, ‖Y ω‖ₑ ^ p ∂P ≤ B := by
  calc ∫⁻ ω, ‖Y ω‖ₑ ^ p ∂P = ∫⁻ ω, liminf (fun n => ‖X n ω‖ₑ ^ p) atTop ∂P := by
        refine lintegral_congr_ae (h.mono fun ω hω => ?_)
        exact (((ENNReal.continuous_pow p).tendsto _).comp ((continuous_enorm.tendsto _).comp hω)).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ ω, ‖X n ω‖ₑ ^ p ∂P) atTop :=
        lintegral_liminf_le' fun n => (hm n).enorm.pow_const p
    _ ≤ B := liminf_le_of_frequently_le' hB.frequently

/-- **Chebyshev**: if `E‖X - y‖^p ≤ B` then `P(‖X‖ ≤ R) ≤ C (1 + ‖y‖)^{-p}` with
`C = (1 + 2R)^p + 4^p B` (the tail bound `(e.pf.comp.tail)`), for `R ≥ 1`. -/
theorem measure_norm_le_mul_le [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (p : ℕ) {X : Ω → E} {y : E} (hX : AEMeasurable (fun ω => X ω - y) P) {B : ℝ≥0∞}
    (hB : ∫⁻ ω, ‖X ω - y‖ₑ ^ p ∂P ≤ B) {R : ℝ} (hR : 1 ≤ R) :
    P {ω | ‖X ω‖ ≤ R} * ENNReal.ofReal ((1 + ‖y‖) ^ p) ≤
      ENNReal.ofReal ((1 + 2 * R) ^ p) + 4 ^ p * B := by
  by_cases hy : ‖y‖ < 2 * R
  · calc P {ω | ‖X ω‖ ≤ R} * ENNReal.ofReal ((1 + ‖y‖) ^ p)
        ≤ 1 * ENNReal.ofReal ((1 + 2 * R) ^ p) := by
          gcongr
          exact prob_le_one
      _ ≤ _ := by simp
  · push Not at hy
    set ε : ℝ≥0∞ := ENNReal.ofReal ((‖y‖ / 2) ^ p) with hε
    have hsub : {ω | ‖X ω‖ ≤ R} ⊆ {ω | ε ≤ ‖X ω - y‖ₑ ^ p} := by
      intro ω hω
      have h1 : ‖y‖ / 2 ≤ ‖X ω - y‖ := by
        have := norm_sub_norm_le y (X ω)
        rw [norm_sub_rev] at this
        simp only [Set.mem_ofPred_eq] at hω
        linarith
      simp only [Set.mem_ofPred_eq, hε]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h1 p)
    have hcheb := mul_meas_ge_le_lintegral₀ (μ := P) (f := fun ω => ‖X ω - y‖ₑ ^ p)
      (hX.enorm.pow_const p) ε
    have h4 : ENNReal.ofReal ((1 + ‖y‖) ^ p) ≤ 4 ^ p * ε := by
      rw [hε, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_pow, show (4 : ℝ) * (‖y‖ / 2) = 2 * ‖y‖ by ring]
      exact pow_le_pow_left₀ (by positivity) (by linarith) p
    calc P {ω | ‖X ω‖ ≤ R} * ENNReal.ofReal ((1 + ‖y‖) ^ p)
        ≤ P {ω | ε ≤ ‖X ω - y‖ₑ ^ p} * (4 ^ p * ε) := by gcongr
      _ = 4 ^ p * (ε * P {ω | ε ≤ ‖X ω - y‖ₑ ^ p}) := by ring
      _ ≤ 4 ^ p * B := by gcongr; exact hcheb.trans hB
      _ ≤ _ := le_add_self

/-- **The tail bound `(e.pf.comp.tail)`** at a point `y`, from a moment bound around `y`. -/
theorem measure_norm_le_le_weight [IsProbabilityMeasure P] {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] (p : ℕ) {X : Ω → E} {y : E} {B : ℝ≥0∞}
    (hX : AEMeasurable (fun ω => X ω - y) P) (hB : ∫⁻ ω, ‖X ω - y‖ₑ ^ p ∂P ≤ B) {R : ℝ}
    (hR : 1 ≤ R) : P {ω | ‖X ω‖ ≤ R} ≤
      (ENNReal.ofReal ((1 + 2 * R) ^ p) + 4 ^ p * B) * ENNReal.ofReal ((1 + ‖y‖) ^ (-(p : ℝ))) := by
  have h := measure_norm_le_mul_le p hX hB hR
  have hx0 : ENNReal.ofReal ((1 + ‖y‖) ^ p) ≠ 0 := by simp; positivity
  have hinv : ENNReal.ofReal ((1 + ‖y‖) ^ (-(p : ℝ))) = (ENNReal.ofReal ((1 + ‖y‖) ^ p))⁻¹ := by
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), Real.rpow_neg (by positivity), Real.rpow_natCast]
  rw [hinv]
  calc P {ω | ‖X ω‖ ≤ R} = P {ω | ‖X ω‖ ≤ R} * ENNReal.ofReal ((1 + ‖y‖) ^ p) *
        (ENNReal.ofReal ((1 + ‖y‖) ^ p))⁻¹ := by
        rw [mul_assoc, ENNReal.mul_inv_cancel hx0 ENNReal.ofReal_ne_top, mul_one]
    _ ≤ _ := by gcongr

end MatrixChaos
