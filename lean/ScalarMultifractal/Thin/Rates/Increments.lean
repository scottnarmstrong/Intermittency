module

public import AnomalousScaling.Prelim.Defs.Seminorms
public import ScalarMultifractal.Increments.Variation
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.TwoLevel.ChainA.Cubes
import IntermittentField.Exponents.Oscillation.Limit.Meas
import ScalarMultifractal.Thin.Trees.Slope

/-! # Increments of a function close to an affine function (Lemma 9.16, Step 4)

Source: `sections/09-thin.tex:212`. If the affine excess of `v` on a cube `Q` of side `ℓ` is at most `η |ζ|`, where `ζ` is
the slope of the affine minimizer, then `⨍_Q ⨍_Q |v(x) - v(x')|^p ≥ c (ℓ|ζ|)^p` with `0 < p ≤ 1` and `c`, `η` depending
only on `d` and `p`. For the affine function the bound follows from the lower bound of its variance and the upper bound of
its oscillation, so no compactness is used. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling AnomalousScaling.TwoLevel
open Algsuperdiff.Section4.Support ScalarMultifractal.Increments
open scoped ENNReal

namespace ScalarMultifractal.Thin.Rates

variable {d : ℕ}

/-- The increments of `g` and of `f`, for a probability measure and an exponent `p ≤ 1`. -/
private theorem lintegral_increment_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f g : α → ℝ} (hfg : AEMeasurable (fun y ↦ f y - g y) μ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∫⁻ y, ∫⁻ y', ENNReal.ofReal |g y - g y'| ^ p ∂μ ∂μ ≤
      (∫⁻ y, ∫⁻ y', ENNReal.ofReal |f y - f y'| ^ p ∂μ ∂μ) +
        2 * (∫⁻ y, ENNReal.ofReal |f y - g y| ^ (2 : ℝ) ∂μ) ^ (p / 2) := by
  set h : α → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |f y - g y| ^ p with hh
  have hm : AEMeasurable h μ := (continuous_abs.measurable.comp_aemeasurable hfg).ennreal_ofReal.pow_const p
  have hpt (y y' : α) : ENNReal.ofReal |g y - g y'| ^ p ≤ ENNReal.ofReal |f y - f y'| ^ p + (h y + h y') := by
    have h1 : ENNReal.ofReal |g y - g y'| ≤
        ENNReal.ofReal |f y - f y'| + (ENNReal.ofReal |f y - g y| + ENNReal.ofReal |f y' - g y'|) := by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : g y - g y' = (f y - f y') + (-(f y - g y) + (f y' - g y')) := by ring
      rw [h2]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ((abs_add_le _ _).trans_eq ?_))
      rw [abs_neg]
    exact (ENNReal.rpow_le_rpow h1 hp.le).trans ((ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans
      (add_le_add le_rfl (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1)))
  have hH : ∫⁻ y, h y ∂μ ≤ (∫⁻ y, ENNReal.ofReal |f y - g y| ^ (2 : ℝ) ∂μ) ^ (p / 2) := by
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
      (Real.holderConjugate_iff.2 ⟨by rw [lt_div_iff₀ hp]; linarith, by
        rw [inv_div, inv_inv]; ring⟩ : (2 / p).HolderConjugate (1 - p / 2)⁻¹) hm (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ, hh, ← ENNReal.rpow_mul,
      mul_div_cancel₀ (2 : ℝ) hp.ne', one_div_div] at h2
    exact h2
  calc _ ≤ ∫⁻ y, ((∫⁻ y', ENNReal.ofReal |f y - f y'| ^ p ∂μ) + (h y + ∫⁻ y', h y' ∂μ)) ∂μ := by
        refine lintegral_mono fun y ↦ (lintegral_mono fun y' ↦ hpt y y').trans_eq ?_
        rw [lintegral_add_right' _ (hm.const_add _), lintegral_add_right' _ hm, lintegral_const, measure_univ,
          mul_one]
    _ = (∫⁻ y, ∫⁻ y', ENNReal.ofReal |f y - f y'| ^ p ∂μ ∂μ) + 2 * ∫⁻ y, h y ∂μ := by
        rw [lintegral_add_right' _ (hm.add_const _), lintegral_add_right' _ aemeasurable_const, lintegral_const,
          measure_univ, mul_one, two_mul]
    _ ≤ _ := by gcongr

/-- The increments of a function and of an approximation of it in `L²`. -/
private theorem pairMean_le_add {f g : Vec d → ℝ} {x : Vec d} {k : ℤ}
    (hfg : MemLp (fun y ↦ f y - g y) 2 (volume.restrict (cube x k))) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    pairMean g p (cube x k) ≤ pairMean f p (cube x k) +
      2 * ENNReal.ofReal (normalizedL2On (cube x k) fun y ↦ f y - g y) ^ p := by
  have := isProbabilityMeasure_cube x k
  rw [pairMean_eq _ _ (volume_cube_pos x k).ne', pairMean_eq _ _ (volume_cube_pos x k).ne']
  refine (lintegral_increment_le (hfg.aestronglyMeasurable.aemeasurable.smul_measure _) hp hp1).trans_eq ?_
  rw [lintegral_sq_eq hfg, ← ENNReal.rpow_mul, mul_div_cancel₀ p two_ne_zero]

/-- The increments of a function and of an approximation of it in the supremum norm. -/
theorem pairMean_le_add_sup {f g : Vec d → ℝ} {x : Vec d} {k : ℤ} {D : Set (Vec d)} (hD : cube x k ⊆ D)
    (hfg : AEMeasurable (fun y ↦ f y - g y) (volume.restrict D)) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    pairMean g p (cube x k) ≤ pairMean f p (cube x k) +
      2 * eLpNorm (fun y ↦ f y - g y) ⊤ (volume.restrict D) ^ p := by
  have := isProbabilityMeasure_cube x k
  rw [pairMean_eq _ _ (volume_cube_pos x k).ne', pairMean_eq _ _ (volume_cube_pos x k).ne']
  refine (lintegral_increment_le ((hfg.mono_measure (Measure.restrict_mono hD le_rfl)).smul_measure _) hp hp1).trans ?_
  refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
  set E := eLpNorm (fun y ↦ f y - g y) ⊤ (volume.restrict D) with hE
  have h1 : ∫⁻ y, ENNReal.ofReal |f y - g y| ^ (2 : ℝ) ∂((volume (cube x k))⁻¹ • volume.restrict (cube x k)) ≤
      E ^ (2 : ℝ) := by
    have h2 : ∀ᵐ y ∂((volume (cube x k))⁻¹ • volume.restrict (cube x k)),
        ENNReal.ofReal |f y - g y| ^ (2 : ℝ) ≤ E ^ (2 : ℝ) := by
      refine Measure.ae_smul_measure (ae_restrict_of_ae_restrict_of_subset hD ?_) _
      filter_upwards [enorm_ae_le_eLpNormEssSup (fun y ↦ f y - g y) (volume.restrict D)] with y hy
      rw [← Real.enorm_eq_ofReal_abs, hE, eLpNorm_exponent_top hfg.aestronglyMeasurable]
      exact ENNReal.rpow_le_rpow hy zero_le_two
    refine (lintegral_mono_ae h2).trans_eq ?_
    rw [lintegral_const, measure_univ, mul_one]
  refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
  rw [← ENNReal.rpow_mul, mul_div_cancel₀ p two_ne_zero]

/-- The increments of an affine function: the lower bound of its variance and the upper bound of its oscillation. -/
private theorem pairMean_affine_ge (d : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : Vec d) (k : ℤ) (a : ℝ) (ζ : Vec d),
      ENNReal.ofReal (c * ((3 : ℝ) ^ k * vecNorm ζ) ^ p) ≤ pairMean (affineEval a ζ) p (cube x k) := by
  set D : ℝ := d + 1 with hD
  have hD0 : 0 < D := by positivity
  set c : ℝ := ((14⁻¹ : ℝ) ^ p / (D ^ p) ^ (1 - p / 2)) ^ (2 / p) with hc
  refine ⟨c, by positivity, fun x k a ζ ↦ ?_⟩
  set Q := cube x k
  set X : ℝ := (3 : ℝ) ^ k * vecNorm ζ with hX
  have hX0 : 0 ≤ X := mul_nonneg (by positivity) (vecNorm_nonneg _)
  have hcont : Continuous (affineEval a ζ) := by unfold affineEval vecDot; fun_prop
  have hmem : MemLp (affineEval a ζ) 2 (volume.restrict Q) :=
    IntermittentField.exosc_memLp_of_continuous (measurableSet_cube _ _) (cube_isDomain x k).2.1 hcont
  -- the variance
  have hvar : 14⁻¹ * X ≤ normalizedL2On Q fun y ↦ affineEval a ζ y - volumeAverage Q (affineEval a ζ) := by
    have h0 : affineDistOn Q (affineEval a ζ) a ζ = 0 := by
      simp [affineDistOn, normalizedL2On, volumeAverage]
    have h1 : affineExcessRaw Q (affineEval a ζ) = 0 :=
      le_antisymm ((affineExcessRaw_le_affineDistOn Q _ a ζ).trans_eq h0) (affineExcessRaw_nonneg _ _)
    have h2 := Trees.vecNorm_slope_le (y := x) (j := k) subset_rfl hmem (h0.trans h1.symm)
    rw [affineExcessScaled, h1, mul_zero, mul_zero, add_zero, cubeOscillation, zpow_neg] at h2
    have h3 : (0 : ℝ) < 3 ^ k := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3.le
    rw [mul_left_comm _ (14 : ℝ), mul_inv_cancel_left₀ h3.ne'] at h4
    rw [inv_mul_le_iff₀ (by norm_num)]
    exact h4
  -- the oscillation
  have hosc : Metric.ediam (affineEval a ζ '' Q) ≤ ENNReal.ofReal (D * X) := by
    refine Metric.ediam_le ?_
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
    rw [edist_dist, Real.dist_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : affineEval a ζ y - affineEval a ζ y' = ∑ i, ζ i * (y i - y' i) := by
      simp only [affineEval, vecDot, mul_sub, Finset.sum_sub_distrib]
      ring
    have h2 (i : Fin d) : |y i - y' i| ≤ (3 : ℝ) ^ k := by
      have h3 := (norm_le_pi_norm (y - x) i).trans (mem_cube_iff_norm_sub_lt.1 hy).le
      have h4 := (norm_le_pi_norm (y' - x) i).trans (mem_cube_iff_norm_sub_lt.1 hy').le
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_le] at h3 h4
      rw [abs_le]
      constructor <;> linarith only [h3.1, h3.2, h4.1, h4.2]
    have h3 (i : Fin d) : |ζ i| ≤ vecNorm ζ := by
      refine abs_le_of_sq_le_sq ?_ (vecNorm_nonneg _)
      rw [vecNorm_sq_eq_vecNormSq, sq]
      exact Finset.single_le_sum (f := fun i ↦ ζ i * ζ i) (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ X) fun i _ ↦ ?_).trans ?_)
    · rw [abs_mul, hX, mul_comm ((3 : ℝ) ^ k)]
      exact mul_le_mul (h3 i) (h2 i) (abs_nonneg _) (vecNorm_nonneg _)
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hD]
      linarith only [hX0]
  clear_value X
  rcases hX0.eq_or_lt with h0 | hX0
  · rw [← h0, Real.zero_rpow hp.ne', mul_zero, ENNReal.ofReal_zero]
    exact zero_le
  have h := sum_normalizedL2On_rpow_le hcont hp ({()} : Finset Unit) (fun _ ↦ x) k fun _ ↦ 1
  simp only [Finset.sum_singleton, one_mul, min_eq_right (show p / 2 ≤ 1 by linarith)] at h
  set P := pairMean (affineEval a ζ) p Q with hP
  have h1 : ENNReal.ofReal ((14⁻¹ * X) ^ p) ≤
      ENNReal.ofReal (((D * X) ^ p) ^ (1 - p / 2)) * P ^ (p / 2) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hvar) hp.le).trans (h.trans ?_)
    gcongr
    linarith
  have h2 : ENNReal.ofReal ((14⁻¹ * X) ^ p / ((D * X) ^ p) ^ (1 - p / 2)) ≤ P ^ (p / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity)]
    exact ENNReal.div_le_of_le_mul' h1
  have h3 := ENNReal.rpow_le_rpow h2 (show 0 ≤ 2 / p by positivity)
  rw [← ENNReal.rpow_mul, show p / 2 * (2 / p) = 1 by field_simp, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at h3
  refine le_trans (le_of_eq (congrArg _ ?_)) h3
  have e : (14⁻¹ * X) ^ p / ((D * X) ^ p) ^ (1 - p / 2) =
      ((14⁻¹ : ℝ) ^ p / (D ^ p) ^ (1 - p / 2)) * X ^ (p * (p / 2)) := by
    rw [Real.mul_rpow (by norm_num) hX0.le, Real.mul_rpow hD0.le hX0.le,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hX0.le, mul_div_mul_comm, ← Real.rpow_sub hX0]
    congr 2
    ring
  rw [e, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hX0.le]
  congr 2
  field_simp

/-- **Lemma 9.16, Step 4.** If the affine excess of `v` on `x + □_k` is at most `η |ζ|`, `ζ` the slope of its affine
minimizer, then the mean of `|v(y) - v(y')|^p` is at least `c (3^k |ζ|)^p`. -/
theorem exists_pairMean_ge (d : ℕ) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ c η : ℝ, 0 < c ∧ 0 < η ∧ ∀ (x : Vec d) (k : ℤ) (v : Vec d → ℝ), MemLp v 2 (volume.restrict (cube x k)) →
      ∀ (a : ℝ) (ζ : Vec d), IsAffineMinimizer (cube x k) v a ζ →
      affineExcessScaled k (cube x k) v ≤ η * vecNorm ζ →
      ENNReal.ofReal (c * ((3 : ℝ) ^ k * vecNorm ζ) ^ p) ≤ pairMean v p (cube x k) := by
  obtain ⟨c, hc, H⟩ := pairMean_affine_ge d hp hp1
  refine ⟨c / 2, (c / 4) ^ (1 / p), by positivity, by positivity, fun x k v hv a ζ hmin hexc ↦ ?_⟩
  have hcont : Continuous (affineEval a ζ) := by unfold affineEval vecDot; fun_prop
  have hmem : MemLp (affineEval a ζ) 2 (volume.restrict (cube x k)) :=
    IntermittentField.exosc_memLp_of_continuous (measurableSet_cube _ _) (cube_isDomain x k).2.1 hcont
  set X : ℝ := (3 : ℝ) ^ k * vecNorm ζ with hX
  have hX0 : 0 ≤ X := mul_nonneg (by positivity) (vecNorm_nonneg _)
  have h3 : (0 : ℝ) < 3 ^ k := by positivity
  have h1 : normalizedL2On (cube x k) (fun y ↦ v y - affineEval a ζ y) ≤ (c / 4) ^ (1 / p) * X := by
    rw [affineExcessScaled, zpow_neg, inv_mul_le_iff₀ h3, ← show _ = affineExcessRaw _ _ from hmin] at hexc
    exact hexc.trans_eq (by rw [hX]; ring)
  have h2 := (H x k a ζ).trans (pairMean_le_add (hv.sub hmem) hp hp1)
  have h4 : 2 * ENNReal.ofReal (normalizedL2On (cube x k) fun y ↦ v y - affineEval a ζ y) ^ p ≤
      ENNReal.ofReal (c / 2 * X ^ p) := by
    refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h1) hp.le)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, Real.mul_rpow (by positivity) hX0,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one,
      show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  have h5 : ENNReal.ofReal (c * X ^ p) = ENNReal.ofReal (c / 2 * X ^ p) + ENNReal.ofReal (c / 2 * X ^ p) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1
    (h5.symm.le.trans (h2.trans (add_le_add le_rfl h4)))

end ScalarMultifractal.Thin.Rates
