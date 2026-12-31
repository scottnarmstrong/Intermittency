module

public import SpontaneousStochasticity.PathModulus.BallOccupation
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.LeftRightNhds

/-! # A point is not hit from Lebesgue-almost every start -/

public section

namespace SpontaneousStochasticity.PathModulus

open Filter Homogenization Homogenization.Book.Ch02 MarkovProcess MeasureTheory Set
open scoped ENNReal NNReal Topology

private theorem pathModulus_occupation_ratio {d : ℕ} (T : ℝ≥0)
    {r H alpha : ℝ} (hr : 0 < r) (hH : 1 ≤ H) (_hα : 0 < alpha)
    (u : ℝ≥0) (hu : (u : ℝ) = (r / (2 * H)) ^ (1 / alpha)) (hu₁ : u ≤ 1) :
    ((T + u : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ((2 * r) ^ d) / ((u : ℝ≥0∞) / 2) ≤
      ENNReal.ofReal ((2 * ((T : ℝ) + 1) * (2 : ℝ) ^ d / ((1 / (2 * H)) ^ (1 / alpha))) *
        r ^ ((d : ℝ) - 1 / alpha)) := by
  let c := (1 / (2 * H)) ^ (1 / alpha)
  have hc : 0 < c := by dsimp [c]; positivity
  have heq : (u : ℝ) = r ^ (1 / alpha) * c := by
    rw [hu, show r / (2 * H) = r * (1 / (2 * H)) by ring, Real.mul_rpow hr.le (by positivity)]
  have hu' : 0 < (u : ℝ) := by rw [heq]; positivity
  have hdiv : ((u : ℝ≥0∞) / 2) = ENNReal.ofReal ((u : ℝ) / 2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_coe_nnreal]
    norm_num
  rw [hdiv, ← (ENNReal.ofReal_coe_nnreal (p := T + u)), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [NNReal.coe_add]
  calc
    _ ≤ (((T : ℝ) + 1) * (2 * r) ^ d) / ((u : ℝ) / 2) := by
      gcongr
      exact NNReal.coe_le_coe.mpr hu₁
    _ = _ := by
      change ((T : ℝ) + 1) * (2 * r) ^ d / ((u : ℝ) / 2) =
        (2 * ((T : ℝ) + 1) * (2 : ℝ) ^ d / c) * r ^ ((d : ℝ) - 1 / alpha)
      rw [mul_pow, heq, Real.rpow_sub hr, Real.rpow_natCast]
      field_simp [hc.ne', (Real.rpow_pos_of_pos hr (1 / alpha)).ne']

/-- The Hölder estimate, strong restart and Lebesgue invariance force a point's
finite-horizon hitting probability to vanish at Lebesgue-almost every start. -/
theorem ae_pointHit_prob_eq_zero_of_holder {d : ℕ} (hd : 2 ≤ d)
    {L : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hM : IsStrongMarkovPathFamily L K) {L' : Vec d → PathLaw d}
    (hdual : Interfaces.Markov.selectedLebesgueDuality L L')
    (y : Vec d) (T : ℝ≥0) {alpha : ℝ} (hα : 1 / (d : ℝ) < alpha)
    (hHolder : ∀ᵐ w ∂(L y).toMeasure, ∃ H : ℝ, ∀ s : ℝ≥0, s ≤ 1 →
      vecNorm (w s - w 0) ≤ H * (s : ℝ) ^ alpha) :
    ∀ᵐ z ∂(volume : Measure (Vec d)),
      (L z).toMeasure (ContinuousPath.hitsSetBy T {y}) = 0 := by
  let g (z : Vec d) := (L z).toMeasure (ContinuousPath.hitsSetBy T {y})
  have hG := (pathHitsSetBy_isClosed T (isClosed_singleton : IsClosed ({y} : Set (Vec d)))).measurableSet
  have hg : Measurable g := (Measure.measurable_coe hG).comp (measurable_subtype_coe.comp hM.1)
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hα₀ : 0 < alpha := (one_div_pos.mpr hdpos).trans hα
  have hp : 0 < (d : ℝ) - 1 / alpha := by
    apply sub_pos.mpr
    exact (one_div_lt_one_div_of_lt (one_div_pos.mpr hdpos) hα).trans_eq (one_div_one_div _)
  obtain ⟨H, hH, hstay⟩ := exists_pathStaysIn_half_of_holder (L y) y (hM.2.2.1 y) hα₀ hHolder
  let D := 2 * ((T : ℝ) + 1) * (2 : ℝ) ^ d / ((1 / (2 * H)) ^ (1 / alpha))
  have hbound (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      (∫⁻ z, g z) ≤ ENNReal.ofReal (D * r ^ ((d : ℝ) - 1 / alpha)) := by
    let u := ((r / (2 * H)) ^ (1 / alpha)).toNNReal
    have hu₀ : 0 < (r / (2 * H)) ^ (1 / alpha) := by
      have hr' := hr.1
      positivity
    have hu : (u : ℝ) = (r / (2 * H)) ^ (1 / alpha) := Real.coe_toNNReal _ hu₀.le
    have hu₁ : u ≤ 1 := by
      apply NNReal.coe_le_coe.mp
      rw [hu, NNReal.coe_one]
      exact Real.rpow_le_one (by have := hr.1; positivity)
        ((div_le_iff₀ (by linarith only [hH])).mpr (by linarith only [hr.2, hH]))
        (one_div_nonneg.mpr hα₀.le)
    have hmul :
        ((u : ℝ≥0∞) / 2) * (∫⁻ z, g z) ≤
          ((T + u : ℝ≥0) : ℝ≥0∞) * volume (Metric.ball y r) := by
      rw [← lintegral_const_mul _ hg, ← pathModulus_lintegral_ballOccupation hM hdual]
      exact lintegral_mono fun z => pathModulus_ballOccupation_lower hM z y T u r (hstay r hr)
    have hp₀ : (u : ℝ≥0∞) / 2 ≠ 0 := by
      rw [div_eq_mul_inv]
      apply mul_ne_zero
      · exact_mod_cast (NNReal.coe_pos.mp (hu.symm ▸ hu₀)).ne'
      · norm_num
    have hpTop : (u : ℝ≥0∞) / 2 ≠ ⊤ := by
      rw [div_eq_mul_inv]
      exact ENNReal.mul_ne_top ENNReal.coe_ne_top (by norm_num)
    have hquot := (ENNReal.le_div_iff_mul_le (.inl hp₀) (.inl hpTop)).mpr
      (by simpa only [mul_comm ((u : ℝ≥0∞) / 2)] using hmul)
    rw [Real.volume_pi_ball y hr.1, Fintype.card_fin] at hquot
    exact hquot.trans (pathModulus_occupation_ratio T hr.1 hH hα₀ u hu hu₁)
  have hz : (∫⁻ z, g z) = 0 := by
    apply nonpos_iff_eq_zero.mp
    have ht := (Real.continuousAt_rpow_const 0 _ (.inr hp.le)).tendsto
    rw [Real.zero_rpow hp.ne'] at ht
    have hmul := (tendsto_const_nhds (x := D)).mul ht
    rw [mul_zero] at hmul
    have hj : Tendsto (fun r : ℝ => ENNReal.ofReal (D * r ^ ((d : ℝ) - 1 / alpha)))
        (𝓝[>] 0) (𝓝 0) := by
      have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hmul
      rw [ENNReal.ofReal_zero] at h
      exact (h.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).congr (fun _ => rfl)
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hj
    have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    exact he.mono hbound
  exact (lintegral_eq_zero_iff hg).mp hz

end SpontaneousStochasticity.PathModulus
