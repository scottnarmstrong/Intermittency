module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-! # Divergence of `∬_{A × A} |x - y|^{-a}` on sets of positive measure

If `|x - y|^{-a}` has finite integral over the near-diagonal part of `A × A` and `|A| > 0`, then
`a < d`. The set `A` need not have interior points: the proof uses a Lebesgue density point
(`sections/09-pf-energy.tex:39-42`). -/

public section

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology

namespace MatrixChaos.Energy

variable {d : ℕ}

/-- A finite near-diagonal singular integral over `A × A`, `|A| > 0`, forces `a < d`. -/
theorem energyL2_lt_of_lintegral_ne_top (hd : 1 ≤ d) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : 0 < volume A) {a r : ℝ} (hr : 0 < r)
    (h : ∫⁻ p in {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ‖p.1 - p.2‖ < r},
      ENNReal.ofReal (‖p.1 - p.2‖ ^ (-a))
        ∂((volume.restrict A).prod (volume.restrict A)) ≠ ∞) : a < d := by
  by_contra! ha
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  set ρ := volume.restrict A with hρ
  let g (x y : EuclideanSpace ℝ (Fin d)) : ℝ≥0∞ :=
    (ball x r).indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (-a))) y
  let S : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := {p | ‖p.1 - p.2‖ < r}
  have hS : MeasurableSet S := measurableSet_lt (by fun_prop) measurable_const
  have hgS : Function.uncurry g =
      S.indicator fun p => ENNReal.ofReal (‖p.1 - p.2‖ ^ (-a)) := by
    funext p
    have hp : p.2 ∈ ball p.1 r ↔ p ∈ S := by rw [mem_ball', dist_eq_norm]; rfl
    change (ball p.1 r).indicator (fun y => ENNReal.ofReal (‖p.1 - y‖ ^ (-a))) p.2 = _
    by_cases h : p ∈ S
    · rw [indicator_of_mem h]
      exact indicator_of_mem (hp.2 h) _
    · rw [indicator_of_notMem h]
      exact indicator_of_notMem (mt hp.1 h) _
  have hg : Measurable (Function.uncurry g) := by
    rw [hgS]
    exact (by fun_prop : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (‖p.1 - p.2‖ ^ (-a))).indicator hS
  have hfin : ∫⁻ x, ∫⁻ y, g x y ∂ρ ∂ρ ≠ ∞ := by
    change ∫⁻ x, ∫⁻ y, Function.uncurry g (x, y) ∂ρ ∂ρ ≠ ∞
    rwa [← lintegral_prod _ hg.aemeasurable, hgS, lintegral_indicator hS]
  have : NeZero ρ := ⟨by simpa [hρ, Measure.restrict_eq_zero] using hA.ne'⟩
  obtain ⟨x, hx, hden⟩ := ((ae_lt_top hg.lintegral_prod_right' hfin).and
    (Besicovitch.ae_tendsto_measure_inter_div volume A)).exists
  -- the integral over the small balls tends to zero
  have hball : Tendsto (fun s => ρ (closedBall x s)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s => volume (closedBall x s)) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun s : ℝ => ENNReal.ofReal (s ^ d) *
          volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1)) (𝓝[>] 0) (𝓝 0) := by
        have h3 : Tendsto (fun s : ℝ => ENNReal.ofReal (s ^ d)) (𝓝[>] 0) (𝓝 0) := by
          have := ENNReal.tendsto_ofReal
            (((continuous_pow d).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
          rwa [zero_pow (by omega), ENNReal.ofReal_zero] at this
        simpa only [zero_mul] using
          ENNReal.Tendsto.mul_const h3 (.inr measure_ball_lt_top.ne)
      refine h2.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) => ?_)
      change _ = volume (closedBall x s)
      rw [Measure.addHaar_closedBall _ _ hs.le, finrank_euclideanSpace_fin]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => zero_le)
      fun s => Measure.restrict_apply_le _ _
  have h0 := tendsto_setLIntegral_zero hx.ne hball
  -- but it is bounded below by the density of `A` at `x`
  have hlow : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      volume (A ∩ closedBall x s) / volume (closedBall x s) *
          volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤
        ∫⁻ y in closedBall x s, g x y ∂ρ := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr one_pos)] with s ⟨hs, hsr⟩
    have hs1 : s ≤ 1 := hsr.le.trans (min_le_right _ _)
    have hle : ∫⁻ _ in closedBall x s, ENNReal.ofReal (s ^ (-(d : ℝ))) ∂ρ ≤
        ∫⁻ y in closedBall x s, g x y ∂ρ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall,
        ae_restrict_of_ae (ae_restrict_of_ae (Measure.ae_ne volume x))] with y hy hne
      have hxy : ‖x - y‖ ≤ s := by rwa [← dist_eq_norm, dist_comm]
      have hpos : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
      have hyr : y ∈ ball x r :=
        closedBall_subset_ball (hsr.trans_le (min_le_left _ _)) hy
      simp only [g, indicator_of_mem hyr]
      refine ENNReal.ofReal_le_ofReal ?_
      calc s ^ (-(d : ℝ)) ≤ ‖x - y‖ ^ (-(d : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hpos hxy (neg_nonpos.2 (Nat.cast_nonneg d))
        _ ≤ ‖x - y‖ ^ (-a) :=
            Real.rpow_le_rpow_of_exponent_ge hpos (hxy.trans hs1) (neg_le_neg ha)
    refine le_trans (le_of_eq ?_) hle
    rw [setLIntegral_const, hρ, Measure.restrict_apply measurableSet_closedBall,
      inter_comm (closedBall x s), Measure.addHaar_closedBall _ _ hs.le,
      finrank_euclideanSpace_fin, Real.rpow_neg hs.le, Real.rpow_natCast,
      ENNReal.ofReal_inv_of_pos (pow_pos hs d), div_eq_mul_inv,
      ENNReal.mul_inv (.inr measure_ball_lt_top.ne) (.inl ENNReal.ofReal_ne_top), mul_assoc,
      mul_assoc, ENNReal.inv_mul_cancel (measure_ball_pos _ _ one_pos).ne'
        measure_ball_lt_top.ne, mul_one, mul_comm]
  have hlim := ENNReal.Tendsto.mul_const hden
    (.inr (measure_ball_lt_top (μ := volume) (x := (0 : EuclideanSpace ℝ (Fin d)))
      (r := 1)).ne)
  rw [one_mul] at hlim
  exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos).ne'
    (nonpos_iff_eq_zero.1 (le_of_tendsto_of_tendsto hlim h0 hlow))

end MatrixChaos.Energy
