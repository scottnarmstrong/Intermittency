module

public import SpontaneousStochasticity.Markov.CompactUniform
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable

/-! # The compact-set estimate for replacing viscous transitions -/

public section

namespace SpontaneousStochasticity.Markov

open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Lpselect Interfaces.Tight
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-- A probability-law expectation is bounded by the supremum norm of the test. -/
theorem norm_pathLaw_integral_le {d : ℕ} (μ : PathLaw d) (F : ContinuousPath (Vec d) →ᵇ ℝ) :
    ‖∫ w, F w ∂μ.toMeasure‖ ≤ ‖F‖ := by
  simpa using norm_integral_le_of_norm_le_const
    (μ := μ.toMeasure) (ae_of_all _ F.norm_coe_le_norm)

private theorem markov_integral_split_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {S : Set X} (hS : MeasurableSet S)
    {G : X → ℝ} (hG : Integrable G μ) {a b : ℝ} (ha : 0 ≤ a)
    (hsmall : ∀ x ∈ S, ‖G x‖ ≤ a) (hlarge : ∀ x ∉ S, ‖G x‖ ≤ b) :
    ‖∫ x, G x ∂μ‖ ≤ a + b * (μ Sᶜ).toReal := by
  have hpart : ∀ (T : Set X), MeasurableSet T → ∀ C : ℝ,
      (∀ x ∈ T, ‖G x‖ ≤ C) → ‖∫ x in T, G x ∂μ‖ ≤ C * (μ T).toReal := by
    intro T hT C hC
    have h := norm_integral_le_of_norm_le_const (μ := μ.restrict T)
      ((ae_restrict_mem hT).mono hC)
    rwa [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter] at h
  rw [← integral_add_compl hS hG]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hpart Sᶜ hS.compl b hlarge))
  calc
    ‖∫ x in S, G x ∂μ‖ ≤ a * (μ S).toReal := hpart S hS a hsmall
    _ ≤ a * 1 := mul_le_mul_of_nonneg_left (by
      simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) (prob_le_one (μ := μ))) ha
    _ = a := mul_one _

/-- The transition replacement bound of sections/08-limit.tex:107,
with a pointwise upper bound for the supremum on the compact set. The same
estimate applies to a bounded continuous test of the entire future path. -/
theorem limitMarkov_compactError_bound {d : ℕ}
    (V L : Vec d → PathLaw d)
    (hV : @Measurable _ _ inferInstance (borel (PathLaw d)) V) (hL : Continuous L)
    (x : Vec d) (t : ℝ≥0) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ)
    (K : Set (Vec d)) (hK : IsCompact K) (B : ℝ) (hB : 0 ≤ B)
    (hlocal : ∀ y ∈ K,
      ‖(∫ u, F u ∂(V y).toMeasure) - ∫ u, F u ∂(L y).toMeasure‖ ≤ B) :
    ‖∫ w, Xi w * ((∫ u, F u ∂(V (w t)).toMeasure) -
      ∫ u, F u ∂(L (w t)).toMeasure) ∂(V x).toMeasure‖ ≤
      ‖Xi‖ * (B + 2 * ‖F‖ * ((V x).toMeasure {w | w t ∉ K}).toReal) := by
  let G (w : ContinuousPath (Vec d)) :=
    Xi w * ((∫ u, F u ∂(V (w t)).toMeasure) - ∫ u, F u ∂(L (w t)).toMeasure)
  let S := (ContinuousPath.eval t) ⁻¹' K
  have hS : MeasurableSet S :=
    hK.isClosed.measurableSet.preimage (ContinuousPath.continuous_eval t).measurable
  let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  have hGmeas : Measurable G := by
    have hE := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).measurable
    exact Xi.continuous.measurable.mul (((hE.comp hV).comp
      (ContinuousPath.continuous_eval t).measurable).sub
      ((hE.comp hL.measurable).comp (ContinuousPath.continuous_eval t).measurable))
  have hglobal (w : ContinuousPath (Vec d)) : ‖G w‖ ≤ ‖Xi‖ * (2 * ‖F‖) := by
    rw [show G w = _ from rfl, norm_mul]
    refine mul_le_mul (Xi.norm_coe_le_norm _) ?_ (norm_nonneg _) (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul]
    exact add_le_add (norm_pathLaw_integral_le _ _) (norm_pathLaw_integral_le _ _)
  have hG : Integrable G (V x).toMeasure :=
    Integrable.of_bound hGmeas.aestronglyMeasurable _ (ae_of_all _ hglobal)
  have h := markov_integral_split_bound (V x).toMeasure hS hG
    (mul_nonneg (norm_nonneg Xi) hB) (fun w hw => by
      rw [show G w = _ from rfl, norm_mul]
      exact mul_le_mul (Xi.norm_coe_le_norm _) (hlocal (w t) hw)
        (norm_nonneg _) (norm_nonneg _)) (fun w _ => hglobal w)
  change _ ≤ ‖Xi‖ * B + ‖Xi‖ * (2 * ‖F‖) *
    ((V x).toMeasure {w | w t ∉ K}).toReal at h
  simpa only [mul_add, mul_assoc] using h

/-- Tightness of the viscous laws at a fixed start yields a compact set
containing the time-t positions with uniformly high probability. -/
theorem viscous_compact_time_tail {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma}
    (hT : viscousTightFromCompacts hd hg j) (x : Vec d) (t : ℝ≥0)
    (η : ℝ) (hη : 0 < η) :
    ∃ K : Set (Vec d), IsCompact K ∧ ∀ nu : Ioi (0 : ℝ), nu.1 ≤ 1 →
      ((Viscous.livePathLawFor hd hg j nu x).toMeasure {w | w t ∉ K}).toReal ≤ η := by
  obtain ⟨C, hC, hbound⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (hT {x} isCompact_singleton) (ENNReal.ofReal η) (ENNReal.ofReal_pos.mpr hη)
  refine ⟨ContinuousPath.eval t '' C, hC.image (ContinuousPath.continuous_eval t), ?_⟩
  intro nu hnu
  let μ := (Viscous.livePathLawFor hd hg j nu x).toMeasure
  have hs : {w | w t ∉ ContinuousPath.eval t '' C} ⊆ Cᶜ := by
    intro w hw hmem
    exact hw ⟨w, hmem, rfl⟩
  have h := (measure_mono (μ := μ) hs).trans (hbound μ ⟨nu, hnu, x, rfl, rfl⟩)
  simpa only [ENNReal.toReal_ofReal hη.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- The expected transition replacement error tends to zero as viscosity decreases. -/
theorem limitMarkov_compactError_tendsto {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma} {L : Vec d → PathLaw d}
    (hfixed : isSelectedPathLaw hd hg j L) (hmoving : selectedFromMovingStarts hd hg j L)
    (hT : viscousTightFromCompacts hd hg j)
    (x : Vec d) (t : ℝ≥0) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ) :
    Tendsto (fun nu : Ioi (0 : ℝ) =>
      ∫ w, Xi w * ((∫ u, F u ∂(Viscous.livePathLawFor hd hg j nu (w t)).toMeasure) -
        ∫ u, F u ∂(L (w t)).toMeasure) ∂(Viscous.livePathLawFor hd hg j nu x).toMeasure)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  let V := Viscous.livePathLawFor hd hg j
  have hL := continuous_selected_of_moving hd hg hfixed hmoving
  rw [Metric.tendsto_nhds]
  intro eps heps
  let a := eps / (2 * (‖Xi‖ + 1))
  let b := a / (2 * ‖F‖ + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨K, hK, htail⟩ := viscous_compact_time_tail hd hg hT x t b hb
  obtain ⟨delta, hdelta, hlocal⟩ := limitUniformPathTest hd hg hfixed hmoving F K hK a ha
  have hnu : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  filter_upwards [hnu.eventually_lt_const hdelta,
    hnu.eventually_lt_const (zero_lt_one : (0 : ℝ) < 1)] with nu hn hn'
  rw [dist_zero_right]
  have hV : @Measurable _ _ inferInstance (borel (PathLaw d)) (V nu) := by
    exact (Viscous.measurable_uncurry_viscousPathLaw hd hg nu).comp
      (measurable_const.prodMk measurable_id)
  refine (limitMarkov_compactError_bound (V nu) L hV hL x t Xi F K hK a ha.le
    (fun y hy => by rw [Real.norm_eq_abs]; exact (hlocal nu hn y hy).le)).trans_lt ?_
  have htail' : 2 * ‖F‖ * ((V nu x).toMeasure {w | w t ∉ K}).toReal ≤ a := by
    calc
      _ ≤ 2 * ‖F‖ * b := mul_le_mul_of_nonneg_left (htail nu hn'.le) (by positivity)
      _ ≤ (2 * ‖F‖ + 1) * b := mul_le_mul_of_nonneg_right (by linarith) hb.le
      _ = a := by dsimp [b]; field_simp
  calc
    _ ≤ ‖Xi‖ * (a + a) :=
      mul_le_mul_of_nonneg_left (add_le_add_right htail' a) (norm_nonneg _)
    _ < (‖Xi‖ + 1) * (a + a) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = eps := by dsimp [a]; field_simp; ring

end SpontaneousStochasticity.Markov
