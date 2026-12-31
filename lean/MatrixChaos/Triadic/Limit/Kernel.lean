module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral

/-! # Integrability of the spatial power kernel on bounded sets -/

public section

open MeasureTheory Set Metric

namespace MatrixChaos.Triadic

/-- A power singularity of exponent below the dimension has finite mass on pairs
in a bounded measurable set. -/
theorem integrable_triadic_power_kernel {d : ℕ} (hd : 1 ≤ d) {a : ℝ}
    (had : a < d) {S : Set (EuclideanSpace ℝ (Fin d))} (hSm : MeasurableSet S)
    (hSb : Bornology.IsBounded S) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (min ‖p.1 - p.2‖ 1) ^ (-a)) ((volume.restrict S).prod (volume.restrict S)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := volume.restrict S
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hSb.measure_lt_top.ne
  obtain ⟨R, _, hR⟩ := hSb.exists_pos_norm_lt
  let g (z : E) := (min ‖z‖ 1) ^ (-a)
  have hg : Measurable g := (measurable_id.norm.min measurable_const).pow_const _
  have hnonneg z : 0 ≤ g z := Real.rpow_nonneg (le_min (norm_nonneg _) zero_le_one) _
  let U : Set E := ball 0 (R + R)
  have hUm : MeasurableSet U := measurableSet_ball
  let G := U.indicator g
  have hGm : Measurable G := hg.indicator hUm
  have hG : Integrable G (volume : Measure E) := by
    have hrank : Module.finrank ℝ E = d := by simp [E]
    have hdim : 1 ≤ Module.finrank ℝ E := by rw [hrank]; exact hd
    have hexp : a < (Module.finrank ℝ E : ℝ) := by rw [hrank]; exact had
    have hb : IntegrableOn (fun z : E => ‖z‖ ^ (-a)) U :=
      integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) hdim hexp
        (.of_forall fun z => by rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
          one_mul]) (measurable_id.norm.pow_const _).aestronglyMeasurable
    have hconst : Integrable (fun _ : E => (1 : ℝ)) (volume.restrict U) :=
      integrableOn_const (measure_ball_lt_top.ne)
    apply (integrable_indicator_iff hUm).2
    refine (hb.add hconst).mono' hg.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg z), Pi.add_apply]
    by_cases hz : ‖z‖ ≤ 1
    · exact (show g z = ‖z‖ ^ (-a) by dsimp only [g]; rw [min_eq_left hz]).le.trans
        (le_add_of_nonneg_right zero_le_one)
    · dsimp only [g]
      rw [min_eq_right (le_of_not_ge hz), Real.one_rpow]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (norm_nonneg z) _)
  have hGn z : 0 ≤ G z := indicator_nonneg (fun z _ => hnonneg z) z
  have hshift (x : E) : MeasurePreserving (fun y : E => y - x) volume volume :=
    by simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure E) (-x))
  have hxy : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, g (x - y) = G (y - x) := by
    filter_upwards [self_mem_ae_restrict hSm] with x hx
    filter_upwards [self_mem_ae_restrict hSm] with y hy
    rw [show g (x - y) = g (y - x) by dsimp only [g]; rw [norm_sub_rev]]
    refine (indicator_of_mem (show y - x ∈ U from mem_ball_zero_iff.mpr ?_) _).symm
    exact (norm_sub_le _ _).trans_lt (add_lt_add (hR y hy) (hR x hx))
  have hi (x : E) : Integrable (fun y => G (y - x)) (volume : Measure E) :=
    (hshift x).integrable_comp_of_integrable hG
  have he (x : E) : ∫ y, G (y - x) = ∫ z, G z := by
    calc
      _ = ∫ z, G z ∂Measure.map (fun y : E => y - x) volume :=
        (integral_map (hshift x).measurable.aemeasurable hGm.aestronglyMeasurable).symm
      _ = _ := by rw [(hshift x).map_eq]
  have hgm : Measurable (fun p : E × E => g (p.1 - p.2)) :=
    hg.comp (measurable_fst.sub measurable_snd)
  refine (integrable_prod_iff hgm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [hxy] with x hx
    have hx' : (fun y => g (x - y)) =ᵐ[μ] fun y => G (y - x) := hx
    exact ((hi x).mono_measure Measure.restrict_le_self).congr hx'.symm
  · refine (integrable_const (∫ z, G z)).mono'
      hgm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards [hxy] with x hx
    simp only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
    rw [integral_congr_ae hx, ← he x, abs_of_nonneg (integral_nonneg fun y => hGn (y - x))]
    exact integral_mono_measure Measure.restrict_le_self (.of_forall fun y => hGn (y - x)) (hi x)

end MatrixChaos.Triadic
