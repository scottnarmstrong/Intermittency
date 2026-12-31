module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Integrating the second copy

The slope difference in Step 5 does not depend on the second copy. Taking
the fourth mean in that copy preserves the pathwise bound by Minkowski.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

variable {Ω U V : Type*} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]

private theorem os5_eLpNorm_four {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    eLpNorm f 4 μ = (∫⁻ x, f x ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat]
  simp only [enorm_eq_self]

/-- Fourth means over the second copy of the centred part and remainder give a
pointwise bound for the difference on the single-copy space, almost everywhere. -/
theorem oneShell_second_copy_le {μ : Measure Ω} {ν : Measure U} {ρ : Measure V}
    [IsProbabilityMeasure ρ] [SFinite ν]
    {D : Ω × U → ℝ≥0∞} {c r : Ω × U × V → ℝ≥0∞}
    (hc : Measurable c) (hr : Measurable r)
    (h : ∀ᵐ z ∂μ.prod (ν.prod ρ), D (z.1, z.2.1) ≤ c z + r z) :
    D ≤ᵐ[μ.prod ν] fun z ↦ (∫⁻ v, c (z.1, z.2, v) ^ (4 : ℝ) ∂ρ) ^ (1 / 4 : ℝ) +
      (∫⁻ v, r (z.1, z.2, v) ^ (4 : ℝ) ∂ρ) ^ (1 / 4 : ℝ) := by
  have h' := (measurePreserving_prodAssoc μ ν ρ).quasiMeasurePreserving.ae h
  have hh : ∀ᵐ z ∂μ.prod ν, ∀ᵐ v ∂ρ, D z ≤ c (z.1, z.2, v) + r (z.1, z.2, v) :=
    Measure.ae_ae_of_ae_prod h' 
  filter_upwards [hh] with z hz
  have hmk : Measurable fun v : V ↦ (z.1, z.2, v) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hc' : Measurable fun v ↦ c (z.1, z.2, v) := hc.comp hmk
  have hr' : Measurable fun v ↦ r (z.1, z.2, v) := hr.comp hmk
  rw [← os5_eLpNorm_four (μ := ρ) hc', ← os5_eLpNorm_four (μ := ρ) hr']
  have hconst : eLpNorm (fun _ : V ↦ D z) 4 ρ = D z := by
    rw [os5_eLpNorm_four (μ := ρ) measurable_const, lintegral_const, measure_univ, mul_one]
    simpa only [one_div] using ENNReal.rpow_rpow_inv (by norm_num : (4 : ℝ) ≠ 0) (D z)
  calc
    D z = eLpNorm (fun _ : V ↦ D z) 4 ρ := hconst.symm
    _ ≤ eLpNorm ((fun v ↦ c (z.1, z.2, v)) + fun v ↦ r (z.1, z.2, v)) 4 ρ :=
      eLpNorm_mono_enorm_ae (f := fun _ : V ↦ D z) aestronglyMeasurable_const
        (by simpa only [Pi.add_apply, enorm_eq_self] using hz)
    _ ≤ _ := eLpNorm_add_le (by norm_num)

/-- The ordinary fourth moment is preserved when the second-copy fourth mean
is taken first. -/
theorem oneShell_second_copy_eLpNorm {μ : Measure Ω} {ν : Measure U} {ρ : Measure V}
    [SFinite ν] [SFinite ρ] {f : Ω × U × V → ℝ≥0∞} (hf : Measurable f) :
    eLpNorm (fun z : Ω × U ↦ (∫⁻ v, f (z.1, z.2, v) ^ (4 : ℝ) ∂ρ) ^ (1 / 4 : ℝ))
        4 (μ.prod ν) =
      eLpNorm f 4 (μ.prod (ν.prod ρ)) := by
  let e := MeasurableEquiv.prodAssoc (α := Ω) (β := U) (γ := V)
  have hm : Measurable fun q : (Ω × U) × V ↦ f (q.1.1, q.1.2, q.2) ^ (4 : ℝ) :=
    (hf.comp e.measurable).pow_const _
  rw [os5_eLpNorm_four ((hm.lintegral_prod_right' (ν := ρ)).pow_const (1 / 4 : ℝ)),
    os5_eLpNorm_four hf]
  simp only [one_div, ENNReal.rpow_inv_rpow (by norm_num : (4 : ℝ) ≠ 0)]
  rw [← lintegral_prod _ hm.aemeasurable]
  congr 1
  exact (measurePreserving_prodAssoc μ ν ρ).lintegral_comp (hf.pow_const (4 : ℝ))

end AnomalousScaling.FirstOrder
