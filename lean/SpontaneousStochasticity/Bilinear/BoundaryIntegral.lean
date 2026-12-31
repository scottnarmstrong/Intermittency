module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The weighted boundary integral on an almost-everywhere finite cover -/

public section

namespace SpontaneousStochasticity.Bilinear

open MeasureTheory Set

/-- Sum the absolute local integrals over the boundary cover. Tile faces
may be excluded from the cover, as their volume is zero. -/
theorem bilinear_boundary_integral_le {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} {H : Set X} (hH : MeasurableSet H)
    {T : ι → Set X} (hT : ∀ i, MeasurableSet (T i))
    (hcover : ∀ᵐ x ∂μ, x ∈ H → ∃ i, x ∈ T i)
    {p w : X → ℝ} (hp : Integrable p μ) (hw : Measurable w)
    (hw₀ : ∀ x ∈ H, 0 ≤ w x) (hw₁ : ∀ x ∈ H, w x ≤ 1) :
    |∫ x in H, w x * p x ∂μ| ≤ ∑ i, ∫ x in T i, |p x| ∂μ := by
  classical
  let g (i : ι) := (T i).indicator (fun x => |p x|)
  have hg (i : ι) : Integrable (g i) μ := hp.abs.indicator (hT i)
  have hc : ∀ᵐ x ∂μ, H.indicator (fun y => |w y * p y|) x ≤ ∑ i, g i x := by
    filter_upwards [hcover] with x hx
    have hnon (i : ι) : 0 ≤ g i x :=
      indicator_nonneg (fun _ _ => abs_nonneg _) _
    by_cases h : x ∈ H
    · obtain ⟨i, hi⟩ := hx h
      rw [indicator_of_mem h, abs_mul, abs_of_nonneg (hw₀ x h)]
      calc
        w x * |p x| ≤ |p x| := mul_le_of_le_one_left (abs_nonneg _) (hw₁ x h)
        _ = g i x := (indicator_of_mem hi (fun y => |p y|)).symm
        _ ≤ ∑ j, g j x := Finset.single_le_sum (fun j _ => hnon j) (Finset.mem_univ _)
    · rw [indicator_of_notMem h]
      exact Finset.sum_nonneg fun i _ => hnon i
  have hpw : Integrable (fun x => w x * p x) (μ.restrict H) := by
    refine (hp.restrict (s := H)).abs.mono'
      (hw.aestronglyMeasurable.mul hp.restrict.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hH] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw₀ x hx)]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw₁ x hx)
  calc
    _ ≤ ∫ x in H, |w x * p x| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ.restrict H) (fun x => w x * p x))
    _ = ∫ x, H.indicator (fun y => |w y * p y|) x ∂μ := (integral_indicator hH).symm
    _ ≤ ∫ x, ∑ i, g i x ∂μ :=
      integral_mono_ae ((integrable_indicator_iff hH).2 hpw.abs)
        (integrable_finsetSum Finset.univ fun i _ => hg i) hc
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hg i)]
      exact Finset.sum_congr rfl fun i _ => integral_indicator (hT i)

end SpontaneousStochasticity.Bilinear
