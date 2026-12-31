module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average

/-! # `L²` norm helpers for the Gram matrix of the oscillations

The square of the `L²` norm as an integral, the triangle inequality in real form, and the fact
that subtracting the mean does not increase the `L²` norm of a function on a finite measure space. -/

public section

namespace QuenchedIntermittency.Flat

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- The squared `L²` norm is the integral of the square. -/
theorem qigram_eLpNorm_sq (f : α → ℝ) (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  have h1 : ‖hf.toLp f‖ = (eLpNorm f 2 μ).toReal := Lp.norm_toLp f hf
  rw [← h1, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, sq]

/-- The triangle inequality for the `L²` norm, in real form. -/
theorem qigram_eLpNorm_sub_le (f g : α → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (eLpNorm (f - g) 2 μ).toReal ≤ (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal := by
  rw [← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_sub_le one_le_two)

/-- Subtracting the mean does not increase the `L²` norm: `‖f - ⨍f‖ ≤ ‖f‖`, on a set `s` of
positive finite measure. -/
theorem qigram_eLpNorm_sub_average_le (s : Set α) (hs0 : μ s ≠ 0) (hs : μ s ≠ ⊤)
    (f : α → ℝ) (hf : MemLp f 2 (μ.restrict s)) :
    (eLpNorm (fun x ↦ f x - ⨍ y in s, f y ∂μ) 2 (μ.restrict s)).toReal ≤
      (eLpNorm f 2 (μ.restrict s)).toReal := by
  have hlt : μ s < ⊤ := lt_top_iff_ne_top.2 hs
  have hfin : IsFiniteMeasure (μ.restrict s) := ⟨by simpa [Measure.restrict_apply_univ] using hlt⟩
  set A := ⨍ y in s, f y ∂μ with hA
  have hm : 0 < (μ s).toReal := ENNReal.toReal_pos hs0 hs
  have hint : ∫ y in s, f y ∂μ = (μ s).toReal * A := by
    rw [hA, setAverage_eq]
    simp [Measure.real, hm.ne']
  have hf1 : Integrable f (μ.restrict s) := hf.integrable one_le_two
  have hg : MemLp (fun x ↦ f x - A) 2 (μ.restrict s) := hf.sub (memLp_const A)
  have hsq : ∫ x in s, (f x - A) ^ 2 ∂μ = ∫ x in s, f x ^ 2 ∂μ - (μ s).toReal * A ^ 2 := by
    have : (fun x ↦ (f x - A) ^ 2) = fun x ↦ f x ^ 2 - (2 * A) * f x + A ^ 2 := by
      ext x; ring
    have i1 : Integrable (fun x ↦ (2 * A) * f x) (μ.restrict s) := hf1.const_mul _
    have i2 : Integrable (fun x ↦ f x ^ 2 - (2 * A) * f x) (μ.restrict s) :=
      hf.integrable_sq.sub i1
    rw [this, integral_add i2 (integrable_const _), integral_sub hf.integrable_sq i1,
      integral_const_mul, hint]
    simp [Measure.real]
    ring
  have h1 := qigram_eLpNorm_sq _ hg
  have h2 := qigram_eLpNorm_sq _ hf
  have h3 : (eLpNorm (fun x ↦ f x - A) 2 (μ.restrict s)).toReal ^ 2 ≤
      (eLpNorm f 2 (μ.restrict s)).toReal ^ 2 := by
    rw [h1, h2, hsq]
    have : 0 ≤ (μ s).toReal * A ^ 2 := by positivity
    linarith
  exact (sq_le_sq₀ ENNReal.toReal_nonneg ENNReal.toReal_nonneg).1 h3

end QuenchedIntermittency.Flat
