module

public import Mathlib.MeasureTheory.Function.Holder

/-! # Measurability of weighted `L²` pairings

For a bounded weight `f` and two strongly measurable families `u, v` of `L²` classes on a finite
measure space, `ω ↦ ∫ f u(ω) v(ω)` is measurable: it is a continuous bilinear function of
`(u ω, v ω)` (Hölder).
-/

public section

open MeasureTheory ENNReal

namespace IntermittentField

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {μ : Measure α}

theorem ivuniq_measurable_pairing {f : α → ℝ} (hf : MemLp f ∞ μ) {u v : Ω → Lp ℝ 2 μ}
    (hu : StronglyMeasurable u) (hv : StronglyMeasurable v) :
    Measurable fun ω ↦ ∫ x, f x * (u ω x * v ω x) ∂μ := by
  let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let Λ : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ :=
    (B.lpPairing μ 2 2).comp (B.holderL μ ∞ 2 2 (hf.toLp f))
  have h (ω) : Λ (u ω) (v ω) = ∫ x, f x * (u ω x * v ω x) ∂μ := by
    simp only [Λ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral,
      ContinuousLinearMap.holderL_apply_apply]
    refine integral_congr_ae ?_
    filter_upwards [B.coeFn_holder (r := 2) (hf.toLp f) (u ω), hf.coeFn_toLp] with x h1 h2
    rw [h1, h2]
    simp [B, mul_assoc]
  simp only [← h]
  exact (Λ.continuous₂.comp_stronglyMeasurable (hu.prodMk hv)).measurable

end IntermittentField
