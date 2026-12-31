module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Splitting the bilinear integral over interior cells and the boundary layer -/

public section

namespace SpontaneousStochasticity.Bilinear

open MeasureTheory Set
open scoped BigOperators

/-- Integrating a finite family of weights whose sum is one off the boundary
layer leaves a residual supported in the layer (sections/06-rate.tex:354–358). -/
theorem bilinear_split_integral {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (Z : Finset ι) (H : Set X) (hH : MeasurableSet H) (p : X → ℝ)
    (hp : Integrable p μ) (Q : ι → Set X) (χ : ι → X → ℝ)
    (hQ : ∀ i ∈ Z, MeasurableSet (Q i))
    (hχ : ∀ i ∈ Z, Integrable (fun x => χ i x * p x) μ)
    (hsupp : ∀ i ∈ Z, ∀ x ∉ Q i, χ i x = 0)
    (hcover : ∀ x ∉ H, ∑ i ∈ Z, χ i x = 1) :
    (∫ x, p x ∂μ) =
      (∫ x in H, (1 - ∑ i ∈ Z, χ i x) * p x ∂μ) +
        ∑ i ∈ Z, ∫ x in Q i, χ i x * p x ∂μ := by
  classical
  let S (x : X) := ∑ i ∈ Z, χ i x * p x
  have hS : Integrable S μ := integrable_finsetSum Z hχ
  have hr (x : X) : p x - S x = (1 - ∑ i ∈ Z, χ i x) * p x := by
    rw [sub_mul, one_mul, Finset.sum_mul]
  have hR : Integrable (fun x => (1 - ∑ i ∈ Z, χ i x) * p x) μ :=
    (hp.sub hS).congr (Filter.Eventually.of_forall hr)
  have he (x : X) : p x = H.indicator (fun y => (1 - ∑ i ∈ Z, χ i y) * p y) x + S x := by
    by_cases hx : x ∈ H
    · rw [indicator_of_mem hx, ← hr, sub_add_cancel]
    · have hSx : S x = p x := by
        rw [show S x = (∑ i ∈ Z, χ i x) * p x from (Finset.sum_mul ..).symm,
          hcover x hx, one_mul]
      rw [indicator_of_notMem hx, zero_add, hSx]
  conv_lhs => arg 2; ext x; rw [he x]
  rw [integral_add (hR.indicator hH) hS, integral_indicator hH]
  congr 1
  rw [show (∫ x, S x ∂μ) = ∑ i ∈ Z, ∫ x, χ i x * p x ∂μ from
    integral_finsetSum Z hχ]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← integral_indicator (hQ i hi)]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ Q i
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, hsupp i hi x hx, zero_mul]

end SpontaneousStochasticity.Bilinear
