module

public import IntermittentField.Corollaries.DissPair.Avg
import IntermittentField.Genealogy.Descent.Average

/-! # Linear estimates for cell averages and for `E[uv] - E[w²]` -/

public section

open MeasureTheory AnomalousScaling Homogenization

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- A pointwise linear bound passes to the cell averages. -/
theorem dpair_cellAvg_abs_le {S : Set (Fin d → ℤ)} (hS : S.Finite) {F p q W : S → ℝ}
    {c₁ c₂ c₃ : ℝ} (h : ∀ y, |F y| ≤ c₁ * p y + c₂ * q y + c₃ * W y) :
    |cellAvg S F| ≤ c₁ * cellAvg S p + c₂ * cellAvg S q + c₃ * cellAvg S W := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card]
  have hc : (0 : ℝ) ≤ Fintype.card S := Nat.cast_nonneg _
  rw [abs_div, abs_of_nonneg hc]
  have h1 : |∑ y, F y| ≤ ∑ y, (c₁ * p y + c₂ * q y + c₃ * W y) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ h y)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum] at h1
  calc |∑ y, F y| / Fintype.card S ≤ _ / (Fintype.card S : ℝ) := div_le_div_of_nonneg_right h1 hc
    _ = _ := by ring

theorem dpair_cellAvg_sub {S : Set (Fin d → ℤ)} (hS : S.Finite) (f g : S → ℝ) :
    cellAvg S (fun y ↦ f y - g y) = cellAvg S f - cellAvg S g := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  simp only [cellAvg, finsum_eq_sum_of_fintype, Finset.sum_sub_distrib, sub_div]

theorem dpair_cellAvg_const_mul {S : Set (Fin d → ℤ)} (hS : S.Finite) (c : ℝ) (f : S → ℝ) :
    cellAvg S (fun y ↦ c * f y) = c * cellAvg S f :=
  gndesc_cellAvg_const_mul hS c f

theorem dpair_cellAvg_finset_sum {S : Set (Fin d → ℤ)} (hS : S.Finite) {ι : Type*} (s : Finset ι)
    (g : ι → S → ℝ) (c : ℝ) :
    cellAvg S (fun y ↦ (∑ p ∈ s, g p y) / c) = (∑ p ∈ s, cellAvg S (g p)) / c := by
  have := hS.to_subtype
  have := Fintype.ofFinite S
  simp only [cellAvg, finsum_eq_sum_of_fintype, ← Finset.sum_div]
  rw [Finset.sum_comm (s := Finset.univ) (t := s) (f := fun y p ↦ g p y)]
  ring

theorem dpair_cellAvg_mono {S : Set (Fin d → ℤ)} (hS : S.Finite) {f g : S → ℝ}
    (h : ∀ y, f y ≤ g y) : cellAvg S f ≤ cellAvg S g :=
  gndesc_cellAvg_mono hS h

theorem dpair_cellAvg_nonneg {S : Set (Fin d → ℤ)} (hS : S.Finite) {f : S → ℝ}
    (h : ∀ y, 0 ≤ f y) : 0 ≤ cellAvg S f := by
  simpa [cellAvg] using gndesc_cellAvg_mono hS (f := fun _ ↦ (0 : ℝ)) h

section Prob

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u v w : Ω → ℝ}

theorem dpair_integrable_mul (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hu2 : Integrable (fun ω ↦ u ω ^ 2) μ) (hv2 : Integrable (fun ω ↦ v ω ^ 2) μ) :
    Integrable (fun ω ↦ u ω * v ω) μ := by
  refine Integrable.mono' ((hu2.add hv2).div_const 2) (hu.mul hv).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u ω + v ω), sq_nonneg (u ω - v ω)]

theorem dpair_integrable_sub_sq (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hu2 : Integrable (fun ω ↦ u ω ^ 2) μ) (hv2 : Integrable (fun ω ↦ v ω ^ 2) μ) :
    Integrable (fun ω ↦ (u ω - v ω) ^ 2) μ := by
  refine Integrable.mono' ((hu2.const_mul 2).add (hv2.const_mul 2))
    ((hu.sub hv).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith [sq_nonneg (u ω + v ω)]

/-- `|E[uv] - E[w²]|` in terms of `E(u-w)²`, `E(v-w)²` and `E w²`. -/
theorem dpair_mul_sub_bound (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hw : AEMeasurable w μ) (hu2 : Integrable (fun ω ↦ u ω ^ 2) μ)
    (hv2 : Integrable (fun ω ↦ v ω ^ 2) μ) (hw2 : Integrable (fun ω ↦ w ω ^ 2) μ) {θ : ℝ}
    (hθ : 0 < θ) :
    |∫ ω, u ω * v ω ∂μ - ∫ ω, w ω ^ 2 ∂μ| ≤
      1 / (2 * θ) * ∫ ω, (u ω - w ω) ^ 2 ∂μ + (θ + 1 / (2 * θ)) * ∫ ω, (v ω - w ω) ^ 2 ∂μ +
        3 * θ / 2 * ∫ ω, w ω ^ 2 ∂μ := by
  have h := dpair_integral_mul_sub_le hu hv hw hu2 hv2 hw2 hθ
  have hvw := dpair_integrable_sub_sq hv hw hv2 hw2
  have hQ : ∫ ω, v ω ^ 2 ∂μ ≤ 2 * ∫ ω, (v ω - w ω) ^ 2 ∂μ + 2 * ∫ ω, w ω ^ 2 ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hvw.const_mul 2)
      (hw2.const_mul 2)]
    exact integral_mono hv2 ((hvw.const_mul 2).add (hw2.const_mul 2)) fun ω ↦ by
      simp only; nlinarith [sq_nonneg (v ω - 2 * w ω)]
  refine h.trans ?_
  have h2θ : 0 < 2 * θ := by positivity
  have e : ((∫ ω, (u ω - w ω) ^ 2 ∂μ) + ∫ ω, (v ω - w ω) ^ 2 ∂μ) / (2 * θ) =
      1 / (2 * θ) * ∫ ω, (u ω - w ω) ^ 2 ∂μ + 1 / (2 * θ) * ∫ ω, (v ω - w ω) ^ 2 ∂μ := by
    field_simp
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hQ (show 0 ≤ θ / 2 by positivity)]

end Prob

end

end IntermittentField
