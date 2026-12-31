module

public import IntermittentField.Exponents.Replacement.Cover.Index

/-!
# Sums over the cubes of `𝒯`

The overlap multiplicity of Lemma 8.3 for real integrands, and Cauchy–Schwarz for sums of square roots.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- `∑_T ∫_T h ≤ 3^d ∫_𝒜 h` for a nonnegative integrable `h`. -/
theorem exrepl_sum_integral_le (x₀ : Vec d) (i : ℤ) {h : Vec d → ℝ} (h0 : ∀ x, 0 ≤ h x)
    (hi : IntegrableOn h (exreplAnnulus x₀ i)) :
    ∑ k ∈ exreplIdxFin d, ∫ x in cube (exreplCentre x₀ i k) (i - 2), h x ≤
      3 ^ d * ∫ x in exreplAnnulus x₀ i, h x := by
  have hmeas : AEMeasurable (fun x ↦ ENNReal.ofReal (h x)) (volume.restrict (exreplAnnulus x₀ i)) :=
    hi.1.aemeasurable.ennreal_ofReal
  have key := exrepl_sum_lintegral_le x₀ i hmeas
  have hT : ∀ k ∈ exreplIdxFin d, ENNReal.ofReal (∫ x in cube (exreplCentre x₀ i k) (i - 2), h x) =
      ∫⁻ x in cube (exreplCentre x₀ i k) (i - 2), ENNReal.ofReal (h x) := fun k hk ↦
    ofReal_integral_eq_lintegral_ofReal
      (hi.mono_set (exreplCube_subset_annulus x₀ i (mem_exreplIdxFin.1 hk))) (ae_of_all _ h0)
  rw [Finset.sum_congr rfl fun k hk ↦ (hT k hk).symm, ← ENNReal.ofReal_sum_of_nonneg
    fun k _ ↦ integral_nonneg h0, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ h0)] at key
  have h3 : (3 : ℝ≥0∞) ^ d = ENNReal.ofReal (3 ^ d) := by
    rw [ENNReal.ofReal_pow (by norm_num)]; simp
  rw [h3, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg h0))] at key
  exact key

/-- Cauchy–Schwarz: `∑ √E_k ≤ √(#s ∑ E_k)`. -/
theorem exrepl_sum_sqrt_le {ι : Type*} (s : Finset ι) (E : ι → ℝ) (hE : ∀ k, 0 ≤ E k) :
    ∑ k ∈ s, √(E k) ≤ √(s.card * ∑ k ∈ s, E k) := by
  refine Real.le_sqrt_of_sq_le ?_
  refine (sq_sum_le_card_mul_sum_sq (s := s) (f := fun k ↦ √(E k))).trans_eq ?_
  simp only [Real.sq_sqrt (hE _)]

end IntermittentField
