module

public import AnomalousScaling.Root.Algebra.Expansion
import AnomalousScaling.Root.Moments.Weights

/-! # Countable weighted sums of expansions -/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root.Algebra.Expansion

/-- Concatenate the expansions of the summands, multiplying each coefficient
by its deterministic weight. The resulting expansion also dominates any
almost-sure lower bound for the weighted sum. -/
theorem exists_weightedSum {Ω Atom I : Type*} {m : MeasurableSpace Ω}
    [Countable I] {ι : I → Type*} [∀ i, Countable (ι i)]
    {μ : @Measure Ω m} {outside : MeasurableSpace Ω} (hout : outside ≤ m)
    {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}
    {X : I → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (E : ∀ i, Expansion (ι i) μ outside countExp error (X i))
    (w : I → ℝ≥0∞) (hy : ∀ᵐ ω ∂μ, Y ω ≤ ∑' i, w i * X i ω) :
    ∃ F : Expansion (Σ i, ι i) μ outside countExp error Y,
      (∀ j, F.index j = (E j.1).index j.2) ∧
      ∀ CX prof (q : ℝ), 0 < q →
        F.norm CX prof (ENNReal.ofReal q) = ∑' i, w i * (E i).norm CX prof (ENNReal.ofReal q) := by
  refine ⟨⟨fun j ω ↦ w j.1 * (E j.1).coeff j.2 ω,
    fun j ↦ ((E j.1).measurable_coeff j.2).const_mul _, fun j ↦ (E j.1).index j.2, ?_⟩,
    fun _ ↦ rfl, ?_⟩
  · filter_upwards [hy, ae_all_iff.2 fun i ↦ (E i).dominates] with ω hw hω
    refine hw.trans ?_
    rw [ENNReal.tsum_sigma']
    refine ENNReal.tsum_le_tsum fun i ↦ ?_
    simp only [mul_assoc, ENNReal.tsum_mul_left]
    exact mul_le_mul_right (hω i) _
  · intro CX prof q hq
    unfold norm
    rw [ENNReal.tsum_sigma']
    congr 1
    funext i
    change (∑' j, ((E i).index j).profile CX prof *
      eLpNorm (fun ω ↦ w i * (E i).coeff j ω) (ENNReal.ofReal q) μ) =
        w i * ∑' j, ((E i).index j).profile CX prof * eLpNorm ((E i).coeff j) (ENNReal.ofReal q) μ
    rw [← ENNReal.tsum_mul_left]
    congr 1
    funext j
    rw [@rootMoment_const_mul Ω m μ ((E i).coeff j)
      ((E i).measurable_coeff j |>.mono hout le_rfl) q hq (w i)]
    ac_rfl

end AnomalousScaling.Root.Algebra.Expansion
