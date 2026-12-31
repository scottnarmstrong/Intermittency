module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # A common almost sure subsequence (Section 10.3)

Source: `sections/10-typical.tex:82`. Countably many sequences converging to zero in `L¹` converge
to zero almost surely along one common subsequence. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Constancy

/-- Countably many sequences which tend to zero in `L¹` tend to zero almost surely along a common
subsequence. -/
theorem exists_common_subseq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → ℕ → Ω → ℝ≥0∞}
    (hf : ∀ m k, Measurable (f m k)) (h : ∀ m, Tendsto (fun k ↦ ∫⁻ ω, f m k ω ∂P) atTop (𝓝 0)) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ ∀ᵐ ω ∂P, ∀ m, Tendsto (fun k ↦ f m (n k) ω) atTop (𝓝 0) := by
  have hp (k : ℕ) : (0 : ℝ≥0∞) < 2⁻¹ ^ k := ENNReal.pow_pos (by simp) k
  obtain ⟨n, hn, hle⟩ := extraction_forall_of_eventually
    (P := fun k j ↦ ∀ m ∈ Finset.range (k + 1), ∫⁻ ω, f m j ω ∂P ≤ (2⁻¹ : ℝ≥0∞) ^ k) fun k ↦
      (Finset.eventually_all _).2 fun m _ ↦ (h m).eventually_le_const (hp k)
  refine ⟨n, hn, ae_all_iff.2 fun m ↦ ?_⟩
  have hsum : ∫⁻ ω, ∑' k, f m (n (k + m)) ω ∂P ≠ ∞ := by
    rw [lintegral_tsum fun k ↦ (hf m _).aemeasurable]
    refine ne_top_of_le_ne_top (b := ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k) (by simp) (ENNReal.tsum_le_tsum fun k ↦ ?_)
    exact (hle (k + m) m (Finset.mem_range.2 (by omega))).trans
      (pow_le_pow_of_le_one zero_le (by simp) (Nat.le_add_right k m))
  filter_upwards [ae_lt_top (Measurable.tsum fun k ↦ hf m _) hsum] with ω hω
  exact (tendsto_add_atTop_iff_nat m).1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)

end ScalarMultifractal.Constancy
