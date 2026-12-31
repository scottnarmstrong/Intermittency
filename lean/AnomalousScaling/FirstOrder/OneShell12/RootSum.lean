module

public import AnomalousScaling.Root.Algebra.Expansion
import AnomalousScaling.Root.Algebra.Calculus
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # The root expansion for the sum of remainders

AZ 13:287 uses the sum of the expansions of the separately resampled shell remainders,
with each coefficient multiplied by the same deterministic factor.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

open AnomalousScaling.Root.Algebra

/-- Concatenating the expansions of the upper shells preserves admissibility and adds the
bounds on their norms, with the factor `a = √γ` in AZ 13:287. -/
theorem exists_oneShell_sum_expansion {Ω Atom K ι : Type*} [mΩ : MeasurableSpace Ω]
    [Countable ι] {μ : Measure Ω} {outside : MeasurableSpace Ω} (hout : outside ≤ mΩ)
    {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞} (s : Finset K)
    {Y : K → Ω → ℝ≥0∞} (E : ∀ k : s, Expansion ι μ outside countExp error (Y k))
    {D aStar : ℕ} (hE : ∀ k i, ((E k).index i).Admissible D aStar)
    (a : ℝ≥0∞) (CX : ℝ) (radiusProfile : ℕ → ℝ≥0∞) (q : ℝ≥0∞) :
    ∃ T : Expansion (s × ι) μ outside countExp error (fun ω ↦ ∑ k : s, a * Y k ω),
      (∀ j, (T.index j).Admissible D aStar) ∧
        T.norm CX radiusProfile q ≤ ∑ k : s, a * (E k).norm CX radiusProfile q := by
  let F (k : s) := (E k).mulOutside (Z := fun _ ↦ a) measurable_const
  have he (f : s × ι → ℝ≥0∞) : (∑' j, f j) = ∑ k : s, ∑' i, f (k, i) := by
    rw [ENNReal.tsum_prod', tsum_fintype]
  let T : Expansion (s × ι) μ outside countExp error (fun ω ↦ ∑ k : s, a * Y k ω) :=
    { coeff := fun j ↦ (F j.1).coeff j.2
      measurable_coeff := fun j ↦ (F j.1).measurable_coeff j.2
      index := fun j ↦ (F j.1).index j.2
      dominates := by
        filter_upwards [ae_all_iff.2 (fun k : s ↦ (F k).dominates)] with ω hω
        rw [he]
        exact Finset.sum_le_sum fun k _ ↦ hω k }
  refine ⟨T, fun j ↦ hE j.1 j.2, ?_⟩
  rw [Expansion.norm, he]
  exact Finset.sum_le_sum fun k _ ↦
    (E k).norm_mulOutside_const_le hout a CX radiusProfile q

end AnomalousScaling.FirstOrder
