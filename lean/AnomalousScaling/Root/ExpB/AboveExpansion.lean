module

public import AnomalousScaling.Root.Algebra.Expansion
import AnomalousScaling.Root.Algebra.Calculus
import AnomalousScaling.Root.ExpB.WeightedSum
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # Summing the affine bounds of the finitely many near cubes above the root (07:338) -/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root.Algebra.Expansion

/-- A finite maximum of affine majorants is bounded by the sum of those majorants.
Their expansions keep the original pure indices together with the degree-zero index. -/
theorem exists_affine_iSup {Ω Atom I : Type*} {m : MeasurableSpace Ω}
    [Fintype I] {ι : I → Type*} [∀ i, Countable (ι i)]
    {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ]
    {outside : MeasurableSpace Ω} (hout : outside ≤ m)
    {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}
    {X Z : I → Ω → ℝ≥0∞}
    (E : ∀ i, Expansion (ι i) μ outside countExp error (X i))
    (a b : ℝ≥0∞) (hZ : ∀ i ω, Z i ω ≤ a + b * X i ω)
    (P : PureIndex Atom → Prop) (hzero : P ⟨0, []⟩) (hE : ∀ i j, P ((E i).index j)) :
    ∃ F : Expansion (Σ i, Unit ⊕ ι i) μ outside countExp error (fun ω ↦ ⨆ i, Z i ω),
      (∀ j, P (F.index j)) ∧ ∀ CX prof (q : ℝ), 0 < q →
        F.norm CX prof (ENNReal.ofReal q) ≤ ∑ i, (a + b * (E i).norm CX prof (ENNReal.ofReal q)) := by
  let A := Expansion.ofOutside (outside := outside) (μ := μ) (countExp := countExp) (error := error)
    (Y := fun _ ↦ a) measurable_const
  let G (i : I) := A.add ((E i).mulOutside (Z := fun _ ↦ b) measurable_const)
  have hy : ∀ᵐ ω ∂μ, (⨆ i, Z i ω) ≤ ∑' i, (1 : ℝ≥0∞) * (a + b * X i ω) :=
    ae_of_all _ fun ω ↦ iSup_le fun i ↦ (hZ i ω).trans (by
      simp only [one_mul]
      exact ENNReal.le_tsum (f := fun j ↦ a + b * X j ω) i)
  obtain ⟨F, hF, hn⟩ := exists_weightedSum hout G (fun _ ↦ 1) hy
  refine ⟨F, ?_, ?_⟩
  · rintro ⟨i, _ | j⟩
    · rw [hF]
      exact hzero
    · rw [hF]
      exact hE i j
  · intro CX prof q hq
    have ha : A.norm CX prof (ENNReal.ofReal q) = a := by
      rw [norm_ofOutside, eLpNorm_const a (by simp [hq]) (IsProbabilityMeasure.ne_zero _)]
      simp
    rw [hn CX prof q hq, tsum_fintype]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [one_mul, G, norm_add, ha]
    exact add_le_add_right ((E i).norm_mulOutside_const_le hout b CX prof (ENNReal.ofReal q)) a

end AnomalousScaling.Root.Algebra.Expansion
