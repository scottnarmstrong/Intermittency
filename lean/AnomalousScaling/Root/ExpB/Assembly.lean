module

public import AnomalousScaling.Root.Algebra.Expansion
import AnomalousScaling.Root.Algebra.Calculus
import AnomalousScaling.Root.ExpB.Collection
import AnomalousScaling.Root.ExpB.WeightedSum
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # The single cubic for the inverse-ellipticity series (07:346–348) -/

public section

open MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Root.Algebra.Expansion

/-- A weighted sum of expansions in one base factor, plus one, can be
collected into the four powers of that factor. -/
theorem exists_weighted_cubic {Ω Atom I : Type*} {m : MeasurableSpace Ω}
    [Countable I] {ι : I → Type*} [∀ i, Countable (ι i)]
    {μ : @Measure Ω m} [@IsProbabilityMeasure Ω m μ]
    {outside : MeasurableSpace Ω} (hout : outside ≤ m)
    {countExp : Ω → ℝ≥0∞} {error : Atom × ℕ → Ω → ℝ≥0∞}
    {X : I → Ω → ℝ≥0∞} {Y : Ω → ℝ≥0∞}
    (E : ∀ i, Expansion (ι i) μ outside countExp error (X i))
    (w : I → ℝ≥0∞) (hy : ∀ᵐ ω ∂μ, Y ω ≤ 1 + ∑' i, w i * X i ω)
    (atom : Atom)
    (hE : ∀ i j, (E i |>.index j).rate = 0 ∧
      ∃ n ≤ 3, (E i |>.index j).factors = List.replicate n (atom, 0)) :
    ∃ F : Expansion (Fin 4) μ outside countExp error Y,
      (∀ j, F.index j = ⟨0, List.replicate j.val (atom, 0)⟩) ∧
      ∀ CX prof (q : ℝ), 1 ≤ q →
        F.norm CX prof (ENNReal.ofReal q) ≤ 1 + ∑' i, w i * (E i).norm CX prof (ENNReal.ofReal q) := by
  obtain ⟨G, hG, hn⟩ := exists_weightedSum hout E w
    (Y := fun ω ↦ ∑' i, w i * X i ω) (ae_of_all _ fun _ ↦ le_rfl)
  let A := Expansion.ofOutside (outside := outside) (μ := μ) (countExp := countExp)
    (error := error) (Y := fun _ ↦ 1) measurable_const
  let S := A.add G
  let H : Expansion (Unit ⊕ Σ i, ι i) μ outside countExp error Y :=
    ⟨S.coeff, S.measurable_coeff, S.index, by
      filter_upwards [hy, S.dominates] with ω hw hω
      exact hw.trans hω⟩
  let label (j : Unit ⊕ Σ i, ι i) : Fin 4 := by
    have hj : (H.index j).factors.length ≤ 3 := by
      rcases j with u | ⟨i, k⟩
      · exact Nat.zero_le _
      · change (G.index ⟨i, k⟩).factors.length ≤ 3
        obtain ⟨n, hn, hf⟩ := (hE i k).2
        rw [hG, hf, List.length_replicate]
        exact hn
    exact ⟨(H.index j).factors.length, by omega⟩
  let index (n : Fin 4) : PureIndex Atom := ⟨0, List.replicate n.val (atom, 0)⟩
  have hlabel (j : Unit ⊕ Σ i, ι i) : H.index j = index (label j) := by
    rcases j with u | ⟨i, k⟩
    · rfl
    · change G.index ⟨i, k⟩ = ⟨0, List.replicate (G.index ⟨i, k⟩).factors.length (atom, 0)⟩
      rw [hG]
      obtain ⟨hr, n, _, hf⟩ := hE i k
      cases hidx : (E i).index k with
      | mk rate factors =>
        rw [hidx] at hr hf
        dsimp only at hr hf ⊢
        rw [hr, hf, List.length_replicate]
  obtain ⟨F, hF, hFn⟩ := H.exists_collect hout label index hlabel
  refine ⟨F, fun j ↦ congrFun hF j, ?_⟩
  intro CX prof q hq
  have hq0 := zero_lt_one.trans_le hq
  refine (hFn CX prof q hq).trans_eq ?_
  change S.norm CX prof (ENNReal.ofReal q) = _
  rw [norm_add, hn CX prof q hq0, norm_ofOutside,
    eLpNorm_const (1 : ℝ≥0∞) (by simp [hq0]) (IsProbabilityMeasure.ne_zero _)]
  simp

end AnomalousScaling.Root.Algebra.Expansion
