module

public import AnomalousScaling.Common.SubGaussian.Lemma
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Bases

/-! Supremum measurability and the finite maxima used in Lemma 5.9(a). -/

public section

open MeasureTheory TopologicalSpace
open scoped ENNReal

namespace AnomalousScaling.Prelim.Shell

open AnomalousScaling.SubGaussian

/-- The supremum of a bounded continuous sample field is measurable when
its point evaluations are measurable on a separable domain. -/
theorem measurable_shellSup {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X]
    [SeparableSpace X] [Nonempty X] {f : Ω → X → ℝ}
    (hc : ∀ s, Continuous (f s)) (hb : ∀ s, BddAbove (Set.range (f s)))
    (hm : ∀ x, Measurable (fun s ↦ f s x)) :
    Measurable fun s ↦ ⨆ x, f s x := by
  obtain ⟨u, hu⟩ := exists_dense_seq X
  have he (s : Ω) : (⨆ x, f s x) = ⨆ n, f s (u n) := by
    have huB : BddAbove (Set.range (fun n ↦ f s (u n))) :=
      (hb s).mono (by rintro _ ⟨n, rfl⟩; exact Set.mem_range_self _)
    refine le_antisymm ?_ (ciSup_le fun n ↦ le_ciSup (hb s) (u n))
    apply ciSup_le
    intro x
    exact closure_minimal (s := Set.range u)
      (by rintro _ ⟨n, rfl⟩; exact le_ciSup huB n)
      (isClosed_le (hc s) continuous_const) (hu x)
  rw [funext he]
  exact Measurable.iSup fun n ↦ hm (u n)

/-- The finite maximum bound for a family whose cardinality is at most
`H^d(1+S)^d`. -/
theorem psi2Norm_shellFiniteMax {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} (hs : s.Nonempty)
    {X : ι → Ω → E} (hm : ∀ i ∈ s, AEStronglyMeasurable (X i) μ)
    {a H S : ℝ} (ha : 0 ≤ a) (hH : 1 ≤ H) (hS : 0 ≤ S) (d : ℕ)
    (hcard : (s.card : ℝ) ≤ H ^ d * (1 + S) ^ d)
    (hX : ∀ i ∈ s, psi2Norm (X i) μ ≤ ENNReal.ofReal a) :
    psi2Norm (fun ω ↦ s.sup' hs (fun i ↦ ‖X i ω‖)) μ ≤ ENNReal.ofReal
      ((2 * Real.sqrt (1 + (d : ℝ) * Real.log H + d) * a) * Real.sqrt (1 + Real.log (1 + S))) := by
  classical
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hp : 0 < 1 + S := add_pos_of_pos_of_nonneg one_pos hS
  have hN : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hh := Real.log_le_log hN hcard
  rw [Real.log_mul (pow_ne_zero _ hH0.ne') (pow_ne_zero _ hp.ne'), Real.log_pow, Real.log_pow] at hh
  have hL : 0 ≤ Real.log (1 + S) := Real.log_nonneg (le_add_of_nonneg_right hS)
  have hD : 0 ≤ (d : ℝ) * Real.log H := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hH)
  have hk : 0 ≤ 1 + (d : ℝ) * Real.log H + d := by positivity
  have hsqrt : Real.sqrt (1 + Real.log s.card) ≤
      Real.sqrt (1 + (d : ℝ) * Real.log H + d) * Real.sqrt (1 + Real.log (1 + S)) := by
    rw [← Real.sqrt_mul hk]
    apply Real.sqrt_le_sqrt
    nlinarith only [hh, hL, hD, mul_nonneg hD hL, Nat.cast_nonneg (α := ℝ) d]
  refine (psi2Norm_sup'_norm_le hs hm).trans ?_
  have hsup : s.sup (fun i ↦ psi2Norm (X i) μ) ≤ ENNReal.ofReal a :=
    Finset.sup_le hX
  refine (mul_le_mul_right hsup _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by
    calc
      _ ≤ (2 * (Real.sqrt (1 + (d : ℝ) * Real.log H + d) * Real.sqrt (1 + Real.log (1 + S)))) * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt zero_le_two) ha
      _ = _ := by ring)

end AnomalousScaling.Prelim.Shell
