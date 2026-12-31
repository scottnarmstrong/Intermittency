module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Inviscid.MeasureProps.Props.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.MeasureTheory.VectorMeasure.Order
import Mathlib.Topology.Instances.Matrix

/-!
# A static bound for integrals against a positive semidefinite matrix measure

For a `Mat d`-valued vector measure `μ` with `μ E ⪰ 0`, the entries of `∫ h dμ` are bounded by the trace
measure: `‖μ E‖ ≤ tr μ E` for the entrywise sup norm, hence `μ.variation ≤ tr μ`
(`ivmex_variation_le`), and `‖∫ h dμ‖ ≤ ∫ |h| d tr μ`. With `|h| ≤ δ + K 1_N` this gives
`ivmex_integral_le`, the estimate used in Step 5 of Theorem 3.1(d) (07:281) for `Mg`.
-/

public section

open MeasureTheory Homogenization Book.Ch02
open scoped Matrix.Norms.Elementwise ENNReal

namespace IntermittentField

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

/-- The entries of a positive semidefinite matrix are bounded by its trace. -/
theorem ivmex_abs_le_trace {A : Mat d} (hA : A.PosSemidef) (i j : Fin d) :
    |A i j| ≤ A.trace := by
  have hdiag : ∀ k, 0 ≤ A k k := fun k ↦ by simpa using hA.diag_nonneg (i := k)
  have hle (S : Finset (Fin d)) : ∑ k ∈ S, A k k ≤ A.trace :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun k _ _ ↦ hdiag k
  by_cases hij : i = j
  · subst hij
    simpa [abs_of_nonneg (hdiag i)] using hle {i}
  · have := hle {i, j}
    rw [Finset.sum_pair hij] at this
    linarith [ivprop_two_abs_le hA i j, abs_nonneg (A i j)]

section Generic

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- The variation of a vector measure carried by a measurable set `S` is carried by `S`. -/
theorem ivmex_ae_mem (μ : VectorMeasure X F) {S : Set X} (hS : MeasurableSet S)
    (hSμ : ∀ E, MeasurableSet E → μ E = μ (E ∩ S)) : ∀ᵐ x ∂μ.variation, x ∈ S := by
  rw [ae_iff]
  refine (VectorMeasure.variation_apply_eq_zero hS.compl).2 fun u hu hum ↦ ?_
  have : u ∩ S = ∅ := Set.eq_empty_of_subset_empty fun x hx ↦ hu hx.1 hx.2
  rw [hSμ u hum, this, VectorMeasure.empty]

omit [NormedSpace ℝ F] [CompleteSpace F] in
/-- The measure `E ↦ tr μ(E)` of a vector measure with `‖μ E‖ ≤ t (μ E)` for an additive functional `t`;
it dominates the variation of `μ`. -/
theorem ivmex_exists_dominating (t : F →+ ℝ) (ht : Continuous t) (μ : VectorMeasure X F)
    (hμ : ∀ E, MeasurableSet E → ‖μ E‖ ≤ t (μ E)) :
    ∃ m : Measure X, (∀ E, MeasurableSet E → m E = ENNReal.ofReal (t (μ E))) ∧ μ.variation ≤ m := by
  let s : SignedMeasure X := μ.mapRange t ht
  have hs : ∀ E, s E = t (μ E) := fun E ↦ rfl
  have h0 : 0 ≤[Set.univ] s := by
    rw [VectorMeasure.restrict_le_restrict_iff _ _ MeasurableSet.univ]
    intro j hj _
    show (0 : ℝ) ≤ s j
    rw [hs]
    exact (norm_nonneg _).trans (hμ j hj)
  have hm : ∀ E, MeasurableSet E →
      s.toMeasureOfZeroLE Set.univ MeasurableSet.univ h0 E = ENNReal.ofReal (t (μ E)) := fun E hE ↦ by
    rw [SignedMeasure.toMeasureOfZeroLE_apply s h0 MeasurableSet.univ hE]
    simp only [Set.univ_inter, hs, ENNReal.ofReal]
    congr 1
    exact NNReal.eq (by simp [Real.coe_toNNReal _ ((norm_nonneg _).trans (hμ E hE))])
  refine ⟨_, hm, VectorMeasure.variation_le_of_forall_enorm_le fun E hE ↦ ?_⟩
  rw [hm E hE, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hμ E hE)

omit [CompleteSpace F] in
/-- **Step 5 bound for a dominated measure**: if `‖μ E‖ ≤ t (μ E)`, `μ` is carried by `S` and `|h| ≤ δ + K 1_N`
on `S`, then `‖∫ h dμ‖ₑ ≤ δ t(μ X) + K t(μ N)`. -/
theorem ivmex_enorm_integral_le (t : F →+ ℝ) (ht : Continuous t) (μ : VectorMeasure X F)
    (hμ : ∀ E, MeasurableSet E → ‖μ E‖ ≤ t (μ E))
    {S : Set X} (hS : MeasurableSet S) (hSμ : ∀ E, MeasurableSet E → μ E = μ (E ∩ S))
    {h : X → ℝ} {δ K : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) {N : Set X} (hN : MeasurableSet N)
    (hh : ∀ x ∈ S, |h x| ≤ δ + K * N.indicator 1 x) :
    ‖∫ᵛ x, h x ∂•μ‖ₑ ≤ ENNReal.ofReal δ * ENNReal.ofReal (t (μ Set.univ)) +
      ENNReal.ofReal K * ENNReal.ofReal (t (μ N)) := by
  obtain ⟨m, hm, hvar⟩ := ivmex_exists_dominating t ht μ hμ
  have hae := ivmex_ae_mem μ hS hSμ
  have h2 : ‖∫ᵛ x, h x ∂•μ‖ₑ ≤ ∫⁻ x, ‖h x‖ₑ ∂μ.variation := by
    have := VectorMeasure.enorm_integral_le_lintegral_enorm (μ := μ) (B := ContinuousLinearMap.lsmul ℝ ℝ) (f := h)
    refine this.trans ?_
    have hB : ‖ContinuousLinearMap.lsmul ℝ ℝ (E := F)‖ₑ ≤ 1 := by
      rw [← ofReal_norm, ENNReal.ofReal_le_one]
      exact ContinuousLinearMap.opNorm_lsmul_le
    exact (mul_le_mul' hB le_rfl).trans_eq (one_mul _)
  have h3 : ∫⁻ x, ‖h x‖ₑ ∂μ.variation ≤ ENNReal.ofReal δ * μ.variation Set.univ + ENNReal.ofReal K * μ.variation N := by
    calc ∫⁻ x, ‖h x‖ₑ ∂μ.variation ≤ ∫⁻ x, (ENNReal.ofReal δ + ENNReal.ofReal K * N.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ∂μ.variation := by
          refine lintegral_mono_ae (hae.mono fun x hx ↦ ?_)
          have hx := hh x hx
          rw [Real.enorm_eq_ofReal_abs]
          refine (ENNReal.ofReal_le_ofReal hx).trans ?_
          rw [ENNReal.ofReal_add hδ (mul_nonneg hK (Set.indicator_nonneg (f := (1 : X → ℝ)) (fun _ _ ↦ zero_le_one) x)),
            ENNReal.ofReal_mul hK]
          by_cases hx : x ∈ N <;> simp [hx]
      _ = _ := by
          rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _ (measurable_const.indicator hN),
            lintegral_indicator_const hN, one_mul]
  refine h2.trans (h3.trans ?_)
  gcongr
  · rw [← hm _ MeasurableSet.univ]; exact hvar _
  · rw [← hm _ hN]; exact hvar _

omit [CompleteSpace F] in
/-- The integral against a vector measure carried by `S` only depends on the values on `S`. -/
theorem ivmex_integral_congr (μ : VectorMeasure X F) {S : Set X} (hS : MeasurableSet S)
    (hSμ : ∀ E, MeasurableSet E → μ E = μ (E ∩ S)) {f g : X → ℝ} (h : ∀ x ∈ S, f x = g x) :
    ∫ᵛ x, f x ∂•μ = ∫ᵛ x, g x ∂•μ :=
  VectorMeasure.integral_congr_ae ((ivmex_ae_mem μ hS hSμ).mono h)

end Generic

/-- **Step 5 bound for `Mg`**: for a positive semidefinite matrix measure `μ` carried by `S`, if
`|h| ≤ δ + K 1_N` on `S`, then `‖∫ h dμ‖_op ≤ d² (δ tr μ(X) + K tr μ(N))`. -/
theorem ivmex_integral_le (μ : VectorMeasure X (Mat d)) (hμ : ∀ E, MeasurableSet E → (μ E).PosSemidef)
    {S : Set X} (hS : MeasurableSet S) (hSμ : ∀ E, MeasurableSet E → μ E = μ (E ∩ S))
    {h : X → ℝ} {δ K : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K) {N : Set X} (hN : MeasurableSet N)
    (hh : ∀ x ∈ S, |h x| ≤ δ + K * N.indicator 1 x) :
    ENNReal.ofReal (matrixOperatorNorm (∫ᵛ x, h x ∂•μ)) ≤ (d : ℝ≥0∞) ^ 2 *
      (ENNReal.ofReal δ * ENNReal.ofReal (μ Set.univ).trace + ENNReal.ofReal K * ENNReal.ofReal (μ N).trace) := by
  have key := ivmex_enorm_integral_le (F := Mat d) (Matrix.traceAddMonoidHom (Fin d) ℝ)
    (by exact continuous_id.matrix_trace (n := Fin d) (R := ℝ)) μ
    (fun E hE ↦ (Matrix.norm_le_iff (hμ E hE).trace_nonneg).2 fun i j ↦ ivmex_abs_le_trace (hμ E hE) i j)
    hS hSμ hδ hK hN hh
  set A := ∫ᵛ x, h x ∂•μ
  have hsum : matrixOperatorNorm A ≤ (d : ℝ) ^ 2 * ‖A‖ := by
    refine (matrixOperatorNorm_le_matrixFrobeniusNorm A).trans ((matrixFrobeniusNorm_le_sum_abs_entries A).trans ?_)
    calc ∑ i, ∑ j, |A i j| ≤ ∑ _i : Fin d, ∑ _j : Fin d, ‖A‖ :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Matrix.norm_entry_le_entrywise_sup_norm A
      _ = (d : ℝ) ^ 2 * ‖A‖ := by simp [sq]; ring
  calc ENNReal.ofReal (matrixOperatorNorm A) ≤ ENNReal.ofReal ((d : ℝ) ^ 2 * ‖A‖) := ENNReal.ofReal_le_ofReal hsum
    _ = (d : ℝ≥0∞) ^ 2 * ‖A‖ₑ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (Nat.cast_nonneg d),
          ENNReal.ofReal_natCast, ofReal_norm]
        rfl
    _ ≤ _ := by gcongr; exact key

end IntermittentField
