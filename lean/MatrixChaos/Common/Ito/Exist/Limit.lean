module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L2Space

/-! # A tail bound passes to a limit in measure

If `X n → Z` in measure and `P(|X n| ≥ η/2) ≤ b` for all `n`, then `P(|Z| ≥ η) ≤ b`. This is the
step `K → ∞` of the discrete Itô route: the bounds hold for the exact partial products, uniformly
in the refinement, and the Euler limit is the limit in measure of the products. Chebyshev and
Markov bounds for the hypothesis are included.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace MatrixChaos

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A tail bound for the terms of a sequence converging in measure bounds the tail of the limit. -/
theorem itoEx_measure_le {X : ℕ → Ω → ℝ} {Z : Ω → ℝ} (hZ : TendstoInMeasure P X atTop Z)
    {η : ℝ} (hη : 0 < η) {b : ℝ≥0∞} (hb : ∀ n, P {ω | η / 2 ≤ |X n ω|} ≤ b) :
    P {ω | η ≤ |Z ω|} ≤ b := by
  have hη2 : 0 < η / 2 := by positivity
  have hsub (n : ℕ) : {ω | η ≤ |Z ω|} ⊆ {ω | η / 2 ≤ |X n ω|} ∪
      {ω | ENNReal.ofReal (η / 2) ≤ edist (X n ω) (Z ω)} := by
    intro ω hω
    by_cases h : η / 2 ≤ |X n ω|
    · exact Or.inl h
    · refine Or.inr ?_
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      have : |Z ω| ≤ |X n ω| + |X n ω - Z ω| := by
        calc |Z ω| = |X n ω - (X n ω - Z ω)| := by ring_nf
          _ ≤ _ := abs_sub _ _
      linarith [not_le.1 h]
  have hlim : Tendsto (fun n => b + P {ω | ENNReal.ofReal (η / 2) ≤ edist (X n ω) (Z ω)}) atTop
      (𝓝 (b + 0)) :=
    tendsto_const_nhds.add (hZ _ (by simpa using hη2))
  rw [add_zero] at hlim
  refine ge_of_tendsto' hlim fun n => ?_
  exact (measure_mono (hsub n)).trans ((measure_union_le _ _).trans (add_le_add (hb n) le_rfl))

/-- Chebyshev: `P(|X| ≥ ε) ≤ E[X²] / ε²`. -/
theorem itoEx_measure_sq_le [IsFiniteMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) {c : ℝ}
    (hc : ∫ ω, X ω ^ 2 ∂P ≤ c) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |X ω|} ≤ ENNReal.ofReal (c / ε ^ 2) := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => X ω ^ 2)
    (Filter.Eventually.of_forall fun ω => sq_nonneg _) hX.integrable_sq (ε ^ 2)
  have h3 : P.real {ω | ε ^ 2 ≤ X ω ^ 2} ≤ c / ε ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith [h.trans hc, mul_comm (ε ^ 2) (P.real {ω | ε ^ 2 ≤ X ω ^ 2})]
  calc P {ω | ε ≤ |X ω|} ≤ P {ω | ε ^ 2 ≤ X ω ^ 2} :=
        measure_mono fun ω hω => by
          simpa [sq_abs] using pow_le_pow_left₀ hε.le (show ε ≤ |X ω| from hω) 2
    _ = ENNReal.ofReal (P.real {ω | ε ^ 2 ≤ X ω ^ 2}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h3

/-- Markov: `P(|X| ≥ ε) ≤ E|X| / ε`. -/
theorem itoEx_measure_abs_le [IsFiniteMeasure P] {X : Ω → ℝ} (hX : Integrable X P) {c : ℝ}
    (hc : ∫ ω, |X ω| ∂P ≤ c) {ε : ℝ} (hε : 0 < ε) :
    P {ω | ε ≤ |X ω|} ≤ ENNReal.ofReal (c / ε) := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => |X ω|)
    (Filter.Eventually.of_forall fun ω => abs_nonneg _) hX.abs ε
  have h3 : P.real {ω | ε ≤ |X ω|} ≤ c / ε := by
    rw [le_div_iff₀ hε]
    linarith [h.trans hc, mul_comm ε (P.real {ω | ε ≤ |X ω|})]
  calc P {ω | ε ≤ |X ω|} = ENNReal.ofReal (P.real {ω | ε ≤ |X ω|}) :=
        (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal h3

end MatrixChaos
