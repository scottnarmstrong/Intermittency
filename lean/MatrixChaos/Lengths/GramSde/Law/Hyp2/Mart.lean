module

public import MatrixChaos.Lengths.GramSde.Law.Hyp2.ChainFacts
public import MatrixChaos.Lengths.GramSde.Law.Comp.Mean
public import Mathlib.Probability.Martingale.Basic
import MatrixChaos.Lengths.GramSde.Law.Hyp2.Box
import Mathlib.Probability.Independence.Integration
import MatrixChaos.Common.Euler.MomentsQ.Increment

/-! # The trace of the comparator chain is a nonnegative martingale

`sections/06-pf-brownian.tex:47`. `tr Q_{k+1} = tr(Q_k R^E_k) = tr Q_k + tr(Q_k (R^E_k - 1))` and `R^E_k - 1`
is centred, in `L²` and independent of `𝒢_k`, so `E[tr Q_{k+1} | 𝒢_k] = tr Q_k`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal MatrixOrder

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}

/-- The grid filtration `𝒢_k = 𝓕_{kδ}` as a `Filtration`. -/
@[expose] def gramCompFiltration (hG : IsSlBrownian P G σS2 σΩ2) (δ : ℝ≥0) : Filtration ℕ mΩ :=
  ⟨gramCompGrid hG δ, gramCompGrid_mono hG δ, gramCompGrid_le hG δ⟩

omit [IsProbabilityMeasure P] in
private theorem indepFun_entry {𝒢 : MeasurableSpace Ω} {Z : Ω → ℝ} (hZ : Measurable[𝒢] Z)
    {U : Ω → Matrix (Fin d) (Fin d) ℝ} (h : Indep (MeasurableSpace.comap U inferInstance) 𝒢 P)
    (i j : Fin d) : IndepFun Z (fun ω => U ω i j) P := by
  have hc : Measurable fun M : Matrix (Fin d) (Fin d) ℝ => M i j :=
    (measurable_pi_apply j).comp (measurable_pi_apply i)
  have h2 := MeasurableSpace.comap_mono (g := U) hc.comap_le
  rw [MeasurableSpace.comap_comp] at h2
  exact (IndepFun_iff_Indep _ _ _).2
    (indep_of_indep_of_le_right (indep_of_indep_of_le_left h.symm hZ.comap_le) h2)

private theorem trace_mul_eq (A B : Matrix (Fin d) (Fin d) ℝ) :
    (A * B).trace = A.trace + ∑ i, ∑ j, A i j * (B - 1) j i := by
  have h : (A * B).trace = (A * (B - 1)).trace + A.trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, sub_add_cancel]
  rw [h, add_comm]
  simp only [trace, diag_apply, mul_apply]

/-- **`tr Q_k` is a martingale.**  The comparator chain started at `1`, `φ = (1/d) E tr exp(2βΔS)`. -/
theorem martingale_trace_gramComp (hd : 2 ≤ d) (hG : IsSlBrownian P G σS2 σΩ2) (β : ℝ) (δ : ℝ≥0) :
    Martingale (fun (k : ℕ) ω => (gramComp hG β (gramPhi β P (gramDS G 0 δ)) δ
      (fun _ => 1) k ω).trace) (gramCompFiltration hG δ) P := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set φ := gramPhi β P (gramDS G 0 δ) with hφdef
  have hφ : 0 < φ := by rw [hφdef, ← gramPhi_gramDS hG β 0 δ]; exact gramPhi_pos hG β 0 δ
  set Q := gramComp hG β φ δ (fun _ => (1 : Matrix (Fin d) (Fin d) ℝ)) with hQdef
  set R := fun k : ℕ => gramCompIncr hG β φ ((k : ℝ≥0) * δ) δ with hRdef
  have hQm : ∀ k, Measurable[gramCompGrid hG δ k] (Q k) := measurable_gramComp hG β φ δ measurable_const
  have hQp : ∀ k ω, (Q k ω).PosSemidef := fun k ω =>
    (gramComp_posSemidef_det hG β hφ δ (Q0 := fun _ => 1) (ω := ω) rfl k).1
  have hbd (k : ℕ) (ω : Ω) (i j : Fin d) : |Q k ω i j| ≤ (Q k ω).trace :=
    (abs_apply_le_frobNorm _ i j).trans (frobNorm_le_trace (hQp k ω))
  have hU : ∀ k, Indep (MeasurableSpace.comap (fun ω => R k ω - 1) inferInstance)
      (gramCompGrid hG δ k) P := fun k => indep_gramCompIncr_sub_one hd hG β φ ((k : ℝ≥0) * δ) δ
  have hUi (k : ℕ) (i j : Fin d) : Integrable (fun ω => (R k ω - 1) i j) P :=
    (memLp_gramCompIncr_sub_one hd hG β φ _ δ i j).integrable one_le_two
  have hUm (k : ℕ) (i j : Fin d) : Measurable fun ω => (R k ω - 1) i j := by
    have := measurable_gramCompIncr_sub_one (P := P) hG β φ ((k : ℝ≥0) * δ) δ
    exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp this)
  have hstep (k : ℕ) (ω : Ω) : (Q (k + 1) ω).trace =
      (Q k ω).trace + ∑ i, ∑ j, Q k ω i j * (R k ω - 1) j i := by
    have hS := CFC.sqrt_mul_sqrt_self (Q k ω) (Matrix.nonneg_iff_posSemidef.2 (hQp k ω))
    change (CFC.sqrt (Q k ω) * R k ω * CFC.sqrt (Q k ω)).trace = _
    rw [trace_mul_cycle, hS, trace_mul_eq]
  have hint : ∀ k, Integrable (fun ω => (Q k ω).trace) P := by
    intro k
    induction k with
    | zero => simp [hQdef, gramComp]
    | succ k ih =>
      simp_rw [hstep]
      refine ih.add (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_)
      have hQi : Integrable (fun ω => Q k ω i j) P := by
        refine ih.mono' (((measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          ((hQm k).mono (gramCompGrid_le hG δ k) le_rfl))).aestronglyMeasurable)
          (.of_forall fun ω => ?_)
        simpa using hbd k ω i j
      exact IndepFun.integrable_mul (indepFun_entry ((measurable_pi_apply j).comp
        ((measurable_pi_apply i).comp (hQm k))) (hU k) j i) hQi (hUi k j i)
  have hentry (k : ℕ) (i j : Fin d) : Measurable[gramCompGrid hG δ k] fun ω => Q k ω i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (hQm k))
  have hzero (k : ℕ) (i j : Fin d) {s : Set Ω} (hs : MeasurableSet[gramCompGrid hG δ k] s) :
      ∫ ω in s, Q k ω i j * (R k ω - 1) j i ∂P = 0 := by
    have hZ := (hentry k i j).indicator hs
    rw [← integral_indicator (gramCompGrid_le hG δ k s hs)]
    have e : s.indicator (fun ω => Q k ω i j * (R k ω - 1) j i) =
        (s.indicator fun ω => Q k ω i j) * fun ω => (R k ω - 1) j i := by
      funext ω; by_cases h : ω ∈ s <;> simp [h]
    rw [e, (indepFun_entry hZ (hU k) j i).integral_mul_eq_mul_integral
      (hZ.mono (gramCompGrid_le hG δ k) le_rfl).aestronglyMeasurable
      (hUm k j i).aestronglyMeasurable,
      integral_gramCompIncr_sub_one hd hG β ((k : ℝ≥0) * δ) δ j i, mul_zero]
  refine martingale_of_setIntegral_eq_succ (𝒢 := gramCompFiltration hG δ) (fun k => ?_) hint
    (fun k s hs => ?_)
  · exact (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp
      ((measurable_pi_apply i).comp (hQm k))).stronglyMeasurable
  · simp_rw [hstep]
    have hW : ∀ i j, Integrable (fun ω => Q k ω i j * (R k ω - 1) j i) P := fun i j => by
      have hQi : Integrable (fun ω => Q k ω i j) P := by
        refine (hint k).mono' (((hentry k i j).mono (gramCompGrid_le hG δ k) le_rfl).aestronglyMeasurable)
          (.of_forall fun ω => ?_)
        simpa using hbd k ω i j
      exact IndepFun.integrable_mul (indepFun_entry (hentry k i j) (hU k) j i) hQi (hUi k j i)
    rw [integral_add (hint k).integrableOn (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hW i j).integrableOn, integral_finsetSum _ fun i _ =>
      (integrable_finsetSum _ fun j _ => hW i j).integrableOn]
    simp only [integral_finsetSum _ fun j _ => (hW _ j).integrableOn, hzero k _ _ hs]
    simp

end MatrixChaos
