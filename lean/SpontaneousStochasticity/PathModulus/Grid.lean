module

public import SpontaneousStochasticity.PathModulus.OneWindow
import SpontaneousStochasticity.PathModulus.Restart
import SpontaneousStochasticity.PathModulus.FutureLaw
import SpontaneousStochasticity.Markov.Assembly
import SpontaneousStochasticity.Markov.LimitMarkov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Localization and the time-grid union bound -/

public section

namespace SpontaneousStochasticity.PathModulus

open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov Interfaces.Tight
open scoped ENNReal NNReal

/-- All two-step windows starting at grid times up to the horizon stay within the displacement bound. -/
@[expose] def modulusGridGood {d : ℕ} (T h : ℝ≥0) (r : ℝ) :
    Set (ContinuousPath (Vec d)) :=
  {w | ∀ i : Fin (⌊(T : ℝ) / (h : ℝ)⌋₊ + 1),
    ContinuousPath.shift (i.val * h) w ∉ modulusWindowFailure (2 * h) r}

/-- The path stays in the localization set until the horizon. -/
@[expose] def modulusGridLocalization {d : ℕ} (T : ℝ≥0) (U : Set (Vec d)) :
    Set (ContinuousPath (Vec d)) :=
  {w | ∀ s : ℝ≥0, s ≤ T → w s ∈ U}

private theorem gridTime_le {T h : ℝ≥0} (hh : 0 < h)
    (i : Fin (⌊(T : ℝ) / (h : ℝ)⌋₊ + 1)) : (i.val : ℝ≥0) * h ≤ T := by
  have hi : i.val ≤ ⌊(T : ℝ) / (h : ℝ)⌋₊ := Nat.le_of_lt_succ i.isLt
  have hi' := (Nat.cast_le.mpr hi : (i.val : ℝ) ≤ (⌊(T : ℝ) / (h : ℝ)⌋₊ : ℕ))
  have hfloor := Nat.floor_le (div_nonneg T.2 h.2)
  exact_mod_cast (le_div_iff₀ (NNReal.coe_pos.mpr hh)).mp (hi'.trans hfloor)

private theorem localized_grid_failure_le {d : ℕ} {L : Vec d → PathLaw d}
    (hLm : Measurable (fun y => (L y).toMeasure))
    (hR : ∀ (x : Vec d) (s : ℝ≥0) (B : Set (ContinuousPath (Vec d))),
      MeasurableSet[ContinuousPath.canonicalFiltration s] B →
      let past := (L x).toMeasure.restrict B
      past.map (ContinuousPath.shift s) = past.bind (fun w => (L (w s)).toMeasure))
    (x : Vec d) (T h : ℝ≥0) (hh : 0 < h) (r : ℝ) (U : Set (Vec d)) (hU : MeasurableSet U)
    (err : ℝ≥0∞) (herr : ∀ y ∈ U, (L y).toMeasure (modulusWindowFailure (2 * h) r) ≤ err) :
    (L x).toMeasure (modulusGridLocalization T U \ modulusGridGood T h r) ≤
      ENNReal.ofReal (1 + (T : ℝ) / (h : ℝ)) * err := by
  classical
  let μ := (L x).toMeasure
  let E := modulusWindowFailure (d := d) (2 * h) r
  let I := Fin (⌊(T : ℝ) / (h : ℝ)⌋₊ + 1)
  let t (i : I) := (i.val : ℝ≥0) * h
  let B (i : I) := ContinuousPath.eval (t i) ⁻¹' U
  have hB (i : I) : MeasurableSet[ContinuousPath.canonicalFiltration (t i)] (B i) :=
    ContinuousPath.measurable_coordinateProcess_canonicalFiltration (t i) hU
  have hBm (i : I) : MeasurableSet (B i) :=
    (ContinuousPath.continuous_eval (t i)).measurable hU
  have hE := (modulusWindowFailure_isOpen (d := d) (2 * h) r).measurableSet
  have hsub : modulusGridLocalization T U \ modulusGridGood T h r ⊆
      ⋃ i : I, B i ∩ ContinuousPath.shift (t i) ⁻¹' E := by
    intro w hw
    have hgood : ¬ ∀ i : I, ContinuousPath.shift (t i) w ∉ E := hw.2
    push Not at hgood
    obtain ⟨i, hi⟩ := hgood
    exact mem_iUnion.mpr ⟨i, hw.1 (t i) (gridTime_le hh i), hi⟩
  have hb (i : I) : μ (B i ∩ ContinuousPath.shift (t i) ⁻¹' E) ≤ err := by
    rw [pathModulus_measure_past_inter_shift_of_restart hLm x (t i) (B i) E
      (hR x (t i) (B i) (hB i)) hE]
    calc
      _ ≤ ∫⁻ _ : ContinuousPath (Vec d), err ∂(μ.restrict (B i)) :=
        lintegral_mono_ae ((ae_restrict_mem (hBm i)).mono fun w hw => herr (w (t i)) hw)
      _ ≤ err := by
        rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
        exact mul_le_of_le_one_right' (prob_le_one : μ (B i) ≤ 1)
  have hc : ((Fintype.card I : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (1 + (T : ℝ) / (h : ℝ)) := by
    rw [ENNReal.le_ofReal_iff_toReal_le (by simp) (by positivity)]
    simp only [I, Fintype.card_fin]
    rw [ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one]
    rw [add_comm 1]
    exact add_le_add (Nat.floor_le (div_nonneg T.2 h.2)) le_rfl
  calc
    _ ≤ μ (⋃ i : I, B i ∩ ContinuousPath.shift (t i) ⁻¹' E) := measure_mono hsub
    _ ≤ ∑ i : I, μ (B i ∩ ContinuousPath.shift (t i) ⁻¹' E) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : I, err := Finset.sum_le_sum fun i _ => hb i
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul' hc le_rfl

/-- The probability of a failed grid window while localized, as in
`sections/08-limit.tex:219–221`. -/
theorem measure_modulusGridFailure_le
    {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (cc : Set (ShellSequence d)) (hcc : Interfaces.Closed.isClosedCubeEvent hd hg P cc)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (A : ℤ → ℤ → Vec d → Set (ShellSequence d))
    (hA : ∀ m n : ℤ, (d : ℤ) + 3 ≤ m - n →
      ∀ z ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)),
        isSmallViscosityExitEvent hd hg P c m n z (A m n z))
    (k : {m : ℤ // m ≠ 0} → ℕ) (hk : ∀ m, isLimitGridGap d c m.1 (k m))
    (j : OmegaReg d gamma) (hj : j.1 ∈ omegaSel gamma cc (omegaTight cc A) (omegaEx k A))
    (neg : Bool) (L : Vec d → PathLaw d)
    (hL : isSelectedPathLaw hd hg (if neg then Gauge.negateOmegaReg j else j) L) :
    ∀ R : ℕ+, ∃ mR : ℕ+, ∀ (m : {m : ℤ // m ≠ 0}), m.1 ≤ -(mR.val : ℤ) →
      ∀ (T : ℝ≥0) (x : Vec d),
        let h := modulusGridTime gamma c m.1 (k m)
        (L x).toMeasure (modulusGridLocalization T (triadicCube d R) \
          modulusGridGood T h.toNNReal ((3 : ℝ) ^ m.1)) ≤
          ENNReal.ofReal (1 + (T : ℝ) / h) * ENNReal.ofReal (Real.exp (-(4 * d * m.1.natAbs : ℝ))) := by
  obtain ⟨_, hC, hU⟩ := Markov.selectionCompactUniformStmt_holds hd hg P cc hcc c hc hc1 A hA k hk j hj neg L hL
  have hLm := measurable_subtype_coe.comp (Markov.measurable_selected_of_continuous hC)
  have hRestart := pathModulus_restart_of_compact_uniform hd hg _ L hU
  intro R
  obtain ⟨mR, hR⟩ :=
    measure_modulusWindowFailure_le hd hg P cc hcc c hc hc1 A hA k hk j hj neg L hL R
  refine ⟨mR, ?_⟩
  intro m hm T x h
  have hh : 0 < h := modulusGridTime_pos hc _ _
  have hB := localized_grid_failure_le hLm hRestart x T h.toNNReal
    (Real.toNNReal_pos.mpr hh) _ (triadicCube d R) (triadicCube d R).isOpen.measurableSet _
    (fun y hy => (hR m hm y hy).trans (modulus_window_error_le hc (hk m)))
  simpa only [Real.coe_toNNReal _ hh.le] using hB

end SpontaneousStochasticity.PathModulus
