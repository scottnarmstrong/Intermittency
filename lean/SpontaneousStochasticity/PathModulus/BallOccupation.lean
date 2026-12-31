module

public import SpontaneousStochasticity.PathModulus.HitRestart
public import SpontaneousStochasticity.PathModulus.HoldInBall
public import SpontaneousStochasticity.PathModulus.BallInvariance
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # The expected occupation before a fixed horizon -/

public section

namespace SpontaneousStochasticity.PathModulus

open Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- Undiscounted time spent by a path in a Borel set up to the given horizon. -/
@[expose] noncomputable def pathModulus_occupationTime {d : ℕ} (T : ℝ≥0)
    (B : Set (Vec d)) (w : ContinuousPath (Vec d)) : ℝ≥0∞ :=
  ∫⁻ s in Icc (0 : ℝ) (T : ℝ), B.indicator (fun _ => (1 : ℝ≥0∞)) (w s.toNNReal)

private theorem measurable_occupationIndicator {d : ℕ} {B : Set (Vec d)} (hB : MeasurableSet B) :
    Measurable (fun p : ContinuousPath (Vec d) × ℝ =>
      B.indicator (fun _ => (1 : ℝ≥0∞)) (p.1 p.2.toNNReal)) :=
  (measurable_const.indicator hB).comp
    (continuous_eval.comp (continuous_fst.prodMk
      (continuous_real_toNNReal.comp continuous_snd))).measurable

private theorem lintegral_occupationIndicator_time {d : ℕ} (μ : Measure (ContinuousPath (Vec d)))
    (s : ℝ) {B : Set (Vec d)} (hB : MeasurableSet B) :
    (∫⁻ w, B.indicator (fun _ => (1 : ℝ≥0∞)) (w s.toNNReal) ∂μ) =
      μ {w : ContinuousPath (Vec d) | w s.toNNReal ∈ B} := by
  let A := {w : ContinuousPath (Vec d) | w s.toNNReal ∈ B}
  have hA : MeasurableSet A := (ContinuousPath.continuous_eval s.toNNReal).measurable hB
  rw [← lintegral_indicator_one hA]
  apply lintegral_congr
  intro w
  by_cases hw : w s.toNNReal ∈ B
  · rw [indicator_of_mem hw, indicator_of_mem (show w ∈ A from hw)]
    rfl
  · rw [indicator_of_notMem hw, indicator_of_notMem (show w ∉ A from hw)]

private theorem measurable_occupation_lintegral {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (Q : Kernel α β) [IsSFiniteKernel Q]
    {f : β → ℝ → ℝ≥0∞} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : α × ℝ => ∫⁻ w, f w p.2 ∂Q p.1) := by
  have hh : Measurable (fun p : (α × ℝ) × β => f p.2 p.1.2) :=
    hf.comp (measurable_snd.prodMk measurable_fst.snd)
  simpa only [Kernel.prodMkRight_apply] using hh.lintegral_kernel_prod_right' (κ := Q.prodMkRight ℝ)

/-- Integrating the mean occupation of a ball over all starting points gives
the time horizon times the ball volume. -/
theorem pathModulus_lintegral_ballOccupation {d : ℕ}
    {L : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hM : IsStrongMarkovPathFamily L K) {L' : Vec d → PathLaw d}
    (hdual : Interfaces.Markov.selectedLebesgueDuality L L')
    (T : ℝ≥0) (y : Vec d) (r : ℝ) :
    (∫⁻ x, ∫⁻ w, pathModulus_occupationTime T (Metric.ball y r) w ∂(L x).toMeasure) =
      (T : ℝ≥0∞) * volume (Metric.ball y r) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 (T : ℝ))
  let B := Metric.ball y r
  let f (w : ContinuousPath (Vec d)) (s : ℝ) := B.indicator (fun _ => (1 : ℝ≥0∞)) (w s.toNNReal)
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hf : Measurable (Function.uncurry f) := measurable_occupationIndicator hB
  let Q : Kernel (Vec d) (ContinuousPath (Vec d)) :=
    ⟨fun x => (L x).toMeasure, measurable_subtype_coe.comp hM.1⟩
  let : IsMarkovKernel Q := ⟨fun x => (L x).2⟩
  let G (x : Vec d) (s : ℝ) := ∫⁻ w, f w s ∂Q x
  have hG : Measurable (Function.uncurry G) := measurable_occupation_lintegral Q hf
  calc
    _ = ∫⁻ x, ∫⁻ s, G x s ∂μ := lintegral_congr fun x => lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ s : ℝ, (∫⁻ x : Vec d, G x s) ∂μ := lintegral_lintegral_swap hG.aemeasurable
    _ = ∫⁻ _ : ℝ, volume B ∂μ := by
      apply lintegral_congr
      intro s
      simp only [G, f, lintegral_occupationIndicator_time _ s hB]
      exact pathModulus_lintegral_ball_of_selected_invariance hM hdual y r s.toNNReal
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc,
        sub_zero, ENNReal.ofReal_coe_nnreal, mul_comm]

private theorem occupation_contains_interval {d : ℕ} (w : ContinuousPath (Vec d))
    {a u T : ℝ≥0} (ha : a ≤ T) {B : Set (Vec d)} (hB : MeasurableSet B)
    (hw : ∀ s : ℝ≥0, s ≤ u → w (a + s) ∈ B) :
    (u : ℝ≥0∞) ≤ pathModulus_occupationTime (T + u) B w := by
  let J := Icc (a : ℝ) ((a : ℝ) + (u : ℝ))
  have hJ : J ⊆ Icc (0 : ℝ) ((T + u : ℝ≥0) : ℝ) := by
    intro s hs
    exact ⟨a.2.trans hs.1, hs.2.trans (add_le_add (NNReal.coe_le_coe.mpr ha) le_rfl)⟩
  have hW (s : ℝ) (hs : s ∈ J) : w s.toNNReal ∈ B := by
    let l := (s - (a : ℝ)).toNNReal
    have hl : 0 ≤ s - (a : ℝ) := sub_nonneg.mpr hs.1
    have hlu : l ≤ u := by
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ hl]
      linarith only [hs.2]
    have heq : a + l = s.toNNReal := by
      apply NNReal.eq
      rw [NNReal.coe_add, Real.coe_toNNReal _ hl, Real.coe_toNNReal _ (a.2.trans hs.1)]
      ring
    exact heq ▸ hw l hlu
  unfold pathModulus_occupationTime
  let D := {s : ℝ | w s.toNNReal ∈ B}
  have hD : MeasurableSet D := (w.continuous.comp continuous_real_toNNReal).measurable hB
  have htest (s : ℝ) : B.indicator (fun _ => (1 : ℝ≥0∞)) (w s.toNNReal) = D.indicator 1 s := by
    by_cases hs : s ∈ D
    · rw [indicator_of_mem (show w s.toNNReal ∈ B from hs), indicator_of_mem hs]
      rfl
    · rw [indicator_of_notMem (show w s.toNNReal ∉ B from hs), indicator_of_notMem hs]
  simp only [htest, lintegral_indicator_one hD, Measure.restrict_apply hD]
  have hvol : volume J = (u : ℝ≥0∞) := by
    rw [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_coe_nnreal]
  rw [← hvol]
  exact measure_mono fun s hs => ⟨hW s hs, hJ hs⟩

/-- On hitting the point, the subsequent stay in the ball contributes at least
the window length to the occupation. This is the lower bound of
`sections/08-limit.tex:252`. -/
theorem pathModulus_ballOccupation_lower {d : ℕ}
    {L : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hM : IsStrongMarkovPathFamily L K) (x y : Vec d) (T u : ℝ≥0) (r : ℝ)
    (hstay : (1 / 2 : ℝ≥0∞) ≤ (L y).toMeasure (ContinuousPath.hitsSetBy u (Metric.ball y r)ᶜ)ᶜ) :
    ((u : ℝ≥0∞) / 2) * (L x).toMeasure (ContinuousPath.hitsSetBy T {y}) ≤
      ∫⁻ w, pathModulus_occupationTime (T + u) (Metric.ball y r) w ∂(L x).toMeasure := by
  let μ := (L x).toMeasure
  let U := ({y}ᶜ : Set (Vec d))
  let τ := ContinuousPath.exitTimeTop U
  let S (w : ContinuousPath (Vec d)) := ContinuousPath.shift ((τ w).untopD 0) w
  let A := ContinuousPath.hitsSetBy T {y}
  let B := Metric.ball y r
  let E := (ContinuousPath.hitsSetBy u Bᶜ)ᶜ
  let pass := A ∩ S ⁻¹' E
  have hτ : IsStoppingTime ContinuousPath.canonicalFiltration τ := pointHit_isStoppingTime y
  have hA : MeasurableSet A := (pathHitsSetBy_isClosed T isClosed_singleton).measurableSet
  have hS : Measurable S := ContinuousPath.measurable_shift_untopD_stoppingTime τ hτ
  have hE := pathStaysIn_measurableSet u (Metric.isOpen_ball : IsOpen B)
  have hPass : MeasurableSet pass := hA.inter (hS hE)
  have hRestart : μ pass = μ A * (L y).toMeasure E := pointHit_measure_restart hM x y T E hE
  have hμ : μ A * (1 / 2) ≤ μ pass := by
    rw [hRestart]
    exact mul_le_mul' le_rfl hstay
  calc
    _ = (u : ℝ≥0∞) * (μ A * (1 / 2)) := by
      change ((u : ℝ≥0∞) / 2) * μ A = _
      rw [div_eq_mul_inv, one_div, mul_assoc, mul_comm (2⁻¹ : ℝ≥0∞)]
    _ ≤ (u : ℝ≥0∞) * μ pass := mul_le_mul' le_rfl hμ
    _ = ∫⁻ w, pass.indicator (fun _ => (u : ℝ≥0∞)) w ∂μ := by
      rw [lintegral_indicator hPass, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    _ ≤ _ := by
      apply lintegral_mono
      intro w
      by_cases hw : w ∈ pass
      · rw [indicator_of_mem hw]
        have hwt : τ w ≤ (T : WithTop ℝ≥0) :=
          (ContinuousPath.exitTime_le_iff_mem_hitsSetBy U isClosed_singleton.isOpen_compl T w).mpr
            (by simpa only [U, compl_compl] using hw.1)
        have htime : (τ w).untopD 0 ≤ T := by
          cases hEq : τ w with
          | top => rw [hEq] at hwt; exact (WithTop.coe_ne_top (top_le_iff.mp hwt)).elim
          | coe a => rw [hEq] at hwt; exact WithTop.coe_le_coe.mp hwt
        exact occupation_contains_interval w htime Metric.isOpen_ball.measurableSet
          ((mem_pathStaysIn_iff u B (S w)).mp hw.2)
      · rw [indicator_of_notMem hw]
        exact zero_le

end SpontaneousStochasticity.PathModulus
