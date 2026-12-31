module

public import SpontaneousStochasticity.Localexit.GoodCube
public import SpontaneousStochasticity.Frozen.Defs.IsStrongMarkovPathFamily
import SpontaneousStochasticity.Goodexit.RestartTimes
import MarkovProcess.Path.ExitTimeShift

/-! # A bounded window step and its strong Markov restart -/

public section

namespace SpontaneousStochasticity.Chain

open Homogenization MarkovProcess MeasureTheory
open Localexit
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The bounded stopping time used for one advance or return. -/
@[expose] noncomputable def chainStepStop (a b : ℝ≥0) (F : Set (Vec d))
    (w : ContinuousPath (Vec d)) : ℝ≥0∞ :=
  min (goodCubeFirstVisit a F w) (b : ℝ≥0∞)

theorem chainStepStop_ne_top (a b : ℝ≥0) (F : Set (Vec d))
    (w : ContinuousPath (Vec d)) : chainStepStop a b F w ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _)

private theorem chain_firstVisit_stopping (a : ℝ≥0) {F : Set (Vec d)} (hF : IsClosed F) :
    IsStoppingTime ContinuousPath.canonicalFiltration (goodCubeFirstVisit a F) := by
  have h :=
    Goodexit.exit_isStoppingTime_add_shift (isStoppingTime_const
      (ContinuousPath.canonicalFiltration (alpha := Vec d)) a)
      (ContinuousPath.isStoppingTime_exitTime Fᶜ hF.isOpen_compl)
  change IsStoppingTime ContinuousPath.canonicalFiltration
    (fun w : ContinuousPath (Vec d) => (a : ℝ≥0∞) + ContinuousPath.exitTime Fᶜ (w.shift a))
  have he : (fun w : ContinuousPath (Vec d) => (a : ℝ≥0∞) +
      ContinuousPath.exitTime Fᶜ (w.shift a)) =
      (fun w : ContinuousPath (Vec d) => (a : WithTop ℝ≥0) +
        ContinuousPath.exitTimeTop Fᶜ (w.shift ((a : WithTop ℝ≥0).untopD 0))) := by
    funext w
    rw [WithTop.untopD_coe, ContinuousPath.exitTimeTop_apply]
    rfl
  rw [he]
  exact h

theorem chainStepStop_isStoppingTime (a b : ℝ≥0) {F : Set (Vec d)} (hF : IsClosed F) :
    IsStoppingTime ContinuousPath.canonicalFiltration (chainStepStop a b F) :=
  (chain_firstVisit_stopping a hF).min_const b

private theorem chain_window_measurable_at_stop (a b : ℝ≥0) {U F : Set (Vec d)}
    (hU : IsOpen U) (hF : IsClosed F) :
    MeasurableSet[(chainStepStop_isStoppingTime a b hF).measurableSpace]
      (goodCubeWindowEvent a b U F) := by
  let T := goodCubeFirstVisit a F
  let B : ContinuousPath (Vec d) → ℝ≥0∞ := fun _ => b
  let E := ContinuousPath.exitTimeTop U
  have hT := chain_firstVisit_stopping a hF
  have hB := isStoppingTime_const (ContinuousPath.canonicalFiltration (alpha := Vec d))
    b
  have hE := ContinuousPath.isStoppingTime_exitTime U hU
  have h₁ : MeasurableSet[(chainStepStop_isStoppingTime a b hF).measurableSpace]
      {w | T w ≤ B w} := hT.measurableSet_stopping_time_le_min hB
  have hτ := chainStepStop_isStoppingTime a b hF
  have h₂ : MeasurableSet[hτ.measurableSpace] {w | chainStepStop a b F w < E w} := by
    have h := hE.measurableSet_stopping_time_le_min hτ
    have hm := (hE.min hτ).measurableSpace_mono hτ (fun w => min_le_right (E w) _)
    have hme : MeasurableSet[hτ.measurableSpace] {w | E w ≤ chainStepStop a b F w} := hm _ h
    have he : {w | chainStepStop a b F w < E w} =
        {w | E w ≤ chainStepStop a b F w}ᶜ := by
      ext w
      change chainStepStop a b F w < E w ↔ ¬ E w ≤ chainStepStop a b F w
      exact (not_le (α := ℝ≥0∞)).symm
    rw [he]
    exact hme.compl
  have he : goodCubeWindowEvent a b U F =
      {w | T w ≤ B w} ∩ {w | chainStepStop a b F w < E w} := by
    ext w
    change T w ≤ B w ∧ T w < E w ↔ T w ≤ B w ∧ min (T w) (B w) < E w
    exact and_congr_right (fun h => by rw [min_eq_left h])
  rw [he]
  exact h₁.inter h₂

/-- A successful step lasts at least the lower window length and at most
the upper length, ends in the target, and stays in the cube up to its end. -/
theorem chainStepStop_success {a b : ℝ≥0} {U F : Set (Vec d)} (hF : IsClosed F)
    {w : ContinuousPath (Vec d)} (hw : w ∈ goodCubeWindowEvent a b U F) :
    let t := (chainStepStop a b F w).untopD 0
    a ≤ t ∧ t ≤ b ∧ w t ∈ F ∧ ∀ s ≤ t, w s ∈ U := by
  obtain ⟨hb, hU⟩ := hw
  change goodCubeFirstVisit a F w ≤ (b : ℝ≥0∞) at hb
  have h₀ : chainStepStop a b F w = goodCubeFirstVisit a F w := min_eq_left hb
  let t := (chainStepStop a b F w).untopD 0
  have ht : (t : ℝ≥0∞) = goodCubeFirstVisit a F w := by
    have h : (t : ℝ≥0∞) = chainStepStop a b F w :=
      ENNReal.coe_toNNReal (chainStepStop_ne_top a b F w)
    exact h.trans h₀
  obtain ⟨s, has, hst, _, hsF⟩ := (mem_goodCubeWindowEvent_iff hF w).mp
    (show w ∈ goodCubeWindowEvent a t U F from ⟨ht.ge, hU⟩)
  have heq : s = t := le_antisymm hst
    (ENNReal.coe_le_coe.mp (ht.trans_le (goodCubeFirstVisit_le_of_mem has hsF)))
  subst s
  exact ⟨has, ENNReal.coe_le_coe.mp (ht.trans_le hb), hsF, fun s hs =>
    ContinuousPath.mem_of_lt_exitTime U w s
      ((ENNReal.coe_le_coe.mpr hs).trans_lt (ht.trans_lt hU))⟩

/-- Restarting after a successful step integrates the law started at the
endpoint against the portion of the path law where the step succeeds. -/
theorem chainStep_restart {L : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hL : IsStrongMarkovPathFamily L K)
    (x : Vec d) (a b : ℝ≥0) {U F : Set (Vec d)} (hU : IsOpen U) (hF : IsClosed F)
    {S : Set (ContinuousPath (Vec d))} (hS : MeasurableSet S) :
    let E := goodCubeWindowEvent a b U F
    let t := fun w => (chainStepStop a b F w).untopD 0
    (L x).toMeasure (E ∩ (fun w => w.shift (t w)) ⁻¹' S) =
      ∫⁻ w in E, (L (w (t w))).toMeasure S ∂(L x).toMeasure := by
  intro E t
  let τ := chainStepStop a b F
  have hτ := chainStepStop_isStoppingTime a b hF
  have hE := chain_window_measurable_at_stop a b hU hF
  have hmE := hτ.measurableSpace_le _ hE
  have h0 : {w | τ w < ⊤} = Set.univ := Set.eq_univ_of_forall fun w =>
    lt_top_iff_ne_top.mpr (chainStepStop_ne_top a b F w)
  have h := hL.2.2.2.2 x τ hτ E hE
  change ((L x).toMeasure.restrict (E ∩ {w | τ w < ⊤})).map (fun w => w.shift (t w)) =
    ((L x).toMeasure.restrict (E ∩ {w | τ w < ⊤})).bind
      (fun w => (L (w (t w))).toMeasure) at h
  rw [h0, Set.inter_univ] at h
  have hsh : Measurable (fun w => ContinuousPath.shift (t w) w) :=
    ContinuousPath.measurable_shift_untopD_stoppingTime τ hτ
  have hme : Measurable (fun w : ContinuousPath (Vec d) => (L (w (t w))).toMeasure) :=
    measurable_subtype_coe.comp (hL.1.comp
    (ContinuousPath.measurable_eval_untopD_stoppingTime τ hτ))
  have he := congrArg (fun μ : Measure (ContinuousPath (Vec d)) => μ S) h
  rw [Measure.map_apply hsh hS, Measure.bind_apply hS hme.aemeasurable,
    Measure.restrict_apply' hmE, Set.inter_comm] at he
  exact he

end SpontaneousStochasticity.Chain
