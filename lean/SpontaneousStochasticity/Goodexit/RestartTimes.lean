module

public import SpontaneousStochasticity.Goodexit.Restart
import MarkovProcess.Path.Stopping
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# Absolute stopping times of successive visits and exits

A stopping time evaluated after a stopping-time shift can be added to the
first stopping time. The event that the sum is at most a fixed time is
determined by the path up to that time.
-/

public section

namespace SpontaneousStochasticity.Goodexit

open Homogenization MarkovProcess MeasureTheory Set
open MarkovProcess.ContinuousPath Algsuperdiff.Process.ContinuousPath
open scoped ENNReal NNReal

variable {d : ℕ}

private theorem exit_same_past_mem (t : NNReal) (w v : ContinuousPath (Vec d))
    (h : ∀ s ≤ t, w s = v s) (S : Set (ContinuousPath (Vec d)))
    (hS : MeasurableSet[canonicalFiltration (alpha := Vec d) t] S) :
    w ∈ S ↔ v ∈ S := by
  let past (u : ContinuousPath (Vec d)) : Iic t → Vec d := fun s => u s
  have he : MeasurableSpace.comap past inferInstance = canonicalFiltration (alpha := Vec d) t := by
    change MeasurableSpace.comap past (MeasurableSpace.pi) = _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    rfl
  rw [← he, MeasurableSpace.measurableSet_comap] at hS
  obtain ⟨A, _, rfl⟩ := hS
  have hp : past w = past v := funext fun s => h s s.2
  simp only [mem_preimage, hp]

private theorem exit_same_past_stop_eq
    {T : ContinuousPath (Vec d) → ℝ≥0∞}
    (hT : IsStoppingTime (canonicalFiltration (alpha := Vec d)) T)
    (t : NNReal) (w v : ContinuousPath (Vec d)) (h : ∀ s ≤ t, w s = v s)
    (hw : T w ≤ (t : ℝ≥0∞)) : T w = T v := by
  have hv : T v ≤ (t : ℝ≥0∞) := (exit_same_past_mem t w v h _ (hT t)).1 hw
  lift T w to NNReal using ne_top_of_le_ne_top ENNReal.coe_ne_top hw with a ha
  lift T v to NNReal using ne_top_of_le_ne_top ENNReal.coe_ne_top hv with b hb
  have haw : T v ≤ (a : ℝ≥0∞) :=
    (exit_same_past_mem a w v (fun s hs => h s (hs.trans (WithTop.coe_le_coe.1 hw))) _ (hT a)).1
      (show T w ≤ (a : ℝ≥0∞) by rw [← ha])
  have hbv : T w ≤ (b : ℝ≥0∞) :=
    (exit_same_past_mem b w v (fun s hs => h s (hs.trans (WithTop.coe_le_coe.1 hv))) _ (hT b)).2
      (show T v ≤ (b : ℝ≥0∞) by rw [← hb])
  exact ha.trans ((le_antisymm (hbv.trans_eq hb) (haw.trans_eq ha)).trans hb.symm)

/-- Adding a stopping rule, restarted after a stopping time, gives an
absolute stopping time for the canonical continuous-path filtration. -/
theorem exit_isStoppingTime_add_shift {T S : ContinuousPath (Vec d) → ℝ≥0∞}
    (hT : IsStoppingTime (canonicalFiltration (alpha := Vec d)) T)
    (hS : IsStoppingTime (canonicalFiltration (alpha := Vec d)) S) :
    IsStoppingTime (canonicalFiltration (alpha := Vec d))
      (fun w => T w + S (shift ((T w).untopD 0) w)) := by
  let F (w : ContinuousPath (Vec d)) := T w + S (shift ((T w).untopD 0) w)
  have hTm : Measurable T := hT.measurable.mono hT.measurableSpace_le le_rfl
  have hSm : Measurable S := hS.measurable.mono hS.measurableSpace_le le_rfl
  have hF : Measurable F := hTm.add (hSm.comp (measurable_shift_untopD_stoppingTime T hT))
  intro t
  have hfwd (w v : ContinuousPath (Vec d)) (hpast : ∀ s ≤ t, w s = v s)
      (hw : F w ≤ (t : ℝ≥0∞)) : F v ≤ (t : ℝ≥0∞) := by
    have hTw : T w ≤ (t : ℝ≥0∞) :=
      (le_self_add : T w ≤ T w + S (shift ((T w).untopD 0) w)).trans hw
    have he := exit_same_past_stop_eq hT t w v hpast hTw
    lift T w to NNReal using ne_top_of_le_ne_top ENNReal.coe_ne_top hTw with a ha
    have hat : a ≤ t := WithTop.coe_le_coe.1 hTw
    have hsum : (a : ℝ≥0∞) + S (shift a w) ≤ (t : ℝ≥0∞) := by
      dsimp only [F] at hw
      rw [← ha] at hw
      exact hw
    have hrest : S (shift a w) ≤ ((t - a : NNReal) : ℝ≥0∞) := by
      rw [ENNReal.coe_sub]
      exact ENNReal.le_sub_of_add_le_left ENNReal.coe_ne_top hsum
    have hshift (s : NNReal) (hs : s ≤ t - a) : shift a w s = shift a v s := by
      rw [shift_apply, shift_apply]
      apply hpast
      calc
        a + s ≤ a + (t - a) := add_le_add_right hs a
        _ = t := add_tsub_cancel_of_le hat
    have hs' := exit_same_past_stop_eq hS (t - a) (shift a w) (shift a v) hshift hrest
    dsimp only [F]
    rw [← he]
    change (a : ℝ≥0∞) + S (shift a v) ≤ (t : ℝ≥0∞)
    rwa [← hs']
  have he : {w | F w ≤ (t : ℝ≥0∞)} = stoppedPath t ⁻¹' {w | F w ≤ (t : ℝ≥0∞)} := by
    ext w
    have hp (s : NNReal) (hs : s ≤ t) := stoppedPath_apply_of_le t w s hs
    exact ⟨hfwd w (stoppedPath t w) (fun s hs => (hp s hs).symm), hfwd _ w hp⟩
  have hp : Measurable[canonicalFiltration (alpha := Vec d) t] (stoppedPath (alpha := Vec d) t) := by
    let : MeasurableSpace (ContinuousPath (Vec d)) := canonicalFiltration (alpha := Vec d) t
    apply ContinuousMap.measurable_iff_eval.2
    intro s
    rw [show (fun w => stoppedPath t w s) = coordinateProcess (alpha := Vec d) (min s t) from rfl]
    exact (measurable_coordinateProcess_canonicalFiltration (min s t)).mono
      ((canonicalFiltration (alpha := Vec d)).mono (min_le_right _ _)) le_rfl
  change MeasurableSet[canonicalFiltration (alpha := Vec d) t] {w | F w ≤ (t : ℝ≥0∞)}
  rw [he]
  exact (measurableSet_le hF measurable_const).preimage hp

/-- All absolute hit and exit times in the restart argument are stopping
times. The first chosen cell is a measurable function of the hit location. -/
theorem exit_hitExit_restart_times (V V' : ℕ → Set (Vec d))
    (hV : ∀ i, MeasurableSet (V i)) (hclosed : IsClosed (⋃ i, V i)) (hopen : ∀ i, IsOpen (V' i))
    (n : ℕ) :
    IsStoppingTime (canonicalFiltration (alpha := Vec d)) (iteratedStoppingTime (hitExitTime V V') n) ∧
    IsStoppingTime (canonicalFiltration (alpha := Vec d))
      (fun w => let e := iteratedStoppingTime (hitExitTime V V') n w
                e + hitTime (⋃ i, V i) (shift (e.untopD 0) w)) ∧
    Measurable (familyIndex V) := by
  have hCycle := isStoppingTime_hitExitTime V V' hV hclosed hopen
  have hHit : IsStoppingTime (canonicalFiltration (alpha := Vec d)) (hitTime (⋃ i, V i)) :=
    isStoppingTime_exitTime _ hclosed.isOpen_compl
  have hIter (n : ℕ) :
      IsStoppingTime (canonicalFiltration (alpha := Vec d)) (iteratedStoppingTime (hitExitTime V V') n) := by
    induction n with
    | zero => exact isStoppingTime_const _ _
    | succ n ih =>
      simpa only [iteratedStoppingTime] using exit_isStoppingTime_add_shift hCycle ih
  exact ⟨hIter n, exit_isStoppingTime_add_shift (hIter n) hHit, measurable_familyIndex V hV⟩

/-- The selected cell index is measurable in the stopped sigma-algebra of
the corresponding absolute hit time. -/
theorem exit_restart_selection_measurable (V V' : ℕ → Set (Vec d))
    (hV : ∀ i, MeasurableSet (V i)) (hclosed : IsClosed (⋃ i, V i)) (hopen : ∀ i, IsOpen (V' i))
    (n : ℕ) :
    let T (w : ContinuousPath (Vec d)) :=
      let e := iteratedStoppingTime (hitExitTime V V') n w
      e + hitTime (⋃ i, V i) (shift (e.untopD 0) w)
    ∃ hT : IsStoppingTime (canonicalFiltration (alpha := Vec d)) T,
      Measurable[hT.measurableSpace] (fun w => familyIndex V (w ((T w).untopD 0))) := by
  intro T
  have h := exit_hitExit_restart_times V V' hV hclosed hopen n
  exact ⟨h.2.1, h.2.2.comp (measurable_eval_untopD_stoppingTime_stopped T h.2.1)⟩

end SpontaneousStochasticity.Goodexit
