module

public import SpontaneousStochasticity.Markov.Deterministic
public import SpontaneousStochasticity.Markov.Selection
import SpontaneousStochasticity.Markov.CompactError
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Reversal.Mean
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Deterministic restart for the selected path family -/

public section

namespace SpontaneousStochasticity.Markov

open Filter Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open Interfaces.Gridselect Interfaces.Lpselect Interfaces.Markov Interfaces.Tight
open scoped BoundedContinuousFunction NNReal ProbabilityTheory Topology

/-- Weak continuity implies measurability for the probability-law sigma-algebra. -/
theorem measurable_selected_of_continuous {d : ℕ} {L : Vec d → PathLaw d}
    (hL : Continuous L) : Measurable L := by
  have hb : @Measurable _ _ inferInstance (borel (PathLaw d)) L := hL.borel_measurable.mono
    (le_of_eq BorelSpace.measurable_eq.symm) le_rfl
  exact Measurable.subtype_mk (Reversal.measurable_reversal_toMeasure hb)

private theorem markov_viscous_test {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : Ioi (0 : ℝ)) (x : Vec d) (t : ℝ≥0)
    (Xi F : ContinuousPath (Vec d) →ᵇ ℝ)
    (hXi : Measurable[ContinuousPath.canonicalFiltration t] Xi) :
    let V := Viscous.livePathLawFor hd hg j nu
    (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(V x).toMeasure) =
      ∫ w, Xi w * (∫ u, F u ∂(V (w t)).toMeasure) ∂(V x).toMeasure := by
  intro V
  obtain ⟨_, hM⟩ := (Viscous.livePathLawFor_isViscousPathFamily hd hg j nu).1
  let Q := selectedPathKernel V hM.1
  exact integral_mul_of_deterministic_restart Q x t
    (deterministic_restart_of_isStrongMarkovPathFamily hM x t)
    Xi F hXi Xi.isBounded_range F.continuous.measurable F.isBounded_range

private theorem markov_transition_error_eq {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (nu : Ioi (0 : ℝ)) (L : Vec d → PathLaw d) (hL : Continuous L)
    (x : Vec d) (t : ℝ≥0) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ)
    (hXi : Measurable[ContinuousPath.canonicalFiltration t] Xi) :
    let V := Viscous.livePathLawFor hd hg j nu
    (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(V x).toMeasure) -
      (∫ w, Xi w * (∫ u, F u ∂(L (w t)).toMeasure) ∂(V x).toMeasure) =
    ∫ w, Xi w * ((∫ u, F u ∂(V (w t)).toMeasure) -
      ∫ u, F u ∂(L (w t)).toMeasure) ∂(V x).toMeasure := by
  intro V
  rw [markov_viscous_test hd hg j nu x t Xi F hXi]
  obtain ⟨_, hM⟩ := (Viscous.livePathLawFor_isViscousPathFamily hd hg j nu).1
  let Q := selectedPathKernel V hM.1
  have hl : Measurable (fun w : ContinuousPath (Vec d) => Xi w *
      (∫ u, F u ∂(V (w t)).toMeasure)) :=
    Xi.continuous.measurable.mul
      ((F.continuous.stronglyMeasurable.integral_kernel (κ := Q)).measurable.comp
        (ContinuousPath.continuous_eval t).measurable)
  have hr : Measurable (fun w : ContinuousPath (Vec d) => Xi w *
      (∫ u, F u ∂(L (w t)).toMeasure)) :=
    (Xi.continuous.mul ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction F
      |>.comp hL).comp (ContinuousPath.continuous_eval t))).measurable
  have hbound (M : Vec d → PathLaw d) (w : ContinuousPath (Vec d)) :
      ‖Xi w * (∫ u, F u ∂(M (w t)).toMeasure)‖ ≤ ‖Xi‖ * ‖F‖ := by
    rw [norm_mul]
    exact mul_le_mul (Xi.norm_coe_le_norm _) (norm_pathLaw_integral_le _ _)
      (norm_nonneg _) (norm_nonneg _)
  rw [← integral_sub (Integrable.of_bound hl.aestronglyMeasurable _ (ae_of_all _ (hbound V)))
      (Integrable.of_bound hr.aestronglyMeasurable _ (ae_of_all _ (hbound L)))]
  exact integral_congr_ae (ae_of_all _ fun w => (mul_sub (Xi w) _ _).symm)

private theorem markov_limit_test {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma}
    {L : Vec d → PathLaw d} (hfixed : isSelectedPathLaw hd hg j L)
    (hmove : selectedFromMovingStarts hd hg j L) (hT : viscousTightFromCompacts hd hg j)
    (x : Vec d) (t : ℝ≥0) (Xi F : ContinuousPath (Vec d) →ᵇ ℝ)
    (hXi : Measurable[ContinuousPath.canonicalFiltration t] Xi) :
    (∫ w, Xi w * F (ContinuousPath.shift t w) ∂(L x).toMeasure) =
      ∫ w, Xi w * (∫ u, F u ∂(L (w t)).toMeasure) ∂(L x).toMeasure := by
  have hL := continuous_selected_of_moving hd hg hfixed hmove
  let : (comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  let X := Xi * F.compContinuous ⟨ContinuousPath.shift t, ContinuousPath.continuous_shift_fixed t⟩
  let U := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun y => ∫ u, F u ∂(L y).toMeasure)
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp hL)
    ‖F‖ (fun y => norm_pathLaw_integral_le (L y) F)
  let Y := Xi * U.compContinuous ⟨ContinuousPath.eval t, ContinuousPath.continuous_eval t⟩
  have hweak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hfixed x)
  have hdiff := (hweak X).sub (hweak Y)
  have hz := (limitMarkov_compactError_tendsto hd hg hfixed hmove hT x t Xi F).congr
    (fun nu => (markov_transition_error_eq hd hg j nu L hL x t Xi F hXi).symm)
  exact sub_eq_zero.mp (tendsto_nhds_unique hdiff hz)

/-- Selection yields a deterministic-time restart on every event of the raw
filtration, with the whole shifted future as the test. -/
theorem selected_deterministic_restart {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma}
    {L : Vec d → PathLaw d} (hfixed : isSelectedPathLaw hd hg j L)
    (hmove : selectedFromMovingStarts hd hg j L) (hT : viscousTightFromCompacts hd hg j)
    (hL : Measurable L)
    (x : Vec d) (t : ℝ≥0) (A : Set (ContinuousPath (Vec d)))
    (hA : MeasurableSet[ContinuousPath.canonicalFiltration t] A) :
    ((L x).toMeasure.restrict A).map (ContinuousPath.shift t) =
      ((selectedPathKernel L hL).comap (ContinuousPath.eval t)
        (ContinuousPath.continuous_eval t).measurable) ∘ₘ (L x).toMeasure.restrict A := by
  apply restart_of_stoppedPath_tests (selectedPathKernel L hL) x t _ A hA
  intro Xi F
  have hS : Measurable[ContinuousPath.canonicalFiltration t]
      (ContinuousPath.stoppedPath (alpha := Vec d) t) :=
    Measurable.of_comap_le (markov_stoppedPath_comap t).le
  exact markov_limit_test hd hg hfixed hmove hT x t
    (Xi.compContinuous ⟨ContinuousPath.stoppedPath t, ContinuousPath.continuous_stoppedPath_operator t⟩)
    F (Xi.continuous.measurable.comp hS)

private theorem markov_mul_times {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma}
    {L : Vec d → PathLaw d} (hfixed : isSelectedPathLaw hd hg j L)
    (hmove : selectedFromMovingStarts hd hg j L) (hT : viscousTightFromCompacts hd hg j)
    (hL : Measurable L)
    (x : Vec d) (t s : ℝ≥0) (Xi : ContinuousPath (Vec d) → ℝ)
    (hXi : Measurable[ContinuousPath.canonicalFiltration t] Xi)
    (hBXi : Bornology.IsBounded (range Xi))
    (f : Vec d → ℝ) (hf : Measurable f) (hBf : Bornology.IsBounded (range f)) :
    (∫ w, Xi w * f (w (t + s)) ∂(L x).toMeasure) =
      ∫ w, Xi w * (∫ u, f (u s) ∂(L (w t)).toMeasure) ∂(L x).toMeasure := by
  have h := integral_mul_of_deterministic_restart (selectedPathKernel L hL) x t
    (selected_deterministic_restart hd hg hfixed hmove hT hL x t)
    Xi (fun w => f (w s)) hXi hBXi (hf.comp (ContinuousPath.continuous_eval s).measurable)
    (hBf.subset (range_comp_subset_range (ContinuousPath.eval s) f))
  simpa only [ContinuousPath.shift_apply, selectedPathKernel_apply] using h

/-- The deterministic Markov identity and its bounded measurable extension.
Hypothesis: the statement of `l.selection`. -/
theorem limitMarkovStmt_cond (h_select : selectionLemmaStmt) : limitMarkovStmt := by
  intro d hd gamma hg P cc hcc c hc _ A hA k _ j hj neg sample L hL transition
  obtain ⟨hkill, htight⟩ := selected_event_premises hd hg P cc hcc c hc A hA k j hj neg
  have hmove := selected_from_moving_cond h_select hd hg hkill htight hL
  have hmeas := measurable_selected_of_continuous (continuous_selected_of_moving hd hg hL hmove)
  have hM := markov_mul_times hd hg hL hmove htight hmeas
  refine ⟨?_, hM, ?_, ?_⟩
  · intro x t s l r _ hrt f g Xi
    let B : ContinuousPath (Vec d) →ᵇ ℝ := ∏ i,
      (g i).compContinuous ⟨ContinuousPath.eval (r i), ContinuousPath.continuous_eval (r i)⟩
    have hB (w : ContinuousPath (Vec d)) : B w = Xi w := by
      simp only [B, Xi, BoundedContinuousFunction.prod_apply,
        BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, ContinuousPath.eval_apply]
    have hXi : Measurable[ContinuousPath.canonicalFiltration t] Xi := by
      have hcoord (i : Fin l) : Measurable[ContinuousPath.canonicalFiltration t]
          (ContinuousPath.eval (alpha := Vec d) (r i)) :=
        (ContinuousPath.measurable_coordinateProcess_canonicalFiltration (r i)).mono
          (ContinuousPath.canonicalFiltration.mono (hrt i)) le_rfl
      exact Finset.measurable_fun_prod _ fun i _ => (g i).continuous.measurable.comp (hcoord i)
    exact hM x t s Xi hXi (by
      have he : (B : ContinuousPath (Vec d) → ℝ) = Xi := funext hB
      exact he ▸ B.isBounded_range) f f.continuous.measurable f.isBounded_range
  · intro t s f hf hb
    funext x
    simpa only [one_mul] using hM x t s (fun _ => 1) measurable_const
      (by simp only [range_const]; exact Bornology.isBounded_singleton) f hf hb
  · intro t
    funext x
    exact integral_eq_const (ae_of_all _ fun _ => rfl)

end SpontaneousStochasticity.Markov
