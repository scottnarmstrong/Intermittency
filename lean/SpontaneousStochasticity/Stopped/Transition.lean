module

public import SpontaneousStochasticity.Stopped.Restart
import SpontaneousStochasticity.Stopped.Endpoint
import SpontaneousStochasticity.Stopped.Laplace
import MarkovProcess.Path.ExitTimeShift
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # The killed transition identity for every bounded Borel test -/

public section

namespace SpontaneousStochasticity.Stopped

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open Interfaces.Closed Interfaces.Event Interfaces.Gridselect Interfaces.Killedgraph
open Interfaces.Occupation Interfaces.Oplimit
open scoped Distributions ENNReal NNReal

noncomputable section

variable {d : ℕ}

private theorem stopped_surviving_terminal_integrals {Q : TopologicalSpace.Opens (Vec d)}
    {lam : ℝ} (hlam : 0 < lam) {u f : C(Vec d, ℝ)}
    (hu : ∀ y ∉ (Q : Set (Vec d)), u y = 0)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hua : ∀ y, ‖u y‖ ≤ a) (hfb : ∀ y, ‖f y‖ ≤ b)
    (law : PathLaw d) (hm : Martingale (stoppedPotentialProcess Q lam u f)
      ContinuousPath.canonicalFiltration law.toMeasure)
    (s : ℝ≥0) (B : Set (ContinuousPath (Vec d)))
    (hB : MeasurableSet[ContinuousPath.canonicalFiltration s] B)
    (hBS : ∀ w ∈ B, (s : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w) :
    (∫ w in B, Viscous.occupationIntegral Q lam f (ContinuousPath.shift s w) ∂law.toMeasure) =
      ∫ w in B, u (w s) ∂law.toMeasure := by
  let μ := law.toMeasure
  let F := ContinuousPath.canonicalFiltration (alpha := Vec d)
  let Y := Viscous.occupationIntegral (Q : Set (Vec d)) lam f
  let X := stoppedPotentialProcess Q lam u f
  let p := stoppedPastOccupation (Q : Set (Vec d)) lam f s
  let e := Real.exp (-lam * (s : ℝ))
  have hB' : MeasurableSet B := F.le s _ hB
  have hYm := measurable_occupationIntegral_stopped Q.isOpen lam f.continuous.measurable
  have hYb := norm_occupationIntegral_stopped_le (Q := (Q : Set (Vec d))) hlam hb hfb
  have hY : Integrable Y μ := Integrable.of_bound hYm.aestronglyMeasurable _ (ae_of_all _ hYb)
  have hYs : Integrable (Y ∘ ContinuousPath.shift s) μ := Integrable.of_bound
    (hYm.comp (ContinuousPath.measurable_shift_fixed s)).aestronglyMeasurable _
    (ae_of_all _ fun w => hYb (ContinuousPath.shift s w))
  have hU : Integrable (fun w : ContinuousPath (Vec d) => u (w s)) μ := Integrable.of_bound
    (u.continuous.measurable.comp (ContinuousPath.measurable_coordinateProcess s)).aestronglyMeasurable
    a (ae_of_all _ fun w => hua (w s))
  have ht := (stopped_martingale_terminal hlam hu ha hb hua hfb law hm).2.2 s
  have hXY : (∫ w in B, X s w ∂μ) = ∫ w in B, Y w ∂μ := by
    exact (setIntegral_congr_ae hB' (ht.mono fun w hw _ => hw)).trans
      (setIntegral_condExp (F.le s) hY hB)
  have hdiff : ∀ w ∈ B, X s w - Y w = e * (u (w s) - Y (ContinuousPath.shift s w)) := by
    intro w hw
    change stoppedPotentialProcess Q lam u f s w - Viscous.occupationIntegral Q lam f w = _
    rw [stoppedPotentialProcess_eq_past hu, stopped_occupation_split Q.isOpen hlam
      f.continuous.measurable hb hfb s w, stoppedObservation, ite_eq_left (hBS w hw),
      ite_eq_left (hBS w hw)]
    change e * u (w s) + p w - (p w + e * Y (ContinuousPath.shift s w)) = _
    ring
  have hzero : (∫ w in B, e * (u (w s) - Y (ContinuousPath.shift s w)) ∂μ) = 0 := by
    rw [← setIntegral_congr_fun hB' hdiff, integral_sub (hm.integrable s).integrableOn hY.integrableOn,
      hXY, sub_self]
  rw [integral_const_mul] at hzero
  change e * (∫ w in B, u (w s) - (Y ∘ ContinuousPath.shift s) w ∂μ) = 0 at hzero
  rw [integral_sub hU.integrableOn hYs.integrableOn, mul_eq_zero, sub_eq_zero] at hzero
  exact (hzero.resolve_left (Real.exp_pos _).ne').symm

/-- The transition identity integrated over a past event. The hypotheses are e.killed.identification
and `l.killed.graph` (exit measurable). -/
theorem stopped_transition_event_cond (h_killed : killedIdentificationStmt)
    (h_exit : killedGraphExitMeasurableStmt)
    [NeZero d] (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {P : ProbabilityMeasure (ShellSequence d)} {Acc A : Set (ShellSequence d)}
    (hAcc : isClosedCubeEvent hd hg P Acc) (hA : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) (hsel : selectedOnEvent hd hg hA L)
    (j : A) (hj : j.1 ∈ Acc) (M : ℕ+) (law : PathLaw d)
    (hTests : ∀ (lam : ℝ) (hlam : 0 < lam) (f : 𝓓(triadicCube d M, ℝ)) (u : C(Vec d, ℝ)),
      isZeroKilledResolvent hd hg ⟨j.1, hA j.2⟩ 0 (pow_pos zero_lt_three M.val)
        ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) ⟨⇑f, f.continuous⟩) u →
      Martingale (stoppedPotentialProcess (triadicCube d M) lam u ⟨⇑f, f.continuous⟩)
        ContinuousPath.canonicalFiltration law.toMeasure)
    (s t : ℝ≥0) (B : Set (ContinuousPath (Vec d)))
    (hB : MeasurableSet[ContinuousPath.canonicalFiltration s] B)
    (g : Vec d → ℝ) (hg' : Measurable g) (c : ℝ) (hc : 0 ≤ c) (hgc : ∀ y, ‖g y‖ ≤ c) :
    (∫ w in B, stoppedObservation (triadicCube d M) g (s + t) w ∂law.toMeasure) =
      ∫ w in B, (if (s : ℝ≥0∞) < ContinuousPath.exitTime (triadicCube d M : Set _) w then
        ∫ v, stoppedObservation (triadicCube d M) g t v ∂(L j (w s)).toMeasure else 0)
        ∂law.toMeasure := by
  let Q := triadicCube d M
  let μ := law.toMeasure
  let F := ContinuousPath.canonicalFiltration (alpha := Vec d)
  let S := {w : ContinuousPath (Vec d) | (s : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w}
  let past := μ.restrict (S ∩ B)
  let shift := ContinuousPath.shift (alpha := Vec d) s
  let mix (w : ContinuousPath (Vec d)) := (L j (w s)).toMeasure
  let μ₁ := past.map shift
  let μ₂ := past.bind mix
  have hSF : MeasurableSet[F s] S := stopped_survival_past_cond h_exit M s
  have hS : MeasurableSet S := F.le s _ hSF
  have hSB : MeasurableSet[F s] (S ∩ B) := hSF.inter hB
  have hSB' : MeasurableSet (S ∩ B) := F.le s _ hSB
  have hshift : Measurable shift := ContinuousPath.measurable_shift_fixed s
  have hL := measurable_stopped_selectedMeasure hd hg (hsel j)
  have hmix : Measurable mix := hL.comp (ContinuousPath.measurable_coordinateProcess s)
  let : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map _ _
  let : IsFiniteMeasure μ₂ := ⟨by
    change past.bind mix univ < ⊤
    rw [Measure.bind_apply MeasurableSet.univ hmix.aemeasurable]
    simp only [mix, measure_univ, lintegral_one]
    exact measure_lt_top _ _⟩
  have hocc (lam : ℝ) (hlam : 0 < lam) (f : 𝓓(Q, ℝ)) :
      (∫ w, Viscous.occupationIntegral Q lam f w ∂μ₁) =
        ∫ w, Viscous.occupationIntegral Q lam f w ∂μ₂ := by
    let f' : C(Vec d, ℝ) := ⟨f, f.continuous⟩
    have hf0 : ∀ y ∉ (Q : Set (Vec d)), f' y = 0 := f.zero_on_compl
    let Y := Viscous.occupationIntegral (Q : Set (Vec d)) lam f'
    obtain ⟨u, hu, _⟩ := stopped_potential_existsUnique hd hg hAcc ⟨j.1, hA j.2⟩ hj M ⟨lam, hlam⟩ f'
    have hu0 : ∀ y ∉ (Q : Set (Vec d)), u y = 0 := hu.1
    obtain ⟨a, ha, hua⟩ := stopped_potential_bounded M u hu0
    obtain ⟨b, hb, hfb⟩ := stopped_potential_bounded M f' hf0
    have hYm : Measurable Y := measurable_occupationIntegral_stopped Q.isOpen lam f'.continuous.measurable
    have hYb : ∀ w, ‖Y w‖ ≤ b * lam⁻¹ := norm_occupationIntegral_stopped_le hlam hb hfb
    calc
      _ = ∫ w in S ∩ B, Y (shift w) ∂μ :=
        integral_map hshift.aemeasurable hYm.aestronglyMeasurable
      _ = ∫ w in S ∩ B, u (w s) ∂μ :=
        stopped_surviving_terminal_integrals hlam hu0 ha hb hua hfb law
          (hTests lam hlam f u hu) s _ hSB (fun _ hw => hw.1)
      _ = ∫ w in S ∩ B, (∫ v, Y v ∂mix w) ∂μ := by
        apply setIntegral_congr_fun hSB'
        intro w hw
        exact h_killed d hd gamma hg A hA L hsel j (w s) M
          (ContinuousPath.mem_of_lt_exitTime (Q : Set (Vec d)) w s hw.1) lam hlam f' hf0 u hu
      _ = _ := (stopped_integral_bind (L j) hL s past hYm hYb).symm
  have hsmooth := stopped_smooth_observation_eq μ₁ μ₂ hocc t
  have hobs := stopped_observation_eq_of_smooth t μ₁ μ₂ hsmooth g hg'
  have hg_obs : Measurable (stoppedObservation (Q : Set (Vec d)) g t) :=
    (measurable_stoppedObservation_joint Q.isOpen hg').comp
      (measurable_id.prodMk measurable_const)
  have hbound := norm_stoppedObservation_le (Q := (Q : Set (Vec d))) hc hgc t
  rw [show (∫ w, stoppedObservation Q g t w ∂μ₁) =
      ∫ w in S ∩ B, stoppedObservation Q g t (shift w) ∂μ from
      integral_map hshift.aemeasurable hg_obs.aestronglyMeasurable] at hobs
  rw [show (∫ w, stoppedObservation Q g t w ∂μ₂) =
      ∫ w in S ∩ B, ∫ v, stoppedObservation Q g t v ∂mix w ∂μ from
      stopped_integral_bind (L j) hL s past hg_obs hbound] at hobs
  simp only [← Measure.restrict_restrict hS, ← integral_indicator hS] at hobs
  convert hobs using 1
  · apply integral_congr_ae
    exact ae_of_all _ fun w => by
      classical
      rw [stoppedObservation_add, indicator_apply]
      rfl
  · apply integral_congr_ae
    exact ae_of_all _ fun w => by
      classical
      rw [indicator_apply]
      rfl

end

end SpontaneousStochasticity.Stopped
