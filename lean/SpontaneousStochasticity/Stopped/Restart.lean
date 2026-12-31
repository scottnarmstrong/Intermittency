module

public import SpontaneousStochasticity.Stopped.Terminal
public import SpontaneousStochasticity.Stopped.SelectedData
public import SpontaneousStochasticity.Interfaces.Killedgraph
public import SpontaneousStochasticity.Interfaces.Pathmod
import MarkovProcess.Path.ExitTimeShift
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! # Restart and the stopped martingale under the selected law -/

public section

namespace SpontaneousStochasticity.Stopped

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory ProbabilityTheory Set
open Interfaces.Closed Interfaces.Event Interfaces.Gridselect Interfaces.Killedgraph
open Interfaces.Occupation Interfaces.Pathmod
open scoped Distributions ENNReal NNReal

noncomputable section

variable {d : ℕ}

/-- An integral against a finite measure mixed with the selected path family. -/
theorem stopped_integral_bind (L : Vec d → PathLaw d)
    (hL : Measurable (fun x => (L x).toMeasure)) (s : ℝ≥0)
    (μ : Measure (ContinuousPath (Vec d))) [IsFiniteMeasure μ]
    {F : ContinuousPath (Vec d) → ℝ} (hF : Measurable F) {b : ℝ} (hb : ∀ w, ‖F w‖ ≤ b) :
    (∫ w, F w ∂(μ.bind (fun w => (L (w s)).toMeasure))) =
      ∫ w, (∫ v, F v ∂(L (w s)).toMeasure) ∂μ := by
  let K : Kernel (ContinuousPath (Vec d)) (ContinuousPath (Vec d)) :=
    ⟨fun w => (L (w s)).toMeasure, hL.comp (ContinuousPath.measurable_coordinateProcess s)⟩
  let : IsMarkovKernel K := ⟨fun w => (L (w s)).2⟩
  have hI : Integrable F (K ∘ₘ μ) := Integrable.of_bound hF.aestronglyMeasurable b (ae_of_all _ hb)
  change (∫ w, F w ∂(K ∘ₘ μ)) = _
  rw [Measure.comp_eq_comp_const_apply] at hI ⊢
  exact (Kernel.integral_comp hI).trans (by simp only [Kernel.const_apply]; rfl)

/-- The hypothesis is `l.killed.graph` (exit measurable). -/
theorem stopped_survival_past_cond (h_exit : killedGraphExitMeasurableStmt)
    (M : ℕ+) (t : ℝ≥0) :
    MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) t]
      {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime (triadicCube d M : Set _) w} :=
  (h_exit d M).1.measurableSet_gt t

/-- Under the selected law the stopped process is the conditional expectation of the
discounted occupation. Inputs are e.killed.identification, `e.limit.markov` (future law) and
`l.killed.graph` (exit measurable). -/
theorem stopped_existence_cond (h_killed : killedIdentificationStmt)
    (h_future : limitMarkovFutureLawStmt) (h_exit : killedGraphExitMeasurableStmt)
    [NeZero d] (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {A : Set (ShellSequence d)} (hA : A ⊆ OmegaReg d gamma)
    (L : A → Vec d → PathLaw d) (hsel : selectedOnEvent hd hg hA L)
    (huni : ∀ j : A, Interfaces.Markov.selectedCompactUniform hd hg ⟨j.1, hA j.2⟩ (L j))
    (j : A) (x : Vec d) (M : ℕ+) {lam : ℝ} (hlam : 0 < lam)
    (f : 𝓓(triadicCube d M, ℝ)) (u : C(Vec d, ℝ))
    (hu : isZeroKilledResolvent hd hg ⟨j.1, hA j.2⟩ 0 (pow_pos zero_lt_three M.val)
      ⟨lam, hlam⟩ (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) ⟨⇑f, f.continuous⟩) u) :
    Martingale (stoppedPotentialProcess (triadicCube d M) lam u ⟨⇑f, f.continuous⟩)
      ContinuousPath.canonicalFiltration (L j x).toMeasure := by
  let Q := triadicCube d M
  let f' : C(Vec d, ℝ) := ⟨f, f.continuous⟩
  let Y := Viscous.occupationIntegral (Q : Set (Vec d)) lam f'
  let X := stoppedPotentialProcess Q lam u f'
  let μ := (L j x).toMeasure
  let F := ContinuousPath.canonicalFiltration (alpha := Vec d)
  have hu0 : ∀ y ∉ (Q : Set (Vec d)), u y = 0 := hu.1
  have hf0 : ∀ y ∉ (Q : Set (Vec d)), f' y = 0 := f.zero_on_compl
  obtain ⟨a, _, hua⟩ := stopped_potential_bounded M u hu0
  obtain ⟨b, hb, hfb⟩ := stopped_potential_bounded M f' hf0
  have hYm := measurable_occupationIntegral_stopped Q.isOpen lam f'.continuous.measurable
  have hYb := norm_occupationIntegral_stopped_le (Q := (Q : Set (Vec d))) hlam hb hfb
  have hY : Integrable Y μ := Integrable.of_bound hYm.aestronglyMeasurable _ (ae_of_all _ hYb)
  have had : StronglyAdapted F X := stoppedPotentialProcess_adapted hu0
  refine (martingale_condExp Y F μ).congr had fun t => ?_
  let S := {w : ContinuousPath (Vec d) | (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set _) w}
  have hSF : MeasurableSet[F t] S := stopped_survival_past_cond h_exit M t
  have hS : MeasurableSet S := F.le t S hSF
  let shift := ContinuousPath.shift (alpha := Vec d) t
  have hshift : Measurable shift := ContinuousPath.measurable_shift_fixed t
  let eval := ContinuousPath.coordinateProcess (alpha := Vec d) t
  have heval : Measurable eval := ContinuousPath.measurable_coordinateProcess t
  let D := fun w => u (eval w) - Y (shift w)
  have hDm : Measurable D := (u.continuous.measurable.comp heval).sub (hYm.comp hshift)
  have hDb (w : ContinuousPath (Vec d)) : ‖D w‖ ≤ a + b * lam⁻¹ :=
    (norm_sub_le _ _).trans (add_le_add (hua _) (hYb _))
  have hD : Integrable (S.indicator D) μ :=
    (Integrable.of_bound hDm.aestronglyMeasurable _ (ae_of_all _ hDb)).indicator hS
  let e := Real.exp (-lam * (t : ℝ))
  have hdiff (w : ContinuousPath (Vec d)) : X t w = Y w + e * S.indicator D w := by
    change stoppedPotentialProcess Q lam u f' t w =
      Viscous.occupationIntegral Q lam f' w + e * S.indicator D w
    rw [stoppedPotentialProcess_eq_past hu0, stopped_occupation_split Q.isOpen hlam
      f'.continuous.measurable hb hfb t w]
    by_cases hw : (t : ℝ≥0∞) < ContinuousPath.exitTime (Q : Set (Vec d)) w
    · rw [indicator_of_mem (show w ∈ S from hw), stoppedObservation]
      simp only [ite_eq_left hw, D, e, eval, Y, shift, ContinuousPath.coordinateProcess]
      ring
    · rw [indicator_of_notMem (show w ∉ S from hw), stoppedObservation]
      simp only [ite_eq_right hw, mul_zero, zero_add, add_zero]
  have hX : Integrable (X t) μ :=
    (hY.add (hD.const_mul e)).congr (ae_of_all _ fun w => (hdiff w).symm)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (F.le t) hY
    (fun _ _ _ => hX.integrableOn) ?_ (had t).aestronglyMeasurable
  intro B hB _
  have hSB : MeasurableSet[F t] (S ∩ B) := hSF.inter hB
  have hB' : MeasurableSet B := F.le t _ hB
  have hSB' : MeasurableSet (S ∩ B) := hS.inter hB'
  let K : Kernel (ContinuousPath (Vec d)) (ContinuousPath (Vec d)) :=
    ⟨fun w => (L j (eval w)).toMeasure, (measurable_stopped_selectedMeasure hd hg (hsel j)).comp heval⟩
  let : IsMarkovKernel K := ⟨fun w => (L j (eval w)).2⟩
  have hmap : (μ.restrict (S ∩ B)).map shift = K ∘ₘ (μ.restrict (S ∩ B)) :=
    h_future d hd gamma hg A hA L hsel huni j x t (S ∩ B) hSB
  have hE := StoppingTime.setIntegral_integral_kernel_of_restrict_map μ K shift hshift
    (S ∩ B) hmap Y hYm.stronglyMeasurable _ hYb
  have huY : ∀ w ∈ S ∩ B, u (eval w) = ∫ v, Y v ∂(K w) := by
    intro w hw
    exact h_killed d hd gamma hg A hA L hsel j (w t) M
      (ContinuousPath.mem_of_lt_exitTime (Q : Set (Vec d)) w t hw.1) lam hlam f' hf0 u hu
  have hU : Integrable (fun w => u (eval w)) μ := Integrable.of_bound
    (u.continuous.measurable.comp heval).aestronglyMeasurable a (ae_of_all _ fun w => hua (eval w))
  have hYs : Integrable (Y ∘ shift) μ := Integrable.of_bound (hYm.comp hshift).aestronglyMeasurable
    (b * lam⁻¹) (ae_of_all _ fun w => hYb (shift w))
  have hDi : (∫ w in S ∩ B, D w ∂μ) = 0 := by
    change (∫ w in S ∩ B, u (eval w) - (Y ∘ shift) w ∂μ) = 0
    rw [integral_sub hU.integrableOn hYs.integrableOn, sub_eq_zero]
    exact (setIntegral_congr_fun hSB' huY).trans hE
  calc
    _ = ∫ w in B, Y w + e * S.indicator D w ∂μ :=
      setIntegral_congr_fun hB' fun w _ => hdiff w
    _ = _ := by
      rw [integral_add hY.integrableOn (hD.const_mul e).integrableOn, integral_const_mul,
        integral_indicator hS, Measure.restrict_restrict hS, hDi, mul_zero, add_zero]

end

end SpontaneousStochasticity.Stopped
