module

public import LagrangianIntermittency.Frozen.Defs.stoppedTime
public import SpontaneousStochasticity.Frozen.Defs.IsStrongMarkovPathFamily
public import Mathlib.Probability.Martingale.Basic
import SpontaneousStochasticity.Viscous.Stopped.Dirichlet

/-!
# Stopped Dynkin identities give martingales (*Lagrangian intermittency*, Proposition 4.4(b), 07:25–26)

For a strong Markov path family, if `𝔼^y[V(X_{t∧T}) + ∫_0^{t∧T} F(X_s) ds] = V(y)` for every
`y ∈ U` and every `t`, with `V` and `F` bounded Borel and `U` open, then
`V(X_{t∧T}) + ∫_0^{t∧T} F(X_s) ds` is a martingale under `𝖯^x` for every `x ∈ U`: the Markov
property at a deterministic time `s` on `{s < T}`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization MarkovProcess SpontaneousStochasticity Set
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Process

variable {d : ℕ}

/-- The stopped functional `V(X_τ) + ∫_0^τ F(X_s) ds` is measurable with respect to any
σ-algebra which makes `τ ≤ t` and the coordinates up to time `t` measurable. -/
private theorem ljdir_measurable_stopped {α : Type*} [MeasurableSpace α] {t : ℝ≥0}
    {X : ℝ≥0 → α → Vec d} (hXc : ∀ a, Continuous fun s => X s a)
    (hX : ∀ s ≤ t, Measurable (X s)) {τ : α → ℝ≥0} (hτ : Measurable τ) (hτt : ∀ a, τ a ≤ t)
    {V F : Vec d → ℝ} (hV : Measurable V) (hF : Measurable F) :
    Measurable fun a => V (X (τ a) a) + ∫ s in Ico (0 : ℝ) (τ a), F (X s.toNNReal a) := by
  have hu : Measurable (Function.uncurry fun s a => X (min s t) a) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
      (u := fun s a => X (min s t) a)
      (fun a => (hXc a).comp (continuous_id.min continuous_const))
      fun s => (hX _ (min_le_right _ _)).stronglyMeasurable).measurable
  refine Measurable.add ?_ ?_
  · have h : Measurable fun a => V (X (min (τ a) t) a) :=
      hV.comp (hu.comp (hτ.prodMk measurable_id))
    simpa only [min_eq_left (hτt _)] using h
  · let S : Set (α × ℝ) := {q | 0 ≤ q.2 ∧ q.2 < (τ q.1 : ℝ)}
    have hS : MeasurableSet S :=
      (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd
          (measurable_coe_nnreal_real.comp (hτ.comp measurable_fst)))
    have hG : Measurable (S.indicator fun q => F (X (min q.2.toNNReal t) q.1)) :=
      (hF.comp (hu.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk
        measurable_fst))).indicator hS
    have h := (hG.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
    convert h using 1
    funext a
    rw [← integral_indicator measurableSet_Ico]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    by_cases hs : s ∈ Ico (0 : ℝ) (τ a)
    · have hs' : (a, s) ∈ S := hs
      have hst : s.toNNReal ≤ t :=
        (Real.toNNReal_le_iff_le_coe.mpr hs.2.le).trans (hτt a)
      simp only [indicator_of_mem hs, indicator_of_mem hs', min_eq_left hst]
    · have hs' : (a, s) ∉ S := hs
      simp only [indicator_of_notMem hs, indicator_of_notMem hs']

private theorem ljdir_coe_stoppedTime (U : Set (Vec d)) (t : ℝ≥0) (p : ContinuousPath (Vec d)) :
    (stoppedTime U t p : ℝ≥0∞) = min (t : ℝ≥0∞) (ContinuousPath.exitTime U p) :=
  ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))

/-- `t ∧ T(U) ≤ t`. -/
theorem ljdir_stoppedTime_le (U : Set (Vec d)) (t : ℝ≥0) (p : ContinuousPath (Vec d)) :
    stoppedTime U t p ≤ t := by
  rw [← ENNReal.coe_le_coe, ljdir_coe_stoppedTime]
  exact min_le_left _ _

/-- `V(X_{t∧T}) + ∫_0^{t∧T} F(X_s) ds` is adapted to the canonical filtration. -/
theorem ljdir_stronglyAdapted {U : Set (Vec d)} (hU : IsOpen U) {V F : Vec d → ℝ}
    (hV : Measurable V) (hF : Measurable F) :
    StronglyAdapted ContinuousPath.canonicalFiltration
      (fun (t : ℝ≥0) (p : ContinuousPath (Vec d)) => V (p (stoppedTime U t p)) +
        ∫ s in Ico (0 : ℝ) (stoppedTime U t p), F (p s.toNNReal)) := by
  intro t
  have hτ : Measurable[ContinuousPath.canonicalFiltration t]
      (stoppedTime U t : ContinuousPath (Vec d) → ℝ≥0) := by
    refine measurable_of_Ioi fun c => ?_
    have h : stoppedTime U t ⁻¹' Ioi c =
        {p : ContinuousPath (Vec d) | c < t ∧ (c : ℝ≥0∞) < ContinuousPath.exitTime U p} := by
      ext p
      rw [mem_preimage, mem_Ioi, ← ENNReal.coe_lt_coe, ljdir_coe_stoppedTime, lt_min_iff,
        ENNReal.coe_lt_coe]
      rfl
    rw [h]
    by_cases hc : c < t
    · simp only [hc, true_and]
      exact ContinuousPath.canonicalFiltration.mono hc.le _
        (ContinuousPath.measurableSet_lt_exitTime_canonicalFiltration U hU c)
    · simp only [hc, false_and]
      exact @MeasurableSet.empty _ (ContinuousPath.canonicalFiltration t)
  refine Measurable.stronglyMeasurable ?_
  exact @ljdir_measurable_stopped d (ContinuousPath (Vec d))
    (ContinuousPath.canonicalFiltration t) t (fun s p => p s) (fun p => p.continuous)
    (fun s hs => (ContinuousPath.measurable_coordinateProcess_canonicalFiltration s).mono
      (ContinuousPath.canonicalFiltration.mono hs) le_rfl)
    _ hτ (ljdir_stoppedTime_le U t) V F hV hF

private theorem ljdir_intervalIntegrable {F : Vec d → ℝ} (hF : Measurable F) {D : ℝ}
    (hD : ∀ y, ‖F y‖ ≤ D) (p : ContinuousPath (Vec d)) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ => F (p s.toNNReal)) volume a b :=
  (intervalIntegrable_const (c := D)).mono_fun'
    (hF.comp (p.continuous.comp continuous_real_toNNReal).measurable).aestronglyMeasurable
    (ae_of_all _ fun _ => hD _)

/-- Before the exit time, the stopped functional at time `s + h` splits into the occupation up to
`s` and the stopped functional at time `h` of the shifted path. -/
private theorem ljdir_stopped_shift {U : Set (Vec d)} {V F : Vec d → ℝ} (hF : Measurable F)
    {D : ℝ} (hD : ∀ y, ‖F y‖ ≤ D) (s h : ℝ≥0) (p : ContinuousPath (Vec d))
    (hs : (s : ℝ≥0∞) < ContinuousPath.exitTime U p) :
    V (p (stoppedTime U (s + h) p)) +
        ∫ r in Ico (0 : ℝ) (stoppedTime U (s + h) p), F (p r.toNNReal) =
      (∫ r in Ico (0 : ℝ) s, F (p r.toNNReal)) +
        (V (ContinuousPath.shift s p (stoppedTime U h (ContinuousPath.shift s p))) +
          ∫ r in Ico (0 : ℝ) (stoppedTime U h (ContinuousPath.shift s p)),
            F (ContinuousPath.shift s p r.toNNReal)) := by
  set q := ContinuousPath.shift s p with hq
  have hτ : stoppedTime U (s + h) p = s + stoppedTime U h q := by
    rw [← ENNReal.coe_inj, ENNReal.coe_add, ljdir_coe_stoppedTime, ljdir_coe_stoppedTime,
      ← ContinuousPath.exitTime_shift_add U p s hs, ENNReal.coe_add, add_comm (s : ℝ≥0∞),
      min_add_add_right]
    exact add_comm _ _
  have hIco (a : ℝ≥0) (G : ℝ → ℝ) :
      ∫ r in Ico (0 : ℝ) a, G r = ∫ r in (0 : ℝ)..a, G r := by
    rw [integral_Ico_eq_integral_Ioc]
    exact (intervalIntegral.integral_of_le a.coe_nonneg).symm
  have hshift : ∫ r in (s : ℝ)..(s + stoppedTime U h q : ℝ≥0), F (p r.toNNReal) =
      ∫ r in (0 : ℝ)..(stoppedTime U h q), F (q r.toNNReal) := by
    have h1 := intervalIntegral.integral_comp_add_left (a := (0 : ℝ))
      (b := (stoppedTime U h q : ℝ)) (fun r : ℝ => F (p r.toNNReal)) (s : ℝ)
    rw [add_zero, ← NNReal.coe_add] at h1
    rw [← h1]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (NNReal.coe_nonneg _)] at hr
    simp only [hq, ContinuousPath.shift_apply]
    rw [Real.toNNReal_add s.coe_nonneg hr.1, Real.toNNReal_coe]
  rw [hτ, hIco, hIco, hIco,
    ← intervalIntegral.integral_add_adjacent_intervals
      (ljdir_intervalIntegrable hF hD p 0 s) (ljdir_intervalIntegrable hF hD p s _), hshift,
    show p (s + stoppedTime U h q) = q (stoppedTime U h q) by
      rw [hq, ContinuousPath.shift_apply]]
  ring

/-- **A stopped Dynkin identity at every starting point gives a martingale** (07:26): the Markov
property at a deterministic time before the exit from `U`. -/
theorem ljdir_martingale_of_dynkin {L : Vec d → PathLaw d} {K : SubMarkovKernelSemigroup (Vec d)}
    (hM : IsStrongMarkovPathFamily L K) {U : Set (Vec d)} (hU : IsOpen U)
    {V F : Vec d → ℝ} (hV : Measurable V) {C : ℝ} (hC : ∀ y, ‖V y‖ ≤ C)
    (hF : Measurable F) {D : ℝ} (hD : ∀ y, ‖F y‖ ≤ D)
    (hdyn : ∀ y ∈ U, ∀ t : ℝ≥0, (∫ p, (V (p (stoppedTime U t p)) +
      ∫ s in Ico (0 : ℝ) (stoppedTime U t p), F (p s.toNNReal)) ∂(L y).toMeasure) = V y)
    (x : Vec d) :
    Martingale (fun (t : ℝ≥0) (p : ContinuousPath (Vec d)) => V (p (stoppedTime U t p)) +
        ∫ s in Ico (0 : ℝ) (stoppedTime U t p), F (p s.toNNReal))
      ContinuousPath.canonicalFiltration (L x).toMeasure := by
  set Y := fun (t : ℝ≥0) (p : ContinuousPath (Vec d)) => V (p (stoppedTime U t p)) +
    ∫ s in Ico (0 : ℝ) (stoppedTime U t p), F (p s.toNNReal) with hY
  have had : StronglyAdapted ContinuousPath.canonicalFiltration Y :=
    ljdir_stronglyAdapted hU hV hF
  have hbound (t : ℝ≥0) (p : ContinuousPath (Vec d)) : ‖Y t p‖ ≤ C + D * t := by
    refine (norm_add_le _ _).trans (add_le_add (hC _) ?_)
    refine (norm_setIntegral_le_of_norm_le_const measure_Ico_lt_top fun s _ => hD _).trans ?_
    rw [Real.volume_real_Ico_of_le (NNReal.coe_nonneg _), sub_zero]
    exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr (ljdir_stoppedTime_le U t p))
      ((norm_nonneg _).trans (hD 0))
  let μ := (L x).toMeasure
  have hint (t : ℝ≥0) : Integrable (Y t) μ :=
    Integrable.of_bound
      ((had t).mono (ContinuousPath.canonicalFiltration.le t)).aestronglyMeasurable
      (C + D * t) (ae_of_all _ (hbound t))
  refine ⟨had, fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ContinuousPath.canonicalFiltration.le s)
    (hint t) (fun A _ _ => (hint s).integrableOn) (fun A hA _ => ?_)
    (had s).aestronglyMeasurable).symm
  obtain ⟨h, rfl⟩ := exists_add_of_le hst
  let S := {p : ContinuousPath (Vec d) | (s : ℝ≥0∞) < ContinuousPath.exitTime U p}
  have hS : MeasurableSet[ContinuousPath.canonicalFiltration (alpha := Vec d) s] S :=
    ContinuousPath.measurableSet_lt_exitTime_canonicalFiltration U hU s
  have hS' := ContinuousPath.canonicalFiltration.le s S hS
  rw [← integral_inter_add_sdiff hS' (hint s).integrableOn,
    ← integral_inter_add_sdiff hS' (hint (s + h)).integrableOn]
  congr 1
  swap
  · refine setIntegral_congr_fun ((ContinuousPath.canonicalFiltration.le s A hA).diff hS')
      fun p hp => ?_
    have hT : ContinuousPath.exitTime U p ≤ (s : ℝ≥0∞) := not_lt.mp hp.2
    have hτ : stoppedTime U (s + h) p = stoppedTime U s p := by
      rw [← ENNReal.coe_inj, ljdir_coe_stoppedTime, ljdir_coe_stoppedTime, min_eq_right hT,
        min_eq_right (hT.trans (ENNReal.coe_le_coe.mpr le_self_add))]
    simp only [hY, hτ]
  let J (p : ContinuousPath (Vec d)) := ∫ r in Ico (0 : ℝ) s, F (p r.toNNReal)
  have hAS : MeasurableSet (A ∩ S) :=
    (ContinuousPath.canonicalFiltration.le s A hA).inter hS'
  have hsplit : ∀ p ∈ A ∩ S, Y (s + h) p - Y s p =
      Y h (ContinuousPath.shift s p) - V (p s) := by
    intro p hp
    have hτ : stoppedTime U s p = s := by
      rw [← ENNReal.coe_inj, ljdir_coe_stoppedTime, min_eq_left (le_of_lt hp.2)]
    have h1 : Y (s + h) p = J p + Y h (ContinuousPath.shift s p) :=
      ljdir_stopped_shift hF hD s h p hp.2
    have h2 : Y s p = V (p s) + J p := by simp only [hY, hτ, J]
    rw [h1, h2]
    ring
  let κ : Kernel (ContinuousPath (Vec d)) (ContinuousPath (Vec d)) :=
    ⟨fun p => (L (p s)).toMeasure, measurable_subtype_coe.comp
      (hM.1.comp (ContinuousPath.measurable_coordinateProcess s))⟩
  have : IsMarkovKernel κ := ⟨fun p => (L (p s)).prop⟩
  have hmap : (μ.restrict (A ∩ S)).map (ContinuousPath.shift s) = κ ∘ₘ (μ.restrict (A ∩ S)) := by
    have e := hM.2.2.2.2 x (fun _ => (s : WithTop ℝ≥0)) (isStoppingTime_const _ _) (A ∩ S)
      (by rw [IsStoppingTime.measurableSpace_const]; exact hA.inter hS)
    simpa only [WithTop.coe_lt_top, ofPred_true, inter_univ, WithTop.untopD_coe,
      show ⇑κ = fun p => (L (p s)).toMeasure from rfl, μ] using e
  have hshift : Integrable (fun p => Y h (ContinuousPath.shift s p)) (μ.restrict (A ∩ S)) :=
    Integrable.of_bound (((had h).mono (ContinuousPath.canonicalFiltration.le h)).comp_measurable
      (ContinuousPath.measurable_shift_fixed s)).aestronglyMeasurable (C + D * h)
      (ae_of_all _ fun p => hbound h _)
  have hVs : Integrable (fun p : ContinuousPath (Vec d) => V (p s)) (μ.restrict (A ∩ S)) :=
    Integrable.of_bound (hV.comp
      (ContinuousPath.measurable_coordinateProcess s)).aestronglyMeasurable C
      (ae_of_all _ fun p => hC _)
  have hYm : StronglyMeasurable (Y h) := (had h).mono (ContinuousPath.canonicalFiltration.le h)
  have hrestart : ∫ p in A ∩ S, Y h (ContinuousPath.shift s p) ∂μ = ∫ p in A ∩ S, V (p s) ∂μ := by
    have hbind : Integrable (Y h) (κ ∘ₘ (μ.restrict (A ∩ S))) :=
      Integrable.of_bound hYm.aestronglyMeasurable (C + D * h) (ae_of_all _ (hbound h))
    rw [← integral_map (ContinuousPath.measurable_shift_fixed s).aemeasurable
      hYm.aestronglyMeasurable, hmap]
    rw [Measure.comp_eq_comp_const_apply] at hbind ⊢
    rw [Kernel.integral_comp hbind, Kernel.const_apply]
    refine setIntegral_congr_fun hAS fun p hp => ?_
    exact hdyn _ (ContinuousPath.mem_of_lt_exitTime U p s hp.2) h
  have hzero : ∫ p in A ∩ S, (Y (s + h) p - Y s p) ∂μ = 0 := by
    rw [setIntegral_congr_fun hAS hsplit, integral_sub hshift hVs, hrestart, sub_self]
  rw [integral_sub (hint _).integrableOn (hint _).integrableOn, sub_eq_zero] at hzero
  exact hzero.symm

end LagrangianIntermittency.Process
