module

public import LagrangianIntermittency.Frozen.Defs.inviscidDiffusion
public import SpontaneousStochasticity.Interfaces.Invariance
import SpontaneousStochasticity.Credit.Discharge.PathInterfaces1
import SpontaneousStochasticity.Invariance.ViscousMeasure
import SpontaneousStochasticity.LimitSelection.InviscidFamily
import SpontaneousStochasticity.Reversal.Mean

/-! # Lebesgue non-singularity of the path laws

The hypothesis `hnull` of `lrlinf_resolvent` (`InviscidRes/Linf/Main.lean`): a path law family `L`
charges no Lebesgue-null set at a fixed time, for a.e. start. It follows from SS's Borel Lebesgue
invariance `hasDissipationLebesgueInvariance` (SS11:32–36), which SS proves for its viscous laws
`Viscous.livePathLawFor` and for every member of a locally uniform inviscid limit family
(`dissInvarianceStmt_holds`; in particular for `inviscidDiffusion` on the event of `lrsemi_event`):

* `lrnull_of_invariance`: Borel invariance and weak-Borel measurability give `hnull`;
* `lrnull_viscous`: the viscous laws, at every regular sample and viscosity;
* `lrnull_inviscid`: `inviscidDiffusion` at every sample of an `IsInviscidLimitFamily` locus. -/

public section

open MeasureTheory Homogenization MarkovProcess Set
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Invariance
open scoped ENNReal NNReal

namespace LagrangianIntermittency.InviscidRes

noncomputable section

variable {d : ℕ}

/-- Borel Lebesgue invariance of a measurable path law family gives non-singularity: for a
Lebesgue-null Borel set `N` and a fixed time `t`, `(L x){w | w t ∈ N} = 0` for a.e. `x`. -/
theorem lrnull_of_invariance {L : Vec d → PathLaw d}
    (hm : Measurable fun x ↦ (L x).toMeasure) (hI : hasDissipationLebesgueInvariance L)
    (G : Set (Vec d)) (t : ℝ≥0) (N : Set (Vec d)) (hN : MeasurableSet N) (hN0 : volume N = 0) :
    ∀ᵐ x ∂volume.restrict G, (L x).toMeasure {w | w t ∈ N} = 0 := by
  have he := (ContinuousPath.continuous_eval (alpha := Vec d) t).measurable
  have hs : MeasurableSet {w : ContinuousPath (Vec d) | w t ∈ N} := he hN
  have hf : Measurable (N.indicator (1 : Vec d → ℝ≥0∞)) := measurable_const.indicator hN
  have h0 : (∫⁻ x, (L x).toMeasure {w | w t ∈ N}) = 0 := by
    have := hI t _ hf
    rw [lintegral_indicator_one hN, hN0] at this
    refine Eq.trans (lintegral_congr fun x ↦ ?_) this
    rw [← lintegral_indicator_one hs]
    exact lintegral_congr fun w ↦ by by_cases h : w t ∈ N <;> simp [Set.indicator, h]
  have hmeas : Measurable fun x ↦ (L x).toMeasure {w | w t ∈ N} := Measure.measurable_coe hs |>.comp hm
  have := (lintegral_eq_zero_iff hmeas).1 h0
  exact ae_restrict_of_ae this

/-- The viscous path laws of SS (`Viscous.livePathLawFor`) charge no Lebesgue-null set at a fixed
time, for a.e. start in any `G` (Lebesgue invariance of the viscous transitions, SS11:32–36). -/
theorem lrnull_viscous (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
    (ν : {v : ℝ // 0 < v}) (G : Set (Vec d)) (t : ℝ≥0) (N : Set (Vec d)) (hN : MeasurableSet N)
    (hN0 : volume N = 0) :
    ∀ᵐ x ∂volume.restrict G, (Viscous.livePathLawFor hd hγ j ν x).toMeasure {w | w t ∈ N} = 0 := by
  obtain ⟨_, hL⟩ := (Viscous.livePathLawFor_isViscousPathFamily hd hγ j ν).1
  exact lrnull_of_invariance (measurable_subtype_coe.comp hL.1)
    (Invariance.diss_viscous_lebesgue_invariance hd hγ j ν) G t N hN hN0

/-- Generic form of `lrnull_inviscid`: every member of a locally uniform inviscid limit family. -/
private theorem lrnull_limitFamily (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {P : ProbabilityMeasure (ShellSequence d)} {A : Set (ShellSequence d)}
    {hA : A ⊆ OmegaReg d γ} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hγ) A hA L) (j : A)
    (G : Set (Vec d)) (t : ℝ≥0) (N : Set (Vec d)) (hN : MeasurableSet N) (hN0 : volume N = 0) :
    ∀ᵐ x ∂volume.restrict G, (L j x).toMeasure {w | w t ∈ N} = 0 := by
  have hB := LimitSelection.measurable_isInviscidLimitFamily hd hγ
    (fun j ν ↦ Viscous.livePathLawFor_isViscousPathFamily hd hγ j ν) hL
  exact lrnull_of_invariance (Reversal.measurable_reversal_toMeasure
    (hB.comp (measurable_const.prodMk measurable_id)))
    ((Invariance.dissInvarianceStmt_holds d hd γ hγ).2 P A hA L hL j) G t N hN hN0

/-- The inviscid diffusion charges no Lebesgue-null set at a fixed time, for a.e. start in any `G`,
at every sample `ω` of a locally uniform inviscid limit family (the event of `lrsemi_event`:
SS's `dissInvarianceStmt_holds`, Lebesgue invariance of the inviscid limit). -/
theorem lrnull_inviscid (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {P : ProbabilityMeasure (ShellSequence d)} {A : Set (ShellSequence d)}
    {hA : A ⊆ OmegaReg d γ}
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hγ) A hA
      (fun j ↦ inviscidDiffusion hd hγ j.1))
    {ω : ShellSequence d} (hω : ω ∈ A) (G : Set (Vec d)) (t : ℝ≥0) (N : Set (Vec d))
    (hN : MeasurableSet N) (hN0 : volume N = 0) :
    ∀ᵐ x ∂volume.restrict G, (inviscidDiffusion hd hγ ω x).toMeasure {w | w t ∈ N} = 0 :=
  lrnull_limitFamily hd hγ hL ⟨ω, hω⟩ G t N hN hN0

end

end LagrangianIntermittency.InviscidRes
