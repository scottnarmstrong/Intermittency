module

public import LagrangianIntermittency.Frozen.inviscidDiffusion_eq
public import SpontaneousStochasticity.Frozen.QuenchedPathSelection
public import SpontaneousStochasticity.Interfaces.Event
public import SpontaneousStochasticity.Interfaces.Markov
import SpontaneousStochasticity.Viscous.Tests.Uniqueness

/-! # The sample event of the inviscid diffusion

SS Theorem 1.1 (`quenchedPathSelection`) restated for `inviscidDiffusion`: on its sign-invariant
event `A` of full probability, `inviscidDiffusion` is the locally uniform Lévy–Prokhorov limit of
SS's canonical viscous laws `Viscous.livePathLawFor` (`IsInviscidLimitFamily`). We also record that
`IsInviscidLaw` at one sample is SS's `selectedCompactUniform` and `isSelectedPathLaw`
(`01-statements.tex:338`; SS10:361–375). -/

public section

open MeasureTheory Homogenization MarkovProcess Filter TopologicalSpace
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces
open scoped Topology

namespace LagrangianIntermittency.InviscidRes

noncomputable section

variable {d : ℕ}

/-- `IsInviscidLaw` at a sample is SS's locally uniform convergence of the canonical viscous laws
(`Markov.selectedCompactUniform`): the viscous family of `IsInviscidLaw` is `livePathLawFor`. -/
theorem lrsemi_selectedCompactUniform (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {j : OmegaReg d γ} {L : Vec d → PathLaw d} (h : IsInviscidLaw hd hγ j L) :
    Markov.selectedCompactUniform hd hγ j L := by
  intro K hK eps heps
  obtain ⟨δ, hδ, hlt⟩ := h K hK eps heps
  refine ⟨δ, hδ, fun ν hν x hx ↦ ?_⟩
  have hc : (Classical.choose (existsUniqueViscousPathFamily hd hγ j ν).exists) =
      Viscous.livePathLawFor hd hγ j ν :=
    Viscous.isViscousPathFamily_unique hd
      (Classical.choose_spec (existsUniqueViscousPathFamily hd hγ j ν).exists)
      (Viscous.livePathLawFor_isViscousPathFamily hd hγ j ν)
  simpa only [hc] using hlt ν hν x hx

/-- Locally uniform Lévy–Prokhorov convergence gives the pointwise weak convergence
`Lpselect.isSelectedPathLaw`. -/
theorem lrsemi_isSelectedPathLaw (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {j : OmegaReg d γ} {L : Vec d → PathLaw d} (h : Markov.selectedCompactUniform hd hγ j L) :
    Lpselect.isSelectedPathLaw hd hγ j L := by
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  intro x
  apply (LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))).isInducing.tendsto_nhds_iff.mpr
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hlt⟩ := h {x} isCompact_singleton ε hε
  filter_upwards [preimage_mem_comap (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ))] with ν hν
  exact hlt ν hν x rfl

/-- At a regular sample, `IsInviscidLaw` for `L` follows from the locally uniform
Lévy–Prokhorov clause of SS Theorem 1.1 for any viscous family `V` (`IsViscousPathFamily`). -/
theorem lrsemi_isInviscidLaw_of_viscous (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {j : OmegaReg d γ} {L : Vec d → PathLaw d}
    {V : {v : ℝ // 0 < v} → Vec d → PathLaw d}
    (hV : ∀ ν, IsViscousPathFamily hγ j ν (V ν))
    (h : letI : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
      ∀ E : Set (Vec d), IsCompact E → ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
        ∀ ν : {v : ℝ // 0 < v}, ν.1 < delta → ∀ x ∈ E,
          levyProkhorovDist (V ν x).toMeasure (L x).toMeasure < eps) :
    IsInviscidLaw hd hγ j L := by
  intro E hE eps heps
  obtain ⟨δ, hδ, hlt⟩ := h E hE eps heps
  refine ⟨δ, hδ, fun ν hν x hx ↦ ?_⟩
  have hc : (Classical.choose (existsUniqueViscousPathFamily hd hγ j ν).exists) = V ν :=
    (existsUniqueViscousPathFamily hd hγ j ν).unique
      (Classical.choose_spec (existsUniqueViscousPathFamily hd hγ j ν).exists) (hV ν)
  simpa only [hc] using hlt ν hν x hx

/-- SS Theorem 1.1 for `inviscidDiffusion` (`01-statements.tex:338`): on the sign-invariant event
`A` of full probability, `inviscidDiffusion` is the locally uniform Lévy–Prokhorov limit of
`Viscous.livePathLawFor`, for `γ ≤ γSS`. -/
theorem lrsemi_event (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ γSS : ℝ, 0 < γSS ∧ γSS ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γSS →
    ∀ P : ProbabilityMeasure (ShellSequence d), ShellLaw d γ cstar P →
    ∃ A : Set (ShellSequence d), ∃ hA : A ⊆ OmegaReg d γ,
      SignInvariant A ∧ MeasurableSet A ∧ P.toMeasure A = 1 ∧
      IsInviscidLimitFamily P (Viscous.livePathLawFor hd hγ) A hA
        (fun j ↦ inviscidDiffusion hd hγ j.1) := by
  obtain ⟨g0, hg0⟩ := quenchedPathSelection d hd cstar hcstar
  refine ⟨g0.1, g0.2.1, g0.2.2, fun γ hγ hle P hP ↦ ?_⟩
  obtain ⟨V, hV, A, hA, L, hsign, hmeas, hP1, -, hL⟩ := hg0 γ ⟨hγ.1, hle⟩ P hP
  refine ⟨A, hA, hsign, hmeas, hP1, hsign, hmeas, hP1, fun j E hE eps heps ↦ ?_⟩
  obtain ⟨-, -, hlp, -⟩ := hL j
  have hinv : IsInviscidLaw hd hγ ⟨j.1, hA j.2⟩ (L j) :=
    lrsemi_isInviscidLaw_of_viscous hd hγ (V := V ⟨j.1, hA j.2⟩) (fun ν ↦ hV _ ν) hlp
  have heq := inviscidDiffusion_eq hd hγ (hA j.2) hinv
  obtain ⟨δ, hδ, hlt⟩ := hlp E hE eps heps
  refine ⟨δ, hδ, fun ν hν x hx ↦ ?_⟩
  have hc : V ⟨j.1, hA j.2⟩ ν = Viscous.livePathLawFor hd hγ ⟨j.1, hA j.2⟩ ν :=
    Viscous.isViscousPathFamily_unique hd (hV _ ν) (Viscous.livePathLawFor_isViscousPathFamily hd hγ _ ν)
  rw [← hc, show (fun j : A ↦ inviscidDiffusion hd hγ j.1) j x = L j x from congrFun heq x]
  exact hlt ν hν x hx

end

end LagrangianIntermittency.InviscidRes
