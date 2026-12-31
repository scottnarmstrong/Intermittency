module

public import SpontaneousStochasticity.Interfaces.Markov
public import SpontaneousStochasticity.Scale.Path
public import SpontaneousStochasticity.Frozen.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Viscous.Assembly.LawCovariance
import SpontaneousStochasticity.Viscous.Tests.Uniqueness

/-! # Identifying a supplied inviscid family at an admissible sample -/

public section

namespace SpontaneousStochasticity.Reversal

open Filter Homogenization MarkovProcess MeasureTheory Set
open scoped Topology

/-- At every sample of the supplied event, the same positive-viscosity family
converges weakly at each start as in the fixed-start selection interface. -/
theorem reversal_selectedOnSuppliedEvent {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d}
    (hV : ∀ j nu, IsViscousPathFamily hg j nu (viscous j nu))
    {A : Set (ShellSequence d)} {hAreg : A ⊆ OmegaReg d gamma}
    {L : A → Vec d → PathLaw d} (hL : IsInviscidLimitFamily P viscous A hAreg L) (j : A) :
    Interfaces.Lpselect.isSelectedPathLaw hd hg ⟨j.1, hAreg j.2⟩ (L j) := by
  intro x
  let F := comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] (0 : ℝ))
  let sample : OmegaReg d gamma := ⟨j.1, hAreg j.2⟩
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  have hDist : Tendsto (fun nu => LevyProkhorov.ofMeasure (viscous sample nu x)) F
      (𝓝 (LevyProkhorov.ofMeasure (L j x))) := by
    refine Metric.tendsto_nhds.2 fun eps heps => ?_
    obtain ⟨delta, hdelta, h⟩ := hL.2.2.2 j {x} isCompact_singleton eps heps
    have hnu : Tendsto (Subtype.val : {v : ℝ // 0 < v} → ℝ) F (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    filter_upwards [hnu.eventually_lt_const hdelta] with nu hn
    exact h nu hn x (Set.mem_singleton x)
  have ht := LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hDist
  refine ht.congr (fun nu => ?_)
  exact congrFun (Viscous.isViscousPathFamily_unique hd (hV sample nu)
    (Viscous.livePathLawFor_isViscousPathFamily hd hg sample nu)) x

/-- Weak limits agree at every start on the overlap of their sample events. -/
theorem reversal_selectedLaw_eq {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma}
    {L K : Vec d → PathLaw d}
    (hL : Interfaces.Lpselect.isSelectedPathLaw hd hg j L)
    (hK : Interfaces.Lpselect.isSelectedPathLaw hd hg j K) : L = K := by
  let : (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  exact funext fun x => tendsto_nhds_unique (hL x) (hK x)

/-- The locally uniform convergence in the supplied family is preserved
by identifying each viscous section with the canonical law. -/
theorem reversal_selectedCompactUniform {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d}
    (hV : ∀ j nu, IsViscousPathFamily hg j nu (viscous j nu))
    {A : Set (ShellSequence d)} {hAreg : A ⊆ OmegaReg d gamma}
    {L : A → Vec d → PathLaw d} (hL : IsInviscidLimitFamily P viscous A hAreg L) (j : A) :
    Interfaces.Markov.selectedCompactUniform hd hg ⟨j.1, hAreg j.2⟩ (L j) := by
  intro K hK eps heps
  obtain ⟨delta, hdelta, h⟩ := hL.2.2.2 j K hK eps heps
  refine ⟨delta, hdelta, fun nu hnu x hx => ?_⟩
  rw [← Viscous.isViscousPathFamily_unique hd (hV ⟨j.1, hAreg j.2⟩ nu)
    (Viscous.livePathLawFor_isViscousPathFamily hd hg ⟨j.1, hAreg j.2⟩ nu)]
  exact h nu hnu x hx

/-- Translation covariance passed to weak limits at two admissible
samples, in the form needed for the arbitrary supplied event. -/
theorem reversal_selectedLaw_translate {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma} (z x : Vec d)
    {L K : Vec d → PathLaw d}
    (hL : Interfaces.Lpselect.isSelectedPathLaw hd hg j L)
    (hK : Interfaces.Lpselect.isSelectedPathLaw hd hg (Gauge.translateOmegaReg z j) K) :
    Scale.affinePullbackLaw z 1 1 (L (x + z)) = K x := by
  let : (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  have hpush := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hL (x + z))
    (Scale.continuous_affinePullbackPath z 1 1)
  exact tendsto_nhds_unique hpush
    ((hK x).congr fun nu => (Viscous.viscousPathLaw_translate hd hg j nu z x).symm)

end SpontaneousStochasticity.Reversal
