module

public import SpontaneousStochasticity.Killedlimit.Identification
public import SpontaneousStochasticity.Frozen.Defs.IsInviscidLimitFamily
import SpontaneousStochasticity.Viscous.Tests.Uniqueness

/-! # The killed occupation formula for a supplied inviscid family -/

public section

namespace SpontaneousStochasticity.Killedlimit

open Filter Homogenization MarkovProcess MeasureTheory Set Viscous
open Interfaces.Gridselect Interfaces.Lpselect
open scoped Topology ZeroAtInfty

/-- At every sample of the supplied domain, the Lévy–Prokhorov limit is the fixed-start
weak limit of the canonical viscous laws. Uniqueness identifies the viscous sections. -/
theorem killedlimit_selected_of_inviscid {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    (V : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d)
    (hV : ∀ j nu, IsViscousPathFamily hg j nu (V j nu))
    {A : Set (ShellSequence d)} (hAreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P V A hAreg L) (j : A) :
    isSelectedPathLaw hd hg ⟨j.1, hAreg j.2⟩ (L j) := by
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  let νfilter := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))
  let sample : OmegaReg d gamma := ⟨j.1, hAreg j.2⟩
  have heq (nu : Ioi (0 : ℝ)) : V sample nu = livePathLawFor hd hg sample nu :=
    isViscousPathFamily_unique hd (hV sample nu) (livePathLawFor_isViscousPathFamily hd hg sample nu)
  intro x
  let H := LevyProkhorov.probabilityMeasureHomeomorph (Ω := ContinuousPath (Vec d))
  apply H.isInducing.tendsto_nhds_iff.mpr
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδbound⟩ := hL.2.2.2 j {x} isCompact_singleton ε hε
  have hν : ∀ᶠ ν : Ioi (0 : ℝ) in νfilter, (ν : ℝ) < δ :=
    (tendsto_comap (f := Subtype.val)).eventually
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ))
  filter_upwards [hν] with ν hνlt
  change levyProkhorovDist (livePathLawFor hd hg sample ν x).toMeasure (L j x).toMeasure < ε
  rw [← heq ν]
  exact hδbound ν hνlt x (mem_singleton x)

/-- A limit representative on any sample of a supplied inviscid family equals the killed
occupation under that family's law. In particular this applies on its intersection with
the selection event, for the representatives obtained there. -/
theorem killedlimit_occupation_of_inviscid {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    (V : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d)
    (hV : ∀ j nu, IsViscousPathFamily hg j nu (V j nu))
    {A : Set (ShellSequence d)} (hAreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P V A hAreg L) (j : A)
    {R : ℝ} (hR : 0 < R) (lam : Ioi (0 : ℝ)) (f : C₀(openCube (0 : Vec d) R, ℝ))
    (v : C(Vec d, ℝ))
    (hv : isZeroKilledResolvent hd hg ⟨j.1, hAreg j.2⟩ 0 hR lam f.toBCF v) :
    ContinuousOn v (closure (openCube (0 : Vec d) R)) ∧
      (∀ y ∈ frontier (openCube (0 : Vec d) R), v y = 0) ∧
      ∀ x ∈ openCube (0 : Vec d) R,
        v x = ∫ w, cubeOccupation (openCube (0 : Vec d) R) lam.1 f.toBCF w ∂(L j x).toMeasure :=
  killedlimit_occupation_of_selected hd hg _ (L j)
    (killedlimit_selected_of_inviscid hd hg P V hV hAreg L hL j) hR lam f v hv

end SpontaneousStochasticity.Killedlimit
