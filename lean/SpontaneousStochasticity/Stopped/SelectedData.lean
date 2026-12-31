module

public import SpontaneousStochasticity.Interfaces.Stopped
import SpontaneousStochasticity.SelectionGrid.CubeLimits
import SpontaneousStochasticity.Reversal.Mean
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable

/-! # The prescribed start and the closed-cube representative for stopped tests -/

public section

namespace SpontaneousStochasticity.Stopped

open Algsuperdiff.Frozen.Assumptions Homogenization MarkovProcess MeasureTheory Set Filter
open Interfaces.Gridselect Interfaces.Lpselect
open Algsuperdiff.StochasticProcess.Common.Regularity.Campanato (triadicLattice)
open scoped Distributions ENNReal NNReal Topology

noncomputable section

variable {d : ℕ}

private def stoppedViscosity (n : ℕ) : Ioi (0 : ℝ) :=
  ⟨1 / ((n : ℝ) + 1), by change 0 < 1 / ((n : ℝ) + 1); positivity⟩

private theorem stoppedViscosity_tendsto :
    Tendsto stoppedViscosity atTop (comap Subtype.val (𝓝[>] (0 : ℝ))) :=
  tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => (stoppedViscosity n).2⟩)

/-- The selected family is measurable in the start. A fixed sequence of measurable
positive-viscosity laws converges at every starting point. -/
theorem measurable_stopped_selectedMeasure (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma} {L : Vec d → PathLaw d}
    (hL : isSelectedPathLaw hd hg j L) : Measurable (fun y => (L y).toMeasure) := by
  apply Reversal.measurable_reversal_toMeasure
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  let : MeasurableSpace (PathLaw d) := borel (PathLaw d)
  let : BorelSpace (PathLaw d) := ⟨rfl⟩
  exact measurable_of_tendsto_metrizable
    (f := fun n => Viscous.livePathLawFor hd hg j (stoppedViscosity n))
    (fun n => (Viscous.measurable_uncurry_viscousPathLaw hd hg (stoppedViscosity n)).comp
      (measurable_const.prodMk measurable_id))
    (tendsto_pi_nhds.mpr fun x => (hL x).comp stoppedViscosity_tendsto)

/-- Every fixed-start selected law retains the prescribed initial position. -/
theorem stopped_selected_starts (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {j : OmegaReg d gamma} {L : Vec d → PathLaw d}
    (hL : isSelectedPathLaw hd hg j L) (x : Vec d) :
    (L x).toMeasure {w : ContinuousPath (Vec d) | w 0 = x} = 1 := by
  let A := {w : ContinuousPath (Vec d) | w 0 = x}
  have hA : IsClosed A := isClosed_eq (ContinuousPath.continuous_eval 0) continuous_const
  have hmass (n : ℕ) : (Viscous.livePathLawFor hd hg j (stoppedViscosity n) x).toMeasure A = 1 := by
    obtain ⟨_, hK⟩ := (Viscous.livePathLawFor_isViscousPathFamily hd hg j (stoppedViscosity n)).1
    exact hK.2.2.1 x
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
    ((hL x).comp stoppedViscosity_tendsto) hA
  change (limsup (fun n => (Viscous.livePathLawFor hd hg j (stoppedViscosity n) x).toMeasure A)
    atTop) ≤ (L x).toMeasure A at h
  simp only [hmass, limsup_const] at h
  exact le_antisymm prob_le_one h

/-- At each positive triadic scale, the closed-cube event gives the unique ambient
continuous, zero-extended representative for each discount and continuous source. -/
theorem stopped_potential_existsUnique [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) {P : ProbabilityMeasure (ShellSequence d)}
    {Acc : Set (ShellSequence d)} (hcc : Interfaces.Closed.isClosedCubeEvent hd hg P Acc)
    (j : OmegaReg d gamma) (hj : j.1 ∈ Acc) (M : ℕ+) (lam : Ioi (0 : ℝ)) (f : C(Vec d, ℝ)) :
    ∃! u, isZeroKilledResolvent hd hg j 0 (pow_pos zero_lt_three M.val) lam
      (Viscous.restrictCubeContinuous 0 ((3 : ℝ) ^ M.val) f) u := by
  let m : ℤ := M.val
  have hz : (0 : Vec d) ∈ triadicLattice (d := d) ((3 : ℝ) ^ (m - 2)) := by
    intro i
    exact ⟨0, by simp⟩
  let r : Ioi (0 : ℝ) := ⟨(3 : ℝ) ^ m, zpow_pos zero_lt_three m⟩
  let r' : Ioi (0 : ℝ) := ⟨(3 : ℝ) ^ M.val, pow_pos zero_lt_three M.val⟩
  have hr : r = r' := Subtype.ext (zpow_natCast _ _)
  let S (a : Ioi (0 : ℝ)) := ∃! u, isZeroKilledResolvent hd hg j 0 a.2 lam
    (Viscous.restrictCubeContinuous 0 a.1 f) u
  have hS : S r := SelectionGrid.zeroKilledResolventExistsUnique hd hg P Acc hcc j hj m 0 hz lam
    (f.restrict (closure (openCube (0 : Vec d) r.1)))
  exact (congrArg S hr).mp hS

theorem stopped_potential_bounded (M : ℕ+) (u : C(Vec d, ℝ))
    (hu : ∀ y ∉ (triadicCube d M : Set (Vec d)), u y = 0) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ y, ‖u y‖ ≤ b := by
  have hcompact : IsCompact (closure (triadicCube d M : Set (Vec d))) :=
    (Viscous.viscousCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)).isBoundedDomain.isBounded.isCompact_closure
  have hs : HasCompactSupport u :=
    HasCompactSupport.of_support_subset_isCompact hcompact
      (fun y hy => subset_closure (not_not.mp (mt (hu y) hy)))
  obtain ⟨b, hb⟩ := hs.exists_bound_of_continuous u.continuous
  exact ⟨b, (norm_nonneg (u 0)).trans (hb 0), hb⟩

end

end SpontaneousStochasticity.Stopped
