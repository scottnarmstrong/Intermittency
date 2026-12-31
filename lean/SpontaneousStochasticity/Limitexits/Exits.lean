module

public import SpontaneousStochasticity.Interfaces.Limitexits
import Mathlib.MeasureTheory.Measure.Portmanteau
import MarkovProcess.Path.ExitTime
import SpontaneousStochasticity.Viscous.Tests.Uniqueness

/-! # Exits of the selected path laws

The open event of a departure from the closed cube is controlled by the
positive-viscosity exit time of the open cube.
-/

public section

namespace SpontaneousStochasticity.Limitexits

open Filter Homogenization MarkovProcess MeasureTheory Set
open Interfaces.Gridselect Interfaces.Limitexits Interfaces.Lpselect Interfaces.Tight
open scoped ENNReal NNReal Topology

private theorem isOpen_departureBy {d : ℕ} (Q : Set (Vec d)) (t : ℝ≥0) :
    IsOpen {w : ContinuousPath (Vec d) | ∃ u : ℝ≥0, u ≤ t ∧ w u ∉ closure Q} := by
  rw [show {w : ContinuousPath (Vec d) | ∃ u : ℝ≥0, u ≤ t ∧ w u ∉ closure Q} =
    ⋃ u : Iic t, (fun w : ContinuousPath (Vec d) => w u.1) ⁻¹' (closure Q)ᶜ by
      ext w
      rw [mem_iUnion]
      exact ⟨fun ⟨u, hut, hu⟩ => ⟨⟨u, hut⟩, hu⟩,
        fun ⟨u, hu⟩ => ⟨u.1, u.2, hu⟩⟩]
  exact isOpen_iUnion fun u => isClosed_closure.isOpen_compl.preimage
    (ContinuousPath.continuous_eval u.1)

private theorem departureBy_subset_exitBy {d : ℕ} (Q : Set (Vec d)) (t : ℝ≥0) :
    {w : ContinuousPath (Vec d) | ∃ u : ℝ≥0, u ≤ t ∧ w u ∉ closure Q} ⊆
      {w | ContinuousPath.exitTime Q w ≤ (t : ℝ≥0∞)} := by
  rintro w ⟨u, hut, hu⟩
  exact (ContinuousPath.exitTime_le_of_notMem Q w u
    (fun h => hu (subset_closure h))).trans (ENNReal.coe_le_coe.mpr hut)

/-- A weak limit inherits an eventual open-cube exit bound for departures
from the closed cube. The index may include moving starting points. -/
theorem measure_departureBy_le_of_tendsto {d : ℕ} {ι : Type*} {F : Filter ι} [F.NeBot]
    {laws : ι → PathLaw d} {L : PathLaw d} (hL : Tendsto laws F (𝓝 L))
    (Q : Set (Vec d)) (t : ℝ≥0) (B : ℝ≥0∞)
    (hB : ∀ᶠ i in F, (laws i).toMeasure {w | ContinuousPath.exitTime Q w ≤ (t : ℝ≥0∞)} ≤ B) :
    L.toMeasure {w : ContinuousPath (Vec d) | ∃ u : ℝ≥0, u ≤ t ∧ w u ∉ closure Q} ≤ B := by
  apply (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hL
    (isOpen_departureBy Q t)).trans
  exact liminf_le_of_frequently_le' (hB.mono fun i hi =>
    (measure_mono (μ := (laws i).toMeasure) (departureBy_subset_exitBy Q t)).trans hi).frequently

/-- The exit bound also passes along moving starts eventually in the closed
inner cube and viscosities tending to zero. The laws may be any viscous
families satisfying the killed-resolvent characterization. -/
theorem measure_cubeDepartureBy_le_of_viscous_tendsto
    {d : ℕ} (hd : 2 ≤ d) {gamma : ℝ} (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {P : ProbabilityMeasure (ShellSequence d)} {c : ℝ} {m n : ℤ} {z : Vec d}
    {A : Set (ShellSequence d)} (hA : isSmallViscosityExitEvent hd hg P c m n z A)
    (j : OmegaReg d gamma) (hj : j.1 ∈ A) (neg : Bool)
    {ι : Type*} {F : Filter ι} [F.NeBot] (y : ι → Vec d)
    (hy : ∀ᶠ i in F, y i ∈ closure (openCube z ((3 : ℝ) ^ (m - 1))))
    (nu : ι → {r : ℝ // 0 < r}) (hnu : Tendsto (fun i => (nu i).1) F (𝓝 0))
    (V : ι → Vec d → PathLaw d)
    (hV : ∀ i, IsViscousPathFamily hg (if neg then Gauge.negateOmegaReg j else j)
      (nu i) (V i))
    {L : PathLaw d} (hL : Tendsto (fun i => V i (y i)) F (𝓝 L))
    (t : ℝ≥0) (ht : 0 < t) :
    L.toMeasure {w : ContinuousPath (Vec d) |
      ∃ u : ℝ≥0, u ≤ t ∧ w u ∉ closure (openCube z ((3 : ℝ) ^ m))} ≤
      ENNReal.ofReal (Real.exp (tightnessDiscount gamma n * (t : ℝ) -
        c * (3 : ℝ) ^ (m - n))) := by
  obtain ⟨_, _, hreg, hEstimate⟩ := hA
  obtain ⟨nu₀, hnu₀, _, hbound⟩ := (hEstimate ⟨j.1, hj⟩).1
  apply measure_departureBy_le_of_tendsto hL
  filter_upwards [hy, hnu.eventually (eventually_lt_nhds hnu₀)] with i hi hsmall
  rw [Viscous.isViscousPathFamily_unique hd (hV i)
    (Viscous.livePathLawFor_isViscousPathFamily hd hg _ (nu i))]
  exact hbound neg (y i) hi (nu i) hsmall.le t ht

private theorem positiveViscosity_neBot :
    NeBot (comap (Subtype.val : {r : ℝ // 0 < r} → ℝ) (𝓝[>] (0 : ℝ))) := by
  change NeBot (comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ)))
  rw [nhdsWithin, comap_inf, comap_principal]
  have hpre : (Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' Ioi (0 : ℝ) = univ :=
    eq_univ_of_forall fun x => x.2
  rw [hpre, principal_univ, inf_top_eq]
  exact mem_closure_iff_comap_neBot.mp (by rw [closure_Ioi]; exact le_rfl)

/-- The grid exit lemma in `sections/08-limit.tex:78–85`, including its display, at a selected sample.
The premises of the source already supply the events and the scale gaps. -/
theorem limitExits : limitExitsStmt := by
  intro d hd gamma hg P c _hc _hc1 A hA k hk j hj neg sample L hL R
  obtain ⟨mR, hmR⟩ := hj R
  refine ⟨mR, ?_⟩
  intro m hm z hz y hy t ht
  have hn : m.1 - limitGridInnerScale m.1 (k m) = (k m : ℤ) := by
    unfold limitGridInnerScale
    omega
  have hgap : (d : ℤ) + 3 ≤ m.1 - limitGridInnerScale m.1 (k m) := by
    rw [hn]
    exact_mod_cast (hk m).1.1
  obtain ⟨_, _, hreg, hEstimate⟩ := hA _ _ hgap z hz.1
  obtain ⟨nu₀, hnu₀, _, hbound⟩ := (hEstimate ⟨j.1, hmR m hm z hz⟩).1
  let _ := positiveViscosity_neBot
  apply measure_departureBy_le_of_tendsto (hL y)
  have he : ∀ᶠ nu : ℝ in 𝓝[>] (0 : ℝ), nu < nu₀ :=
    (eventually_lt_nhds hnu₀).filter_mono nhdsWithin_le_nhds
  filter_upwards [he.comap (Subtype.val : {r : ℝ // 0 < r} → ℝ)] with nu hnu
  simpa only [hn, zpow_natCast] using hbound neg y hy nu hnu.le t ht

/-- Conditional form of `e.limit.exits`. The hypotheses are the statements `e.limit.km`, `p.selection` (grid
event), and `p.tightness`(i). Their pointwise data are part of the other hypotheses. -/
theorem limitExitsStmt_cond (_h_km : limitKmStmt) (_h_grid : selectionGridEventStmt)
    (_h_tight : tightnessIStmt) : limitExitsStmt :=
  limitExits

end SpontaneousStochasticity.Limitexits
