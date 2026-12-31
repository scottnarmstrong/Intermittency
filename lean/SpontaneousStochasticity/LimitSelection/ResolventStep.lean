module

public import SpontaneousStochasticity.LimitSelection.CubeData
import SpontaneousStochasticity.Closed.BoundedIterate
import SpontaneousStochasticity.Closed.EventSupport
import SpontaneousStochasticity.Resolvent.Killed.Stream
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Continuity of a single selection resolvent in its load -/

public section

namespace SpontaneousStochasticity.LimitSelection

open DivergenceFormProcess.Form Filter Homogenization MeasureTheory Pairing Resolvent Set
open ZeroTraceSobolev
open scoped BoundedContinuousFunction ENNReal Topology ZeroAtInfty

variable {d : ℕ} [NeZero d] {gamma : ℝ} (hd : 2 ≤ d)
  (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
  (z : Vec d) {r : ℝ} (hr : 0 < r) (nu lam : Ioi (0 : ℝ))

omit [NeZero d] in
private theorem selection_closed_norm_le_of_ae {Q : Set (Vec d)}
    [CompactSpace (closure Q)] (hQ : IsOpen Q) (v : C(closure Q, ℝ)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂volume.restrict Q, ∀ hx : x ∈ closure Q, |v ⟨x, hx⟩| ≤ C) :
    ‖v‖ ≤ C := by
  let w := pairingClosedMapExtension v
  have hw : ContinuousOn w (closure Q) := continuousOn_pairingClosedMapExtension v
  have hmin : ContinuousOn (fun x => min |w x| C) (closure Q) :=
    hw.abs.inf' continuousOn_const
  have hae : (fun x => min |w x| C) =ᵐ[volume.restrict Q] (fun x => |w x|) := by
    filter_upwards [h, ae_restrict_mem (μ := volume) hQ.measurableSet] with x hx hxQ
    exact min_eq_left (by
      simpa only [w, pairingClosedMapExtension, dite_eq_left (subset_closure hxQ)]
        using hx (subset_closure hxQ))
  have he := Measure.eqOn_open_of_ae_eq hae hQ (hmin.mono subset_closure) (hw.abs.mono subset_closure)
  apply (ContinuousMap.norm_le _ hC).mpr
  intro x
  have hx := min_eq_left_iff.mp
    (he.of_subset_closure hmin hw.abs subset_closure (Subset.rfl : closure Q ⊆ closure Q) x.2)
  simpa only [w, pairingClosedMapExtension, dite_eq_left x.2, Real.norm_eq_abs] using hx

/-- An essential bound on the difference of two loads controls the closed-cube
sup norm of their resolvent difference, uniformly in positive viscosity. -/
theorem selection_killedRep_dist_le
    (f g : KilledBoundedLoad (openCube z r)) {D : ℝ} (hD : 0 ≤ D)
    (hfg : ∀ᵐ x ∂volume.restrict (openCube z r), |f.1 x - g.1 x| ≤ D) :
    letI : CompactSpace (closure (openCube z r)) := isCompact_iff_compactSpace.mp
      (killed_openCube_domain z r).isBoundedDomain.isBounded.isCompact_closure
    dist (killedResolventRep hd hg j z hr nu.property lam.property.le f.1 f.2)
      (killedResolventRep hd hg j z hr nu.property lam.property.le g.1 g.2) ≤ (lam : ℝ)⁻¹ * D := by
  let Q := openCube z r
  let hQ := killed_openCube_domain z r
  let : CompactSpace (closure Q) :=
    isCompact_iff_compactSpace.mp hQ.isBoundedDomain.isBounded.isCompact_closure
  let diff : KilledBoundedLoad Q := ⟨f.1 - g.1, (f.2.sub g.2).ae_eq (Lp.coeFn_sub _ _).symm⟩
  have hfDiff : ∀ᵐ x ∂volume.restrict Q, |diff.1 x| ≤ D := by
    filter_upwards [hfg, Lp.coeFn_sub f.1 g.1] with x hx hdif
    change |(f.1 - g.1) x| ≤ D
    exact (congrArg abs hdif).le.trans hx
  let R (a : ScalarL2 Q) := killedResolvent hg j z r nu.property lam.property.le a
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity hQ nu.property
    (killed_anchoredStream_skew hg j) (killed_anchoredStream_continuous hg j).continuousOn
  have hR (a : ScalarL2 Q) :
      R a = killedResolventLinear hQ nu.property lam.property.le hEll a :=
    (killedResolventLinear_weak_iff hQ nu.property lam.property.le hEll a _).mp
      ((killedResolvent_weak_iff hg j z r nu.property lam.property.le a _).mpr rfl)
  have he : toL2 (R diff.1) = toL2 (R f.1) - toL2 (R g.1) := by
    change toL2 (R (f.1 - g.1)) = _
    rw [hR, hR, hR, map_sub, map_sub]
  have hval (a : KilledBoundedLoad Q) :
      ∀ᵐ x ∂volume.restrict Q, ∀ hx : x ∈ closure Q, toL2 (R a.1) x =
        killedResolventRep hd hg j z hr nu.property lam.property.le a.1 a.2 ⟨x, hx⟩ :=
    (killedIteratedResolventRep_spec hd hg j z hr nu lam a []).2
  have hb := Closed.closed_boundedResolvent_ae_abs_le hg j z r nu lam diff hD hfDiff
  rw [dist_eq_norm]
  apply selection_closed_norm_le_of_ae hQ.isOpen _ (mul_nonneg (inv_nonneg.mpr lam.property.le) hD)
  have hb' : ∀ᵐ x ∂volume.restrict Q, |toL2 (R diff.1) x| ≤ (lam : ℝ)⁻¹ * D := hb
  rw [he] at hb'
  filter_upwards [hb', hval f, hval g, Lp.coeFn_sub (toL2 (R f.1)) (toL2 (R g.1))]
    with x hx hfval hgval hsub hxQ
  rw [ContinuousMap.sub_apply, ← hfval hxQ, ← hgval hxQ]
  rw [hsub] at hx
  exact hx

end SpontaneousStochasticity.LimitSelection
