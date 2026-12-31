module

public import SpontaneousStochasticity.Resolvent.Killed.Iterated
import SpontaneousStochasticity.Resolvent.Killed.ContinuousClass
import SpontaneousStochasticity.Resolvent.Killed.ContinuousRepresentative
import SpontaneousStochasticity.Resolvent.Killed.Stream
import SpontaneousStochasticity.Resolvent.MaxPrinciple

/-!
# Continuity of iterated killed resolvent representatives

The inner iterates are bounded uniformly in viscosity by the maximum
principle. Their classes depend continuously on viscosity in L², so each
outer representative satisfies the continuity theorem for varying loads.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open Homogenization MeasureTheory Filter
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ} [NeZero d] {gamma : ℝ}

omit [NeZero d] in
private theorem killed_boundedLoad_abs_bound {Q : Set (Vec d)} (f : KilledBoundedLoad Q) :
    ∀ᵐ x ∂volume.restrict Q, |f.1 x| ≤ (eLpNorm f.1 ∞ (volume.restrict Q)).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := f.1) (μ := volume.restrict Q)] with x hx
  rw [← Real.norm_eq_abs, ← toReal_enorm]
  exact ENNReal.toReal_mono f.2.eLpNorm_ne_top (by rwa [eLpNorm_exponent_top f.2.aestronglyMeasurable])

private theorem killed_boundedResolvent_abs_le (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    (j : OmegaReg d gamma) (z : Vec d) (r : ℝ) (nu lam : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r)) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂volume.restrict (openCube z r), |f.1 x| ≤ M) :
    ∀ᵐ x ∂volume.restrict (openCube z r),
      |(killedBoundedResolvent hgamma j z r nu lam f).1 x| ≤ (lam : ℝ)⁻¹ * M := by
  obtain ⟨u, hclass, hu⟩ := killedResolvent_exists_weak_lift hgamma j z r nu.property lam.property.le f.1
  change ∀ᵐ x ∂volume.restrict (openCube z r),
    |toL2 (killedResolvent hgamma j z r nu.property lam.property.le f.1) x| ≤ _
  rw [← hclass, toL2_ofH10Function]
  filter_upwards [u.toH1Function.coeFn_toScalarL2, killedWeak_abs_le (killed_openCube_domain z r)
    nu.property lam.property (Eventually.of_forall (killed_anchoredStream_skew hgamma j)) u hu hM hf]
    with x hx h
  rwa [hx]

private theorem killed_iteratedLoad_uniform_bound
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ nu : Set.Ioi (0 : ℝ), ∀ᵐ x ∂volume.restrict (openCube z r),
      |(killedIteratedLoad hgamma j z r nu f tail).1 x| ≤ M := by
  induction tail generalizing f with
  | nil =>
    exact ⟨_, ENNReal.toReal_nonneg, fun _ => killed_boundedLoad_abs_bound f⟩
  | cons g tail ih =>
    obtain ⟨l, g⟩ := g
    obtain ⟨M, hM, htail⟩ := ih g
    let B := (eLpNorm f.1 ∞ (volume.restrict (openCube z r))).toReal
    refine ⟨B * ((l : ℝ)⁻¹ * M),
      mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (inv_nonneg.mpr l.property.le) hM), ?_⟩
    intro nu
    let u := killedBoundedResolvent hgamma j z r nu l (killedIteratedLoad hgamma j z r nu g tail)
    change ∀ᵐ x ∂volume.restrict (openCube z r), |killedLoadMultiplier f u.1 x| ≤ _
    filter_upwards [killedLoadMultiplier_ae f u.1, killed_boundedLoad_abs_bound f,
      killed_boundedResolvent_abs_le hgamma j z r nu l _ hM (htail nu)] with x hx hf hu
    rw [hx, abs_mul]
    exact mul_le_mul hf hu (abs_nonneg _) (by positivity)

private theorem killed_iteratedLoad_continuous
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) (r : ℝ) (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    Continuous (fun nu : Set.Ioi (0 : ℝ) => (killedIteratedLoad hgamma j z r nu f tail).1) := by
  induction tail generalizing f with
  | nil =>
    change Continuous (fun _ : Set.Ioi (0 : ℝ) => f.1)
    exact continuous_const
  | cons g tail ih =>
    obtain ⟨l, g⟩ := g
    let U (nu : Set.Ioi (0 : ℝ)) := killedResolvent hgamma j z r nu.property l.property.le
      (killedIteratedLoad hgamma j z r nu g tail).1
    let F (nu : Set.Ioi (0 : ℝ)) : Set.Ioi (0 : ℝ) × ScalarL2 (openCube z r) :=
      (nu, (killedIteratedLoad hgamma j z r nu g tail).1)
    have hF : Continuous F := continuous_id.prodMk (ih g)
    let R (p : Set.Ioi (0 : ℝ) × ScalarL2 (openCube z r)) :=
      killedResolvent hgamma j z r p.1.property l.property.le p.2
    have hR : Continuous R := killedResolvent_continuous_class hgamma j z r l.property.le
    have hU : Continuous U := by
      change Continuous (R ∘ F)
      exact hR.comp hF
    change Continuous ((killedLoadMultiplier f).comp toL2 ∘ U)
    exact ((killedLoadMultiplier f).comp toL2).continuous.comp hU

/-- At each regular sample the continuous representative of the iterated
resolvent is jointly continuous in positive viscosity and start. -/
theorem killedIteratedResolventRep_continuous (hd : 2 ≤ d)
    (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (lam : Set.Ioi (0 : ℝ))
    (f : KilledBoundedLoad (openCube z r))
    (tail : List (Set.Ioi (0 : ℝ) × KilledBoundedLoad (openCube z r))) :
    Continuous (fun p : Set.Ioi (0 : ℝ) × closure (openCube z r) =>
      killedIteratedResolventRep hd hgamma j z hr p.1 lam f tail p.2) := by
  let F (nu : Set.Ioi (0 : ℝ)) := killedIteratedLoad hgamma j z r nu f tail
  apply killedResolventRep_continuous_viscosity_of_load hd hgamma j z hr lam.property.le
    (fun nu => (F nu).1) (killed_iteratedLoad_continuous hgamma j z r f tail) (fun nu => (F nu).2)
  intro _
  obtain ⟨M, hM, h⟩ := killed_iteratedLoad_uniform_bound hgamma j z r f tail
  exact ⟨M, hM, Eventually.of_forall h⟩

end SpontaneousStochasticity.Resolvent
