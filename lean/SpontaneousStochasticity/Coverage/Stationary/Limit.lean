module

public import SpontaneousStochasticity.Interfaces.Energyform
public import MarkovProcess.Semigroup.Resolvent
import SpontaneousStochasticity.Credit.Discharge.FormInterfaces2
import SpontaneousStochasticity.Energyform.EnergyIdentity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong convergence and energy of the stationary viscous resolvents

The whole-space weak resolvent is represented by the Laplace transform of
the viscous path semigroup. At each positive time the scalar strong limit
identifies the limiting orbit. Contractivity supplies one integrable bound
on the exponentially weighted orbits for all viscosities.

The energy convergence uses the scalar weak energy identity. Its pairing
and squared value norm are continuous in the whole-space scalar class.
The gradient class enters through its viscosity-weighted norm.
-/

public section

namespace SpontaneousStochasticity.Coverage

open Filter Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory Set
open Interfaces.Energyform Interfaces.Invariance
open scoped NNReal RealInnerProductSpace Topology

variable {d : ℕ}

/-- Dominate the Laplace integrands by the exponential weight times the
norm of the datum. The measure is restricted to positive times, where the
fixed-time convergence hypothesis applies. -/
private theorem stationary_laplace_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {S : StronglyContinuousContractionSemigroup E}
    {V : ι → StronglyContinuousContractionSemigroup E}
    (lam : PositiveShift) (f : E)
    (h : ∀ t : ℝ≥0, 0 < t → Tendsto (fun i => V i t f) l (𝓝 (S t f))) :
    Tendsto (fun i => (V i).resolvent lam f) l (𝓝 (S.resolvent lam f)) := by
  simp only [StronglyContinuousContractionSemigroup.resolvent_apply]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => Real.exp (-(lam : ℝ) * t) * ‖f‖)
  · exact .of_forall fun i => ((V i).integrableOn_laplaceIntegrand lam.2 f).aestronglyMeasurable
  · exact .of_forall fun i => ae_of_all _ fun t => (V i).norm_laplaceIntegrand_le lam f t
  · exact (exp_neg_integrableOn_Ioi 0 lam.2).mul_const _
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    exact (h t.toNNReal (by exact_mod_cast Real.toNNReal_pos.mpr ht')).const_smul _

/-- The Laplace transforms of the canonical viscous semigroups converge to the
Laplace transform of the supplied inviscid law. -/
theorem stationary_resolvent_tendsto (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
    {P : ProbabilityMeasure (ShellSequence d)} {A : Set (ShellSequence d)}
    {hreg : A ⊆ OmegaReg d gamma} {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hreg L)
    (j : A) (lam : PositiveShift) (f : ScalarL2 (Set.univ : Set (Vec d)))
    (S : StronglyContinuousContractionSemigroup (ScalarL2 (Set.univ : Set (Vec d))))
    (V : Ioi (0 : ℝ) → StronglyContinuousContractionSemigroup
      (ScalarL2 (Set.univ : Set (Vec d))))
    (hS : isWholeSpacePathSemigroup (L j) S)
    (hV : ∀ nu, isWholeSpacePathSemigroup
      (Viscous.livePathLawFor hd hg ⟨j.1, hreg j.2⟩ nu) (V nu)) :
    Tendsto (fun nu => (V nu).resolvent lam f)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (S.resolvent lam f)) := by
  let l := comap (Subtype.val : Ioi (0 : ℝ) → ℝ) (𝓝[>] (0 : ℝ))
  have : l.IsCountablyGenerated := Filter.comap.isCountablyGenerated _ _
  apply stationary_laplace_tendsto lam f
  intro t ht
  exact ((Scalar.dissipationIiStmt_holds d hd gamma hg P A hreg L hL j f t ht
    (fun t => S t f) (hS f).1).1 (fun nu t => V nu t f) (fun nu => (hV nu f).1))

/-- The weak energy identity passes to any strong limit of viscous resolvents.
The pairing is evaluated using the continuous linear functional represented by
the datum in real whole-space L². -/
theorem stationary_energy_tendsto (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (j : OmegaReg d gamma)
    (lam : PositiveShift) (f u : ScalarL2 (Set.univ : Set (Vec d)))
    (uNu : Ioi (0 : ℝ) → ScalarL2 (Set.univ : Set (Vec d)) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d)))
    (hweak : ∀ nu, isWholeSpaceWeakResolvent hg j nu lam f (uNu nu))
    (hconv : Tendsto (fun nu => (uNu nu).1)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 u)) :
    Tendsto (fun nu => nu.1 * ‖(uNu nu).2‖ ^ 2)
      (comap Subtype.val (𝓝[>] (0 : ℝ)))
      (𝓝 ((∫ x, f x * u x) - (lam : ℝ) * ‖u‖ ^ 2)) := by
  have hp (v : ScalarL2 (Set.univ : Set (Vec d))) :
      inner ℝ f v = ∫ x, f x * v x := by
    rw [scalarInner_eq_integral, Measure.restrict_univ]
  rw [← hp]
  have hpair := ((InnerProductSpace.toDual ℝ _ f).continuous.tendsto u).comp hconv
  have h := hpair.sub ((hconv.norm.pow 2).const_mul (lam : ℝ))
  refine h.congr fun nu => ?_
  change inner ℝ f (uNu nu).1 - (lam : ℝ) * ‖(uNu nu).1‖ ^ 2 = _
  rw [hp]
  have he := Energyform.dissResolventEnergyStmt_cond d hd gamma hg j nu lam lam.2 f
    (uNu nu) (hweak nu)
  linarith only [he]

end SpontaneousStochasticity.Coverage
