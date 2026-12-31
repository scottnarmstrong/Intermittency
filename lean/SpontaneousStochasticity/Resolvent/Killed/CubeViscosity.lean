module

public import SpontaneousStochasticity.Resolvent.Killed.ContinuousRepresentative
import SpontaneousStochasticity.Resolvent.Killed.ContinuousClass
import SpontaneousStochasticity.Resolvent.Killed.CubeHolder
import SpontaneousStochasticity.Resolvent.Killed.BoundedCoefficient
import SpontaneousStochasticity.Resolvent.Representative

/-!
# Joint continuity for continuous skew coefficients

The positive-viscosity family is determined by the weak equation. Its
continuous Dirichlet representatives are jointly continuous in viscosity
and starting point for every bounded scalar load and nonnegative discount.
-/

public section

namespace SpontaneousStochasticity.Resolvent

open Homogenization MeasureTheory Filter Topology
open DivergenceFormProcess.Form ZeroTraceSobolev
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} [NeZero d]

/-- Joint continuity in viscosity and start for the full continuous-skew
coefficient class, including zero discount. -/
theorem killed_cube_viscosity_continuous (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    {lam : ℝ} (hlam : 0 ≤ lam) {k : CoeffField d}
    (hk : ∀ y ∈ closure (openCube z r), matTranspose (k y) = -k y)
    (hkc : ContinuousOn k (closure (openCube z r)))
    (f : ScalarL2 (openCube z r)) (hf : MemLp f ⊤ (volume.restrict (openCube z r))) :
    let Q := openCube z r
    let P := Set.Ioi (0 : ℝ)
    ∃ (U : P → ZeroTraceSobolev Q) (V : P → C(closure Q, ℝ)),
      (∀ ν : P, IsAlphaShiftedWeakSolution
        (fun y => (ν : ℝ) • (1 : Mat d) + k y) Q lam f (U ν)) ∧
      (∀ ν (x : closure Q), (x : Vec d) ∉ Q → V ν x = 0) ∧
      (∀ ν, ∀ᵐ y ∂volume.restrict Q, ∀ hy : y ∈ closure Q, toL2 (U ν) y = V ν ⟨y, hy⟩) ∧
      Continuous V ∧ Continuous (fun p : P × closure Q => V p.1 p.2) := by
  let Q := openCube z r
  let P := Set.Ioi (0 : ℝ)
  let hQ := killed_openCube_domain z r
  obtain ⟨b, hbm, hbc, hbs, hbk⟩ :=
    killed_continuous_coeff_extension isClosed_closure.measurableSet hkc hk
  have hEll nu (hnu : 0 < nu) :=
    killed_exists_viscous_ellipticity hQ hnu hbs hbc
  have hsol (p : P × ScalarL2 Q) :
      ∃ U : ZeroTraceSobolev Q, IsAlphaShiftedWeakSolution
        (fun y => (p.1 : ℝ) • (1 : Mat d) + b y) Q lam p.2 U := by
    obtain ⟨_, hA⟩ := hEll p.1 p.1.property
    exact (existsUnique_killedWeak hQ p.1.property hlam hA p.2).exists
  choose F hF using hsol
  let U (ν : P) := F (ν, f)
  have hU : Continuous U :=
    (killed_weakFamily_continuous_class hQ hlam hEll F hF).comp (continuous_id.prodMk continuous_const)
  have hweak (ν : P) : IsAlphaShiftedWeakSolution
      (fun y => (ν : ℝ) • (1 : Mat d) + b y) Q lam f (U ν) := hF (ν, f)
  have hrep (ν : P) : ∃ V : C(closure Q, ℝ),
      (∀ x : closure Q, (x : Vec d) ∉ Q → V x = 0) ∧
      (∀ᵐ y ∂volume.restrict Q, ∀ hy : y ∈ closure Q, toL2 (U ν) y = V ⟨y, hy⟩) := by
    obtain ⟨w, hw⟩ := killed_exists_h10_lift hQ (U ν)
    have hwu := (killed_weak_lift_iff hQ f w).1 (hw.symm ▸ hweak ν)
    have hmeas : Measurable (fun y => (ν : ℝ) • (1 : Mat d) + b y) := by
      refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j => ?_
      exact measurable_const.add ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp hbm))
    obtain ⟨v, hz, hv⟩ := killedWeak_discounted_boundary_rep hd z hr ν.property hlam
      hmeas hbs hbc hf hwu
    refine ⟨v, hz, ?_⟩
    rw [← hw, toL2_ofH10Function]
    filter_upwards [w.toH1Function.coeFn_toScalarL2, hv] with y hy hV hyQ
    exact hy.trans (hV hyQ)
  choose V hVz hVa using hrep
  have hkWeak (ν : P) : IsAlphaShiftedWeakSolution
      (fun y => (ν : ℝ) • (1 : Mat d) + k y) Q lam f (U ν) := by
    intro w
    have hab : (fun y => (ν : ℝ) • (1 : Mat d) + k y) =ᵐ[volume.restrict Q]
        (fun y => (ν : ℝ) • (1 : Mat d) + b y) := by
      filter_upwards [ae_restrict_mem hQ.isOpen.measurableSet] with y hy
      simp only [hbk (subset_closure hy)]
    change lam * inner ℝ (toL2 (U ν)) (toL2 w) +
      coefficientPairing (fun y => (ν : ℝ) • (1 : Mat d) + k y) Q
        (gradient (U ν)) (gradient w) = _
    rw [killed_coefficientPairing_congr hab]
    exact hweak ν w
  have hjoint : Continuous (fun p : P × closure Q => V p.1 p.2) := by
    apply killed_weakFamily_continuous_rep hd z hr hlam hbs hbm hbc (fun _ => f) U V hweak hVa hU
    intro _
    refine ⟨(eLpNorm f ⊤ (volume.restrict Q)).toReal, ENNReal.toReal_nonneg, Eventually.of_forall fun _ => ?_⟩
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict Q)] with y hy
    rw [← Real.norm_eq_abs, ← toReal_enorm]
    exact ENNReal.toReal_mono hf.eLpNorm_ne_top (by rwa [eLpNorm_exponent_top hf.aestronglyMeasurable])
  exact ⟨U, V, hkWeak, hVz, hVa, ContinuousMap.continuous_of_continuous_uncurry V hjoint, hjoint⟩

end SpontaneousStochasticity.Resolvent
