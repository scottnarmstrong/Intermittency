module

public import SpontaneousStochasticity.Brown.Dirichlet
public import Mathlib.Topology.ContinuousMap.Basic
import SpontaneousStochasticity.Resolvent.Killed.CubeViscosity
import SpontaneousStochasticity.Resolvent.Killed.Representative

/-!
# Continuous scalar Dirichlet solutions

Zero skew reduces the continuous-coefficient cube result to the
constant-coefficient resolvent, including at zero discount.
-/

public section

namespace SpontaneousStochasticity.Brown

open DivergenceFormProcess.Form Homogenization MeasureTheory Resolvent ZeroTraceSobolev
open scoped ENNReal

variable {d : ℕ} [NeZero d]

theorem existsUnique_brownianDirichletRep (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (sigma : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : ScalarL2 (openCube z r)) (hf : MemLp f ∞ (volume.restrict (openCube z r))) :
    let Q := openCube z r
    ∃! v : C(closure Q, ℝ),
      (∀ x : closure Q, (x : Vec d) ∉ Q → v x = 0) ∧
      (∀ᵐ x ∂volume.restrict Q, ∀ hx : x ∈ closure Q,
        toL2 (brownianDirichlet z r sigma hlam f) x = v ⟨x, hx⟩) := by
  intro Q
  obtain ⟨U, V, hU, hVz, hVa, _, _⟩ := killed_cube_viscosity_continuous hd z hr hlam
    (k := fun _ => 0) (by intro x hx; simp [matTranspose]) continuous_const.continuousOn f hf
  have he : U sigma = brownianDirichlet z r sigma hlam f :=
    (brownianDirichlet_weak_iff z r sigma hlam f _).1 (by simpa only [add_zero] using hU sigma)
  have hVa' := hVa sigma
  rw [he] at hVa'
  refine ⟨V sigma, ⟨hVz sigma, hVa'⟩, fun W hW => ?_⟩
  apply killed_rep_ext (killed_openCube_domain z r).isOpen
    (fun x hx => (hW.1 x hx).trans (hVz sigma x hx).symm)
  filter_upwards [hW.2, hVa'] with x hw hv hx
  exact (hw hx).symm.trans (hv hx)

/-- The continuous zero-boundary realization of the scalar Dirichlet operator. -/
noncomputable def brownianDirichletRep (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (sigma : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : ScalarL2 (openCube z r)) (hf : MemLp f ∞ (volume.restrict (openCube z r))) :
    C(closure (openCube z r), ℝ) :=
  Classical.choose (existsUnique_brownianDirichletRep hd z hr sigma hlam f hf)

theorem brownianDirichletRep_spec (hd : 2 ≤ d) (z : Vec d) {r : ℝ} (hr : 0 < r)
    (sigma : Set.Ioi (0 : ℝ)) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : ScalarL2 (openCube z r)) (hf : MemLp f ∞ (volume.restrict (openCube z r)))
    (v : C(closure (openCube z r), ℝ)) :
    let Q := openCube z r
    ((∀ x : closure Q, (x : Vec d) ∉ Q → v x = 0) ∧
      (∀ᵐ x ∂volume.restrict Q, ∀ hx : x ∈ closure Q,
        toL2 (brownianDirichlet z r sigma hlam f) x = v ⟨x, hx⟩)) ↔
      v = brownianDirichletRep hd z hr sigma hlam f hf := by
  intro Q
  let h := Classical.choose_spec (existsUnique_brownianDirichletRep hd z hr sigma hlam f hf)
  exact ⟨h.2 v, fun he => he ▸ h.1⟩

end SpontaneousStochasticity.Brown
