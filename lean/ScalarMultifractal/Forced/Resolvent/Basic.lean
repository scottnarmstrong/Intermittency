module

public import SpontaneousStochasticity.Interfaces.Energyform
public import SpontaneousStochasticity.Interfaces.Invariance
public import SpontaneousStochasticity.Killedgraph.Generator
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import SpontaneousStochasticity.Credit.Discharge.FormInterfaces1
import SpontaneousStochasticity.Energyform.Uniqueness
import SpontaneousStochasticity.Energyform.WeakOperators

/-!
# The viscous resolvent on the whole space: algebra

`sections/14-forced.tex:9`. For a regular sample `j`, `ν > 0` and `λ > 0` the equation
`λ u - ∇·(ν Id + k̂)∇u = f` on `ℝ^d` is `isWholeSpaceWeakResolvent hγ j ν λ f (u, ∇u)`. This file has
existence and uniqueness, linearity in the load, the change of the discount `λ` by a change of the load, the
`L²` bound, the `H¹(ℝ^d)` function of a solution and its formula as the Laplace transform of the semigroup of
the diffusion.
-/

public section

open MeasureTheory Homogenization TopologicalSpace MarkovProcess.Semigroup Filter Topology
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform
open scoped Distributions

namespace ScalarMultifractal.Forced

variable {d : ℕ} {γ : ℝ} {hγ : 0 < γ ∧ γ ≤ 1 / 32} {j : OmegaReg d γ}
  {ν : {v : ℝ // 0 < v}} {lam : ℝ}
  {f g : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))}
  {u v : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
    Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}

/-- A continuous function in `L²(ρ)` which vanishes at infinity is almost everywhere bounded, as an
element of `L²(ρ)`. -/
theorem exists_ae_abs_toLp_le {f : Vec d → ℝ} (hfc : Continuous f)
    (hf0 : Tendsto f (cocompact (Vec d)) (𝓝 0))
    {ρ : Measure (Vec d)} (hf : MemLp f 2 ρ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ y ∂ρ, |hf.toLp f y| ≤ B := by
  let F : ZeroAtInftyContinuousMap (Vec d) ℝ := ⟨⟨f, hfc⟩, hf0⟩
  exact ⟨‖F.toBCF‖, norm_nonneg _, hf.coeFn_toLp.mono fun y hy ↦ hy ▸ F.toBCF.norm_coe_le_norm y⟩

/-- For every regular sample, `ν > 0`, `λ > 0` and `f ∈ L²(ℝ^d)` there is exactly one viscous
resolvent. -/
theorem existsUnique_viscousResolvent (hd : 2 ≤ d) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ)
    (ν : {v : ℝ // 0 < v}) (hlam : 0 < lam) (f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))))
      :
    ∃! u, isWholeSpaceWeakResolvent hγ j ν lam f u :=
  Energyform.dissResolventStmt_holds.1 d hd γ hγ j ν lam hlam f

/-! The equation is transferred to pairs `(x, w)` with `wholeGradientIso w` for the gradient. This isometry
is a transport along an equation of measures, which the kernel cannot evaluate; so the algebra of the
pairs is proved for an arbitrary map `g`, and the types `A` and `W` are written as in
`wholeWeakResolvent_iff_tests`. -/

private theorem mk_map_snd_eq {A W Y : Type*} (g : W → Y) (x : A) {w : W} {y : Y} (h : g w = y) :
    ((x, w).1, g (x, w).2) = (x, y) := by
  subst h
  rfl

private theorem linear_map_snd_eq {A W Y : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup W]
    [Module ℝ W] [AddCommGroup Y] [Module ℝ Y] (g : W → Y) (a b : ℝ)
    (hg : ∀ w w', g (a • w + b • w') = a • g w + b • g w') (x x' : A) {w w' : W} {y y' : Y}
    (h : g w = y) (h' : g w' = y') :
    ((a • (x, w) + b • (x', w')).1, g (a • (x, w) + b • (x', w')).2) =
      a • (x, y) + b • (x', y') := by
  subst h h'
  exact Prod.ext rfl (hg w w')

/-- The weak equation in the carrier of the closed graph of the gradient. -/
private theorem resolvent_iff_graph
    (z : ScalarL2 (Set.univ : Set (Vec d)) × HilbertVectorL2 (Set.univ : Set (Vec d)))
    (hz : (z.1, Energyform.wholeGradientIso z.2) = u) :
    isWholeSpaceWeakResolvent hγ j ν lam f u ↔
      z ∈ h1GraphClosedSubmodule (U := Set.univ) ∧
        ∀ φ : 𝓓((⊤ : Opens (Vec d)), ℝ), Energyform.energyform_testCLM hγ j ν lam φ z =
          inner ℝ f (Energyform.energyform_testL2 φ) := by
  subst hz
  exact Energyform.wholeWeakResolvent_iff_tests hγ j ν lam f z

/-- The viscous resolvent is linear in its load. -/
theorem viscousResolvent_linear (a b : ℝ) (hu : isWholeSpaceWeakResolvent hγ j ν lam f u)
    (hv : isWholeSpaceWeakResolvent hγ j ν lam g v) :
    isWholeSpaceWeakResolvent hγ j ν lam (a • f + b • g) (a • u + b • v) := by
  have hu' := (resolvent_iff_graph _ (mk_map_snd_eq (A := ScalarL2 (Set.univ : Set (Vec d)))
    (W := HilbertVectorL2 (Set.univ : Set (Vec d))) (⇑Energyform.wholeGradientIso) u.1
      (Energyform.wholeGradientIso.apply_symm_apply u.2))).1 hu
  have hv' := (resolvent_iff_graph _ (mk_map_snd_eq (A := ScalarL2 (Set.univ : Set (Vec d)))
    (W := HilbertVectorL2 (Set.univ : Set (Vec d))) (⇑Energyform.wholeGradientIso) v.1
      (Energyform.wholeGradientIso.apply_symm_apply v.2))).1 hv
  refine (resolvent_iff_graph _ (linear_map_snd_eq (A := ScalarL2 (Set.univ : Set (Vec d)))
    (W := HilbertVectorL2 (Set.univ : Set (Vec d))) (⇑Energyform.wholeGradientIso) a b (fun w w' ↦ by
      rw [map_add, map_smul, map_smul]) u.1 v.1
        (Energyform.wholeGradientIso.apply_symm_apply u.2)
        (Energyform.wholeGradientIso.apply_symm_apply v.2))).2
    ⟨Submodule.add_mem _ (Submodule.smul_mem _ a hu'.1) (Submodule.smul_mem _ b hv'.1), fun φ ↦ ?_⟩
  rw [map_add, map_smul, map_smul, hu'.2 φ, hv'.2 φ, inner_add_left, real_inner_smul_left,
    real_inner_smul_left]
  rfl

/-- The difference of two viscous resolvents solves the equation with the difference of the
loads. -/
theorem viscousResolvent_sub (hu : isWholeSpaceWeakResolvent hγ j ν lam f u)
    (hv : isWholeSpaceWeakResolvent hγ j ν lam g v) :
    isWholeSpaceWeakResolvent hγ j ν lam (f - g) (u - v) := by
  simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using viscousResolvent_linear 1 (-1) hu hv

/-- Change of the discount: a solution for `λ` and `f` is a solution for `λ'` and
`f - (λ - λ') u`. -/
theorem viscousResolvent_changeDiscount (lam' : ℝ) (hu : isWholeSpaceWeakResolvent hγ j ν lam f u) :
    isWholeSpaceWeakResolvent hγ j ν lam' (f - (lam - lam') • u.1) u := by
  refine ⟨hu.1, fun φ ↦ ?_⟩
  have h := hu.2 φ
  rw [← Energyform.energyform_testL2_pairing, ← Energyform.energyform_testL2_pairing] at h ⊢
  rw [inner_sub_left, real_inner_smul_left, ← h]
  ring

/-- `‖u‖₂ ≤ λ⁻¹ ‖f‖₂`. -/
theorem viscousResolvent_norm_le (hd : 2 ≤ d) (hlam : 0 < lam)
    (hu : isWholeSpaceWeakResolvent hγ j ν lam f u) : ‖u.1‖ ≤ lam⁻¹ * ‖f‖ :=
  (Energyform.wholeWeakResolvent_norm_bounds hd hlam ((congrArg (isWholeSpaceWeakResolvent hγ j ν lam f)
    (mk_map_snd_eq (A := ScalarL2 (Set.univ : Set (Vec d)))
    (W := HilbertVectorL2 (Set.univ : Set (Vec d))) (⇑Energyform.wholeGradientIso) u.1
      (Energyform.wholeGradientIso.apply_symm_apply u.2))).mpr hu)).1

/-- A viscous resolvent and its gradient form a function of `H¹(ℝ^d)`. -/
theorem exists_h1Function_viscousResolvent (hu : isWholeSpaceWeakResolvent hγ j ν lam f u) :
    ∃ w : H1Function (Set.univ : Set (Vec d)),
      w.toFun = u.1 ∧ w.grad = fun x ↦ WithLp.ofLp (u.2 x) :=
  ⟨⟨u.1, fun x ↦ WithLp.ofLp (u.2 x), Lp.memLp u.1, fun i ↦
    ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).comp_memLp'
      (Lp.memLp u.2)).mono_measure
      Measure.restrict_le_self, hu.1⟩, rfl, rfl⟩

/-- `u = ∫₀^∞ e^{-λt} P^ν_t f dt` for the `L²` semigroup `P^ν` of the viscous diffusion. -/
theorem viscousResolvent_eq_resolvent (hd : 2 ≤ d) (hlam : 0 < lam)
    (hu : isWholeSpaceWeakResolvent hγ j ν lam f u)
    (S : StronglyContinuousContractionSemigroup (Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))))
    (hS : Interfaces.Invariance.isWholeSpacePathSemigroup (Viscous.livePathLawFor hd hγ j ν) S) :
    u.1 = S.resolvent ⟨lam, hlam⟩ f :=
  (Energyform.dissResolventStmt_holds.2.1 d hd γ hγ j ν lam hlam f u hu S hS).2.trans
    (S.resolvent_apply ⟨lam, hlam⟩ f).symm

end ScalarMultifractal.Forced
