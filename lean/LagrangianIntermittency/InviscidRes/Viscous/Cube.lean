module

public import SpontaneousStochasticity.Domain.CubeApproximation
import SpontaneousStochasticity.Resolvent.Killed.Operator
import SpontaneousStochasticity.Viscous.Data.Series

/-! # The viscous Dirichlet resolvents on a triadic cube, with their `L^∞` bound

SS's `domain_approx_cube` (SS10:459–464) gives the viscous Dirichlet resolvents
`v_ν = killedResolvent … f` with an `H¹₀` witness; we add the smooth-test weak equation on the cube
and `‖v_ν‖_∞ ≤ ‖f‖_∞` (SS10:510), from `killedResolventL2_linf` (the pattern of
`killedResolvent_memLp_top`).

Adapted from the SpontaneousStochasticity library: Domain/Approximation.lean (proof of
domain_approx) -/

public section

open SpontaneousStochasticity
open DivergenceFormProcess.Form Filter Homogenization MeasureTheory Resolvent Set TopologicalSpace
open Interfaces.Closed Interfaces.Event Interfaces.Killedgraph
open ZeroTraceSobolev
open scoped Distributions Topology

namespace LagrangianIntermittency.InviscidRes

noncomputable section

variable {d : ℕ}

/-- `‖v_ν‖_∞ ≤ ‖f‖_∞` for the unit viscous Dirichlet resolvent of a bounded load on a cube. -/
theorem lrvisc_cube_linf [NeZero d] {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (k : OmegaReg d γ)
    (M : ℕ+) {ν : ℝ} (hν : 0 < ν) (f : ScalarL2 (triadicCube d M : Set (Vec d)))
    (hf : MemLp (⇑f) ⊤ (volume.restrict (triadicCube d M : Set (Vec d)))) :
    MemLp (⇑(toL2 (killedResolvent hγ k 0 ((3 : ℝ) ^ M.val) hν zero_le_one f))) ⊤
        (volume.restrict (triadicCube d M : Set (Vec d))) ∧
      (eLpNorm (⇑(toL2 (killedResolvent hγ k 0 ((3 : ℝ) ^ M.val) hν zero_le_one f))) ⊤
        (volume.restrict (triadicCube d M : Set (Vec d)))).toReal ≤
        (eLpNorm (⇑f) ⊤ (volume.restrict (triadicCube d M : Set (Vec d)))).toReal := by
  have hQ := killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)
  obtain ⟨_, hEll⟩ := killed_exists_viscous_ellipticity hQ hν
    (Viscous.anchoredStream_skew hγ k) (Viscous.anchoredStream_continuous hγ k).continuousOn
  have he := (killedResolvent_weak_iff hγ k 0 ((3 : ℝ) ^ M.val) hν zero_le_one f _).1
    ((killedResolventLinear_weak_iff hQ hν zero_le_one hEll f _).2 rfl)
  rw [← he]
  have h := killedResolventL2_linf hQ hν one_pos
    (Filter.Eventually.of_forall (Viscous.anchoredStream_skew hγ k)) hEll f hf
  rw [inv_one, one_mul] at h
  exact h

/-- The viscous Dirichlet resolvents on a triadic cube `G`: strong `L²` convergence to `u`, an `H¹`
representative `w_ν` solving the smooth-test weak equation `∫_G (v_ν − f)φ = −∫_G (ν + k)∇w_ν·∇φ`,
and `‖v_ν‖_∞ ≤ ‖f‖_∞` (SS10:461–463, SS10:510). -/
theorem lrvisc_cube_approx [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (P : ProbabilityMeasure (ShellSequence d)) {Acc : Set (ShellSequence d)}
    (hAcc : isClosedCubeEvent hd hγ P Acc) (hAccSign : SignInvariant Acc)
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d γ) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hγ) A hAreg L) (j : A)
    (hj : j.1 ∈ Acc) (M : ℕ+) (f u : ScalarL2 (triadicCube d M : Set (Vec d)))
    (hu : isKilledGraphResolvent (L j) (triadicCube d M) 1 f u)
    (hf : MemLp (⇑f) ⊤ (volume.restrict (triadicCube d M : Set (Vec d)))) :
    let k : OmegaReg d γ := ⟨j.1, hAreg j.2⟩
    ∃ (v : Ioi (0 : ℝ) → ScalarL2 (triadicCube d M : Set (Vec d)))
      (w : Ioi (0 : ℝ) → H1Function (triadicCube d M : Set (Vec d))),
      Tendsto v (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 u) ∧
      ∀ ν, (w ν).toScalarL2 = v ν ∧
        (∀ φ : 𝓓(triadicCube d M, ℝ),
          (∫ x in (triadicCube d M : Set (Vec d)), (v ν x - f x) * φ x) =
            -(∫ x in (triadicCube d M : Set (Vec d)),
              vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ k x) ((w ν).grad x))
                (fun i => fderiv ℝ (⇑φ) x (basisVec i)))) ∧
        MemLp (⇑(v ν)) ⊤ (volume.restrict (triadicCube d M : Set (Vec d))) ∧
        (eLpNorm (⇑(v ν)) ⊤ (volume.restrict (triadicCube d M : Set (Vec d)))).toReal ≤
          (eLpNorm (⇑f) ⊤ (volume.restrict (triadicCube d M : Set (Vec d)))).toReal := by
  intro k
  obtain ⟨hlim, h⟩ := Domain.domain_approx_cube hd hγ P hAcc hAccSign A hAreg L hL j hj M f u hu
  dsimp only at hlim h
  choose w hw hweak _ _ using h
  let v (ν : Ioi (0 : ℝ)) :=
    toL2 (killedResolvent hγ k 0 ((3 : ℝ) ^ M.val) ν.2 zero_le_one f)
  have hv (ν : Ioi (0 : ℝ)) : (w ν).toH1Function.toScalarL2 = v ν := by
    rw [← toL2_ofH10Function, hw ν]
  refine ⟨v, fun ν => (w ν).toH1Function, hlim, fun ν => ⟨hv ν, ?_, lrvisc_cube_linf hγ k M ν.2 f hf⟩⟩
  intro φ
  let test := H10Function.ofContDiff (triadicCube d M).isOpen
    φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  have htest := (hweak ν).2 test
  have he : (v ν : Vec d → ℝ) =ᵐ[volume.restrict (triadicCube d M : Set (Vec d))]
      (w ν).toH1Function.toFun := by
    rw [← hv ν]
    exact (w ν).toH1Function.coeFn_toScalarL2
  calc
    _ = ∫ x in (triadicCube d M : Set (Vec d)), ((w ν).toH1Function.toFun x - f x) * φ x :=
      integral_congr_ae (he.mono fun x hx => congrArg (fun t => (t - f x) * φ x) hx)
    _ = -(∫ x in (triadicCube d M : Set (Vec d)), (f x - (w ν).toH1Function.toFun x) * φ x) := by
      rw [← integral_neg]
      exact integral_congr_ae (.of_forall fun x => by ring)
    _ = _ := congrArg Neg.neg htest.symm

end

end LagrangianIntermittency.InviscidRes
