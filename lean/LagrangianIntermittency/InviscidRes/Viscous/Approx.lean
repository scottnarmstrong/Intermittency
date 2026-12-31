module

public import LagrangianIntermittency.InviscidRes.Viscous.Cube
public import LagrangianIntermittency.InviscidRes.Viscous.Whole
public import LagrangianIntermittency.Frozen.Defs.inviscidDiffusion

/-! # The viscous resolvents for both generator domains

`lrvisc_approx` joins `lrvisc_cube_approx` and `lrvisc_whole_approx` along the case split
`G = ⊤ ∨ G` a triadic cube, at the inviscid diffusion of a sample `ω` of an
`IsInviscidLimitFamily` locus. -/

public section

open SpontaneousStochasticity Filter Homogenization MeasureTheory Set TopologicalSpace
open SpontaneousStochasticity.Interfaces.Closed SpontaneousStochasticity.Interfaces.Killedgraph
open scoped Distributions Topology

namespace LagrangianIntermittency.InviscidRes

noncomputable section

variable {d : ℕ}

/-- The viscous unit resolvents `v_ν ∈ L²(G)` with `H¹(G)` representatives `w_ν`, for `G = ℝ^d`
or a triadic cube: `v_ν → u`, the smooth-test weak equation of SS10:461–463, and
`‖v_ν‖_∞ ≤ ‖f‖_∞` (SS10:510). -/
theorem lrvisc_approx [NeZero d] (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (P : ProbabilityMeasure (ShellSequence d)) {A Acc : Set (ShellSequence d)}
    (hA : A ⊆ OmegaReg d γ)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hγ) A hA
      (fun j ↦ inviscidDiffusion hd hγ j.1))
    (hAcc : isClosedCubeEvent hd hγ P Acc) (hAccSign : SignInvariant Acc)
    {ω : ShellSequence d} (hω : ω ∈ A) (hωAcc : ω ∈ Acc) (G : Opens (Vec d))
    (hG : G = ⊤ ∨ ∃ M : ℕ+, G = triadicCube d M) (f u : Lp ℝ 2 (volume.restrict (G : Set (Vec d))))
    (hf : MemLp (⇑f) ⊤ (volume.restrict (G : Set (Vec d))))
    (hu : HasPathGeneratorValue (inviscidDiffusion hd hγ ω) G u ((1 : ℝ) • u - f)) :
    ∃ (v : Ioi (0 : ℝ) → Lp ℝ 2 (volume.restrict (G : Set (Vec d))))
      (w : Ioi (0 : ℝ) → H1Function (G : Set (Vec d))),
      Tendsto v (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 u) ∧
      ∀ ν, (w ν).toScalarL2 = v ν ∧
        (∀ φ : 𝓓(G, ℝ), ∫ x in (G : Set (Vec d)), (v ν x - f x) * φ x =
          -∫ x in (G : Set (Vec d)), vecDot (matVecMul (ν.1 • (1 : Mat d) +
            anchoredStream hγ ⟨ω, hA hω⟩ x) ((w ν).grad x))
            (fun i ↦ fderiv ℝ (⇑φ) x (basisVec i))) ∧
        MemLp (⇑(v ν)) ⊤ (volume.restrict (G : Set (Vec d))) ∧
        (eLpNorm (⇑(v ν)) ⊤ (volume.restrict (G : Set (Vec d)))).toReal ≤
          (eLpNorm (⇑f) ⊤ (volume.restrict (G : Set (Vec d)))).toReal := by
  rcases hG with rfl | ⟨M, rfl⟩
  · exact lrvisc_whole_approx hd hγ P A hA (fun j ↦ inviscidDiffusion hd hγ j.1) hL ⟨ω, hω⟩
      f u hu hf
  · exact lrvisc_cube_approx hd hγ P hAcc hAccSign A hA (fun j ↦ inviscidDiffusion hd hγ j.1) hL
      ⟨ω, hω⟩ hωAcc M f u hu hf

end

end LagrangianIntermittency.InviscidRes
