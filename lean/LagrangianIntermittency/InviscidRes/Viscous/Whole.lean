module

public import SpontaneousStochasticity.Domain.WholeSpaceApproximation
public import LagrangianIntermittency.InviscidRes.Linf.Main
public import LagrangianIntermittency.InviscidRes.Null.Main
import LagrangianIntermittency.InviscidRes.Viscous.GraphPair
import SpontaneousStochasticity.Energyform.WeakOperators
import SpontaneousStochasticity.Interfaces.Domain

/-! # The viscous unit resolvents on the whole space, with their `L^∞` bound

SS's `domain_approx_wholeSpace` (SS10:459–464) gives `v_ν = ∫ e^{−t} S_ν(t) f`, `S_ν` the `L²(ℝ^d)`
semigroup of the viscous path laws (`isWholeSpacePathSemigroup`), and the weak gradient `D_ν`. We
add the `H¹(ℝ^d)` representative `w_ν`, the smooth-test weak equation and `‖v_ν‖_∞ ≤ ‖f‖_∞`
(SS10:510) from `lrlinf_resolvent` for `S_ν` and `lrnull_viscous`.

Adapted from the SpontaneousStochasticity library: Domain/Approximation.lean (proof of
domain_approx) -/

public section

open SpontaneousStochasticity
open Filter Homogenization MarkovProcess.Semigroup MeasureTheory Set TopologicalSpace
open Energyform Interfaces.Energyform Interfaces.Invariance Interfaces.Killedgraph
open scoped Distributions NNReal Topology

namespace LagrangianIntermittency.InviscidRes

noncomputable section

variable {d : ℕ}

/-- The viscous unit resolvents on `ℝ^d` (`G = ⊤`): strong `L²` convergence to `u`, an `H¹`
representative `w_ν`, the smooth-test weak equation `∫ (v_ν − f)φ = −∫ (ν + k)∇w_ν·∇φ`, and
`‖v_ν‖_∞ ≤ ‖f‖_∞` (SS10:461–463, SS10:510). -/
theorem lrvisc_whole_approx (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    (P : ProbabilityMeasure (ShellSequence d))
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d γ) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hγ) A hAreg L) (j : A)
    (f u : ScalarL2 ((⊤ : Opens (Vec d)) : Set (Vec d)))
    (hu : isKilledGraphResolvent (L j) ⊤ 1 f u)
    (hf : MemLp (⇑f) ⊤ (volume.restrict ((⊤ : Opens (Vec d)) : Set (Vec d)))) :
    let k : OmegaReg d γ := ⟨j.1, hAreg j.2⟩
    ∃ (v : Ioi (0 : ℝ) → ScalarL2 ((⊤ : Opens (Vec d)) : Set (Vec d)))
      (w : Ioi (0 : ℝ) → H1Function ((⊤ : Opens (Vec d)) : Set (Vec d))),
      Tendsto v (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 u) ∧
      ∀ ν, (w ν).toScalarL2 = v ν ∧
        (∀ φ : 𝓓((⊤ : Opens (Vec d)), ℝ),
          (∫ x in ((⊤ : Opens (Vec d)) : Set (Vec d)), (v ν x - f x) * φ x) =
            -(∫ x in ((⊤ : Opens (Vec d)) : Set (Vec d)),
              vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ k x) ((w ν).grad x))
                (fun i => fderiv ℝ (⇑φ) x (basisVec i)))) ∧
        MemLp (⇑(v ν)) ⊤ (volume.restrict ((⊤ : Opens (Vec d)) : Set (Vec d))) ∧
        (eLpNorm (⇑(v ν)) ⊤ (volume.restrict ((⊤ : Opens (Vec d)) : Set (Vec d)))).toReal ≤
          (eLpNorm (⇑f) ⊤ (volume.restrict ((⊤ : Opens (Vec d)) : Set (Vec d)))).toReal := by
  intro k
  obtain ⟨Sν, D, hSν, hlim, h⟩ := Domain.domain_approx_wholeSpace hd hγ P A hAreg L hL j f u hu
  classical
  let v (ν : Ioi (0 : ℝ)) := ∫ t in Ioi (0 : ℝ), Real.exp (-t) • Sν ν t.toNNReal f
  obtain ⟨z, hzv⟩ := exists_graph_pairs v D
  have hz (ν : Ioi (0 : ℝ)) : z ν ∈ h1GraphClosedSubmodule := by
    apply (wholeWeakGradient_iff_graph (z ν)).mp
    rw [(hzv ν).1, (hzv ν).2]
    exact (h ν).1.1
  let w (ν : Ioi (0 : ℝ)) := toH1FunctionOfMemH1Graph (z ν) (hz ν)
  refine ⟨v, w, hlim, fun ν => ⟨(toH1FunctionOfMemH1Graph_toScalarL2 _ _).trans (hzv ν).1, ?_, ?_⟩⟩
  · intro φ
    have hb := (h ν).1.2 φ
    rw [one_mul] at hb
    have hgEq : (w ν).grad =ᵐ[volume] (fun x => WithLp.ofLp (D ν x)) := by
      have h₁ := coeFn_hilbertVectorL2ToVectorL2 (f := (z ν).2)
      have h₂ := wholeGradientIso_ae (z ν).2
      change _ =ᵐ[volume.restrict (Set.univ : Set (Vec d))] _ at h₁
      rw [Measure.restrict_univ] at h₁
      rw [(hzv ν).2] at h₂
      exact h₁.trans (h₂.mono fun _ hx => congrArg WithLp.ofLp hx.symm)
    change (∫ x in (Set.univ : Set (Vec d)), (v ν x - f x) * φ x) =
      -(∫ x in (Set.univ : Set (Vec d)), _)
    simp only [setIntegral_univ]
    have hflux := integral_congr_ae (hgEq.mono fun x hx =>
      congrArg (fun grad => vecDot (matVecMul
        (ν.1 • (1 : Mat d) + anchoredStream hγ k x) grad)
        (fun i => fderiv ℝ (⇑φ) x (basisVec i))) hx)
    rw [hflux]
    have hmem (g : ScalarL2 (Set.univ : Set (Vec d))) : MemLp (⇑g) 2 volume := by
      simpa only [Measure.restrict_univ] using (Lp.memLp g)
    have hφ := φ.continuous.memLp_of_hasCompactSupport (μ := volume) (p := 2) φ.hasCompactSupport
    have hleft := integral_sub ((hmem (v ν)).integrable_mul hφ) ((hmem f).integrable_mul hφ)
    change (∫ x, v ν x * φ x - f x * φ x) =
      (∫ x, v ν x * φ x) - ∫ x, f x * φ x at hleft
    simp only [sub_mul, hleft]
    change (∫ x, v ν x * φ x) +
      (∫ x, vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hγ k x)
        (WithLp.ofLp (D ν x))) (fun i => fderiv ℝ (⇑φ) x (basisVec i))) =
      ∫ x, f x * φ x at hb
    linarith only [hb]
  · have hlap : (Sν ν).resolvent ⟨1, one_pos⟩ f = v ν := by
      simpa only [StronglyContinuousContractionSemigroup.laplaceIntegrand, neg_one_mul] using
        (Sν ν).resolvent_apply ⟨1, one_pos⟩ f
    have := lrlinf_resolvent (L := Viscous.livePathLawFor hd hγ k ν) ⊤ (Sν ν)
      (fun g => (hSν ν g).1)
      (fun t N hN hN0 => lrnull_viscous hd hγ k ν _ t N hN hN0) ⟨1, one_pos⟩ f hf
    rw [hlap] at this
    simpa only [inv_one, one_mul] using this

end

end LagrangianIntermittency.InviscidRes
