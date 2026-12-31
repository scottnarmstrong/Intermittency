module

public import SpontaneousStochasticity.Interfaces.Domain
public import Homogenization.Sobolev.H1.Definitions
import SpontaneousStochasticity.Domain.CubeApproximation
import SpontaneousStochasticity.Domain.WholeSpaceApproximation
import SpontaneousStochasticity.Energyform.WeakOperators
import Homogenization.Sobolev.H1.BasicLemmas

/-! # The common weak equation and estimates for viscous approximations -/

public section

namespace SpontaneousStochasticity.Domain

open DivergenceFormProcess.Form Energyform Filter Homogenization MeasureTheory Set TopologicalSpace
open Interfaces.Closed Interfaces.Domain Interfaces.Killedgraph
open ZeroTraceSobolev
open scoped Distributions Topology

/-- For either admissible domain, the viscous unit resolvents have strong L²
limit `u` and satisfy the distributional equation and both estimates in
sections/10-currents.tex:461–463. On a cube the Sobolev approximants have
zero trace. -/
theorem domain_approx {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    {Acc : Set (ShellSequence d)} (hAcc : isClosedCubeEvent hd hg P Acc) (hAccSign : SignInvariant Acc)
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L) (j : A) (hj : j.1 ∈ Acc)
    {G : Opens (Vec d)} (hG : isScalarGeneratorDomainSet G)
    (f u : ScalarL2 (G : Set (Vec d))) (hu : isKilledGraphResolvent (L j) G 1 f u) :
    let k : OmegaReg d gamma := ⟨j.1, hAreg j.2⟩
    ∃ (v : Ioi (0 : ℝ) → ScalarL2 (G : Set (Vec d)))
      (w : Ioi (0 : ℝ) → H1Function (G : Set (Vec d))),
      Tendsto v (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 u) ∧
      ∀ ν, (w ν).toScalarL2 = v ν ∧
        ((∃ (M : ℕ+), G = triadicCube d M) →
          ∃ w₀ : H10Function (G : Set (Vec d)), w₀.toH1Function = w ν) ∧
        (∀ φ : 𝓓(G, ℝ),
          (∫ x in (G : Set (Vec d)), (v ν x - f x) * φ x) =
            -(∫ x in (G : Set (Vec d)),
              vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg k x) ((w ν).grad x))
                (fun i => fderiv ℝ (⇑φ) x (basisVec i)))) ∧
        ‖v ν‖ ≤ ‖f‖ ∧ 2 * ν.1 * ‖(w ν).gradToHilbertVectorL2‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  intro k
  rcases hG with rfl | ⟨M, rfl⟩
  · obtain ⟨S, D, _, hlim, h⟩ := domain_approx_wholeSpace hd hg P A hAreg L hL j f u hu
    let v ν := ∫ t in Ioi (0 : ℝ), Real.exp (-t) • S ν t.toNNReal f
    let z (ν : Ioi (0 : ℝ)) := (v ν, wholeGradientIso.symm (D ν))
    have hz (ν : Ioi (0 : ℝ)) : z ν ∈ h1GraphClosedSubmodule := by
      apply (wholeWeakGradient_iff_graph (z ν)).mp
      simpa only [z, LinearIsometryEquiv.apply_symm_apply] using (h ν).1.1
    let w ν := toH1FunctionOfMemH1Graph (z ν) (hz ν)
    refine ⟨v, w, hlim, fun ν => ⟨toH1FunctionOfMemH1Graph_toScalarL2 _ _, ?_, ?_,
      (h ν).2.1, ?_⟩⟩
    · rintro ⟨M, hM⟩
      have hs : (Set.univ : Set (Vec d)) = openCube 0 ((3 : ℝ) ^ M.val) :=
        congrArg (fun U : Opens (Vec d) => (U : Set (Vec d))) hM
      let i : Fin d := ⟨0, by omega⟩
      let x : Vec d := fun _ => (3 : ℝ) ^ M.val
      have hmem : x ∈ openCube 0 ((3 : ℝ) ^ M.val) := hs ▸ mem_univ x
      have hlt : x i < (0 : Vec d) i + (3 : ℝ) ^ M.val / 2 := (hmem i (mem_univ i)).2
      have hp : (0 : ℝ) < (3 : ℝ) ^ M.val := by positivity
      change (3 : ℝ) ^ M.val < 0 + (3 : ℝ) ^ M.val / 2 at hlt
      linarith only [hlt, hp]
    · intro φ
      have hb := (h ν).1.2 φ
      rw [one_mul] at hb
      have hgEq : (w ν).grad =ᵐ[volume] (fun x => WithLp.ofLp (D ν x)) := by
        have h₁ := coeFn_hilbertVectorL2ToVectorL2 (f := (z ν).2)
        have h₂ := wholeGradientIso_ae (z ν).2
        change _ =ᵐ[volume.restrict (Set.univ : Set (Vec d))] _ at h₁
        rw [Measure.restrict_univ] at h₁
        rw [show wholeGradientIso (z ν).2 = D ν from
          LinearIsometryEquiv.apply_symm_apply wholeGradientIso (D ν)] at h₂
        exact h₁.trans (h₂.mono fun _ hx => congrArg WithLp.ofLp hx.symm)
      change (∫ x in (Set.univ : Set (Vec d)), (v ν x - f x) * φ x) =
        -(∫ x in (Set.univ : Set (Vec d)), _)
      simp only [setIntegral_univ]
      have hflux := integral_congr_ae (hgEq.mono fun x hx =>
        congrArg (fun grad => vecDot (matVecMul
          (ν.1 • (1 : Mat d) + anchoredStream hg k x) grad)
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
        (∫ x, vecDot (matVecMul (ν.1 • (1 : Mat d) + anchoredStream hg k x)
          (WithLp.ofLp (D ν x))) (fun i => fderiv ℝ (⇑φ) x (basisVec i))) =
        ∫ x, f x * φ x at hb
      linarith only [hb]
    · change 2 * ν.1 * ‖(w ν).gradToHilbertVectorL2‖ ^ 2 ≤ ‖f‖ ^ 2
      rw [show (w ν).gradToHilbertVectorL2 = (z ν).2 from
        toH1FunctionOfMemH1Graph_gradToHilbertVectorL2 _ _]
      exact (LinearIsometryEquiv.norm_map wholeGradientIso.symm (D ν)) ▸ (h ν).2.2
  · obtain ⟨hlim, h⟩ := domain_approx_cube hd hg P hAcc hAccSign A hAreg L hL j hj M f u hu
    dsimp only at hlim h
    choose w hw hweak hnorm hgrad using h
    let v (ν : Ioi (0 : ℝ)) :=
      toL2 (Resolvent.killedResolvent hg k 0 ((3 : ℝ) ^ M.val) ν.2 zero_le_one f)
    have hv (ν : Ioi (0 : ℝ)) : (w ν).toH1Function.toScalarL2 = v ν := by
      rw [← toL2_ofH10Function, hw ν]
    refine ⟨v, fun ν => (w ν).toH1Function, hlim, fun ν =>
      ⟨hv ν, fun _ => ⟨w ν, rfl⟩, ?_, hnorm ν, hgrad ν⟩⟩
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
      _ = -(∫ x in (openCube (0 : Vec d) ((3 : ℝ) ^ M.val)),
          (f x - (w ν).toH1Function.toFun x) * φ x) := by
        rw [← integral_neg]
        apply integral_congr_ae
        exact .of_forall fun x => by ring
      _ = _ := congrArg Neg.neg htest.symm

end SpontaneousStochasticity.Domain
