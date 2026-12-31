module

public import SpontaneousStochasticity.Interfaces.Closed
public import SpontaneousStochasticity.Interfaces.Domain
public import SpontaneousStochasticity.Interfaces.Oplimit
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import SpontaneousStochasticity.Cellpair.Projection
import SpontaneousStochasticity.Current.TestPairing
import SpontaneousStochasticity.Domain.Close.FluxInterface
import SpontaneousStochasticity.Domain.Close.FluxLocality
import SpontaneousStochasticity.Domain.Close.MolecularLimit
import SpontaneousStochasticity.Domain.Close.SkewLimit
import SpontaneousStochasticity.Domain.Close.ViscousCutoff
import SpontaneousStochasticity.Domain.Close.ViscousSubsequence
import SpontaneousStochasticity.Domain.CutoffBounds
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-! # The distributional divergence of the local generator-domain flux -/

public section

namespace SpontaneousStochasticity.Domain

open Cellprob Filter Function Homogenization Homogenization.Book.Ch02 MeasureTheory Set TopologicalSpace
open Interfaces.Closed Interfaces.Domain Interfaces.Killedgraph Interfaces.Oplimit
open scoped Distributions ENNReal Topology

variable {d : ℕ}

private theorem domain_gradient_test {G : Opens (Vec d)} (φ : 𝓓(G, ℝ)) :
    ∃ ψ : 𝓓(G, (EuclideanSpace ℝ (Fin d))), (∀ x i, ψ x i = fderiv ℝ (⇑φ) x (basisVec i)) ∧
      tsupport (⇑ψ) ⊆ tsupport (⇑φ) := by
  let ψ (x : Vec d) : (EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 (fun i => fderiv ℝ (⇑φ) x (basisVec i))
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_piLp' 2 (fun i => (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const)
  have hc : tsupport ψ ⊆ tsupport (⇑φ) := closure_minimal (fun x hx => by
    by_contra hn
    exact (notMem_support.mpr (by simp [ψ, Pi.zero_def, fderiv_of_notMem_tsupport ℝ hn])) hx) (isClosed_tsupport (⇑φ))
  exact ⟨⟨ψ, hψ, φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport ψ) hc,
    hc.trans φ.tsupport_subset⟩, fun _ _ => rfl, hc⟩

private theorem domain_viscous_divergence_pairing {G : Opens (Vec d)} (W : Domain d)
    (hWG : (W : Set (Vec d)) ⊆ (G : Set (Vec d))) (w : H1Function (G : Set (Vec d)))
    (ν : ℝ) (κ : Vec d → Mat d) (f v : ScalarL2 (G : Set (Vec d)))
    (J : CurrentWithDivergence (⟨W, W.isOpen⟩ : Opens (Vec d)))
    (hJ : ∀ᵐ x ∂volume.restrict (W : Set (Vec d)), J.1.1 x =
      HilbertVec.ofVec (matVecMul (ν • (1 : Mat d) + κ x) (w.grad x)))
    (hdiv : ∀ᵐ x ∂volume.restrict (W : Set (Vec d)), J.1.2 x = f x - v x)
    (φ : 𝓓(G, ℝ)) (hφW : tsupport (⇑φ) ⊆ (W : Set (Vec d))) :
    let ψ (x : Vec d) (i : Fin d) := fderiv ℝ (⇑φ) x (basisVec i)
    ν * (∫ x in (G : Set (Vec d)), vecDot (w.grad x) (ψ x)) +
      (∫ x in (G : Set (Vec d)), vecDot (matVecMul (κ x) (w.grad x)) (ψ x)) =
      -(∫ x in (G : Set (Vec d)), (v x - f x) * φ x) := by
  intro ψ
  let φW : 𝓓((⟨W, W.isOpen⟩ : Opens (Vec d)), ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, hφW⟩
  have hψ : MemVectorL2 (W : Set (Vec d)) ψ :=
    MemLp.of_eval fun i => by
      have hDi : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ (⇑φ) x (basisVec i)) :=
        (φ.contDiff.fderiv_right (by simp)).clm_apply (contDiff_const (c := basisVec i))
      exact hDi.continuous.memLp_of_hasCompactSupport (φ.hasCompactSupport.fderiv_apply ℝ (basisVec i))
  have hwtest := J.2 φW
  change (∫ x in (W : Set (Vec d)), vecDot (fun i => J.1.1 x i) (ψ x)) =
    ∫ x in (W : Set (Vec d)), J.1.2 x * φ x at hwtest
  rw [domain_current_pairing_split hWG w ν κ J.1.1 hJ ψ hψ] at hwtest
  have hzero (x : Vec d) (hx : x ∉ (W : Set (Vec d))) : ψ x = 0 := by
    funext i
    change fderiv ℝ (⇑φ) x (basisVec i) = 0
    rw [fderiv_of_notMem_tsupport ℝ (fun ht => hx (hφW ht)), zero_apply]
  have hset (F : Vec d → ℝ) (hF : ∀ x ∉ (W : Set (Vec d)), F x = 0) :
      ∫ x in (W : Set (Vec d)), F x = ∫ x in (G : Set (Vec d)), F x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hF,
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => hF x (fun H => hx (hWG H)))]
  rw [hset _ (fun x hx => by rw [hzero x hx, vecDot_zero_right]),
    hset _ (fun x hx => by rw [hzero x hx, vecDot_zero_right])] at hwtest
  calc
    _ = ∫ x in (W : Set (Vec d)), J.1.2 x * φ x := hwtest
    _ = ∫ x in (W : Set (Vec d)), -((v x - f x) * φ x) := by
      apply integral_congr_ae
      filter_upwards [hdiv] with x hx
      rw [hx, ← neg_mul, neg_sub]
    _ = _ := by
      rw [hset _ (fun x hx => by rw [image_eq_zero_of_notMem_tsupport (fun ht => hx (hφW ht)),
        mul_zero, neg_zero]), integral_neg]

/-- Proposition p.domain(i)'s distributional divergence identity.
The molecular part vanishes along the cell-cost subsequence, and the skew
part converges to the same cutoff-independent flux as in Step 3. -/
theorem domain_flux_divergence {d : ℕ} [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    {Acc : Set (ShellSequence d)} (hAcc : isClosedCubeEvent hd hg P Acc) (hAccSign : SignInvariant Acc)
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L) (j : A) (hj : j.1 ∈ Acc)
    (cells : ℕ+ → Set (ShellSequence d))
    (hc : ∀ M, isCurrentsCellEvent hg M (cells M)) (hjc : ∀ M, j.1 ∈ cells M)
    {G : Opens (Vec d)} (hG : isScalarGeneratorDomainSet G)
    (f u : ScalarL2 (G : Set (Vec d))) (hu : isKilledGraphResolvent (L j) G 1 f u)
    (θ : ℝ) (hθ₁ : gamma / 2 < θ) (hθ₂ : θ < gamma)
    (φ ζ : 𝓓(G, ℝ)) (hφζ : tsupport (⇑φ) ⊆ interior {x | ζ x = 1}) :
    hasDomainFluxPairing θ (anchoredStream hg ⟨j.1, hAreg j.2⟩) (⇑u) (⇑ζ)
      (fun x i => Complex.ofReal (fderiv ℝ (⇑φ) (WithLp.ofLp x) (basisVec i)))
      (Complex.ofReal (-(∫ x in (G : Set (Vec d)), (u x - f x) * φ x))) := by
  let s : OmegaReg d gamma := ⟨j.1, hAreg j.2⟩
  let κ := anchoredStream hg s
  let ζ₀ : 𝓓((⊤ : Opens (Vec d)), ℝ) :=
    ⟨ζ, ζ.contDiff, ζ.hasCompactSupport, subset_univ _⟩
  have hθ : 0 < θ := by linarith only [hg.1, hθ₁]
  obtain ⟨M, hζW, hM⟩ := domain_smallest_centered_cube (tsupport (⇑ζ)) ζ.hasCompactSupport
  let Q := originCube d (M : ℤ)
  let W := openCubeSet Q
  have he : (triadicCube d M : Set (Vec d)) = W := Cellpair.triadicCube_eq_cellpair_openCubeSet d M
  have hζ' : tsupport (⇑ζ₀) ⊆ W := he ▸ hζW
  have hWG : W ⊆ (G : Set (Vec d)) := by
    rw [← he]
    rcases hG with hG | ⟨m, hm⟩
    · rw [hG]; exact subset_univ _
    · rw [hm]
      exact hM m (hm ▸ ζ.tsupport_subset)
  have hW : IsOpenBoundedConvexDomain W := by
    rw [← he]
    exact Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)
  obtain ⟨_, indices, _, C, _, _, _, _, _, hν, _, hsub⟩ :=
    domain_viscous_subsequence hd hg P hAcc hAccSign A hAreg L hL j hj M (hc M) (hjc M) θ hθ₁ hθ₂
  let ν (n : ℕ) := cellDyadicViscosity (indices n)
  obtain ⟨v, w, J, hv, hw⟩ := hsub G hG hWG f u hu
  have hC (n : ℕ) (i : Fin d) :
      HasSobolevNormLE (-θ) (W.indicator (fun x => (w n).grad x i)) (C * ‖f‖) := by
    obtain ⟨D, hD, hDb⟩ := (hw n).2.2.2.2.2.2
    have hh : (D i) ^ 2 ≤ ∑ j, (D j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (D j)) (Finset.mem_univ i)
    have hle := (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hh))
    obtain ⟨a, b, ha, hb, hnorm⟩ := hD i
    exact ⟨a, b, ha, hb, hnorm.trans (hle.trans hDb)⟩
  obtain ⟨U, U₀, g, V, V₀, D, hU, _, hU₀, hV₀, hgr⟩ :=
    domain_cutoff_viscous_bessel_gradients hθ (by linarith only [hθ₂, hg.2]) hW hWG ζ₀ hζ'
      v u hv w (fun n => (hw n).1) (C * ‖f‖) ‖f‖ (fun n => (hw n).2.1) hC
  obtain ⟨ψ, hψ, hsupp⟩ := domain_gradient_test φ
  have hcut := domain_subcritical_test_cutoff hd hg P hAcc hAccSign A hAreg L hL j hj
    cells hc hjc hG f u hu θ hθ₁
  obtain ⟨a, ha⟩ :=
    (domain_flux_locality_of_subcritical hg s hθ₁ hθ₂ (⇑u) hcut).1 ψ
  have hpair := ha ζ (hsupp.trans hφζ)
  simp only [hψ] at hpair
  obtain ⟨b, q, hb, hrep⟩ := domain_flux_pairing_representatives hpair U₀ V₀ hU₀ hV₀
  let T (x : Vec d) (i : Fin d) := fderiv ℝ (⇑φ) x (basisVec i)
  have hT (x : Vec d) (hx : x ∉ interior {x | ζ₀ x = 1}) : T x = 0 := by
    funext i
    exact congrArg (fun L : Vec d →L[ℝ] ℝ => L (basisVec i))
      (fderiv_of_notMem_tsupport ℝ (fun H => hx (hφζ H)))
  have hskew := domain_tendsto_physical_skew_pairing hWG ζ₀ hζ' w (fun n => ⇑(v n)) κ
    (fun _ => T) (fun _ => hT) U U₀ hU g V (fun _ => b) (fun _ => q) V₀ q D
    hgr hV₀ (fun _ i => (hb i).1) (fun _ i => (hb i).2) (fun _ => tendsto_const_nhds)
  rw [← hrep] at hskew
  have hν' : Tendsto (fun n => (ν n).1) atTop (𝓝 0) :=
    (tendsto_comap_iff.mp hν).mono_right nhdsWithin_le_nhds
  have hTL : MemVectorL2 (G : Set (Vec d)) T :=
    MemLp.of_eval fun i => by
      have hDi : ContDiff ℝ (⊤ : ℕ∞) (fun x => fderiv ℝ (⇑φ) x (basisVec i)) :=
        (φ.contDiff.fderiv_right (by simp)).clm_apply (contDiff_const (c := basisVec i))
      exact hDi.continuous.memLp_of_hasCompactSupport (φ.hasCompactSupport.fderiv_apply ℝ (basisVec i))
  have hm := domain_molecular_pairing_tendsto_zero (fun n => (ν n).1) hν' (fun n => (ν n).2.le)
    w ‖f‖ (norm_nonneg _) (fun n => (hw n).2.2.1) (fun _ => T) (fun _ => hTL)
    ‖toHilbertVectorL2OfVecField hTL‖ (fun _ => le_rfl)
  have hφW : tsupport (⇑φ) ⊆ W := fun x hx =>
    hζ' (subset_closure (mem_support.mpr (by
      have hh := interior_subset (s := {x | ζ x = 1}) (hφζ hx)
      change ζ₀ x ≠ 0
      rw [show ζ₀ x = 1 from hh]
      exact one_ne_zero)))
  have heq (n : ℕ) := domain_viscous_divergence_pairing (cubeDomain Q) hWG (w n) (ν n).1 κ f
    (v n) (J n) (hw n).2.2.2.1 (hw n).2.2.2.2.1 φ hφW
  have hl : Tendsto (fun n => -(∫ x in (G : Set (Vec d)), (v n x - f x) * φ x))
      atTop (𝓝 (-(∫ x in (G : Set (Vec d)), (u x - f x) * φ x))) := by
    have hφL : MemLp (⇑φ) 2 (volume.restrict (G : Set (Vec d))) :=
      φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    have H := (Current.current_pairing_tendsto hφL
      (hv.sub (tendsto_const_nhds (x := f)))).neg
    have hsub (a : ScalarL2 (G : Set (Vec d))) :
        (∫ x in (G : Set (Vec d)), (a - f) x * φ x) =
          ∫ x in (G : Set (Vec d)), (a x - f x) * φ x :=
      integral_congr_ae ((Lp.coeFn_sub a f).mono fun x hx => congrArg (· * φ x) hx)
    simpa only [hsub] using H
  have hsum := ((Complex.continuous_ofReal.tendsto 0).comp hm).add hskew
  have ha' := (Complex.continuous_ofReal.tendsto _).comp hl
  have hh : a = Complex.ofReal (-(∫ x in (G : Set (Vec d)), (u x - f x) * φ x)) := by
    apply tendsto_nhds_unique _ ha'
    simpa only [Complex.ofReal_zero, zero_add] using hsum.congr (fun n => by
      dsimp only [Function.comp_apply]
      rw [← Complex.ofReal_add]
      exact congrArg Complex.ofReal (heq n))
  exact hh ▸ hpair

end SpontaneousStochasticity.Domain
