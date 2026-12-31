module

public import SpontaneousStochasticity.Interfaces.Closed
public import SpontaneousStochasticity.Interfaces.Domain
public import SpontaneousStochasticity.Interfaces.Oplimit
import Homogenization.Sobolev.H1.BasicLemmas
import SpontaneousStochasticity.Domain.Close.CommutatorLimit
import SpontaneousStochasticity.Domain.Close.DefectLimit
import SpontaneousStochasticity.Domain.Close.FluxInterface
import SpontaneousStochasticity.Domain.Close.FluxLocality
import SpontaneousStochasticity.Domain.Close.GradientTest
import SpontaneousStochasticity.Domain.Close.LocalCells
import SpontaneousStochasticity.Domain.Close.PhysicalCellPairing
import SpontaneousStochasticity.Domain.Close.ViscousSubsequence
import SpontaneousStochasticity.Domain.CutoffBounds
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.Domain.PairingLimit
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-! # Vanishing local dissipation forces a zero distributional gradient -/

public section

namespace SpontaneousStochasticity.Domain

open Cellpair Cellprob Filter Function Homogenization Homogenization.Book.Ch02
open Interfaces.Closed Interfaces.Domain Interfaces.Killedgraph Interfaces.Oplimit
open MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Topology

variable {d : ℕ}

private theorem domain_cutoff_one_support {G : Opens (Vec d)} (ζ : 𝓓(G, ℝ)) :
    interior {x | ζ x = 1} ⊆ tsupport (⇑ζ) := fun x hx =>
  subset_closure (mem_support.mpr (by
    have hh := interior_subset (s := {x | ζ x = 1}) hx
    rw [show ζ x = 1 from hh]; exact one_ne_zero))

/-- The converse clause of `p.domain`(ii). Vanishing commutator limits give vanishing molecular
dissipation along the cell-cost subsequence, and then the two-scale estimate annihilates each
distributional gradient test. -/
theorem domain_zero_gradient_of_commutators [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    {Acc : Set (ShellSequence d)} (hAcc : isClosedCubeEvent hd hg P Acc) (hAccSign : SignInvariant Acc)
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L) (j : A) (hj : j.1 ∈ Acc)
    (cells : ℕ+ → Set (ShellSequence d))
    (hc : ∀ M, isCurrentsCellEvent hg M (cells M)) (hjc : ∀ M, j.1 ∈ cells M)
    {G : Opens (Vec d)} (hG : isScalarGeneratorDomainSet G)
    (f u : ScalarL2 (G : Set (Vec d))) (hu : isKilledGraphResolvent (L j) G 1 f u)
    {U : Opens (Vec d)} (hUG : U ≤ G) :
    let κ := anchoredStream hg ⟨j.1, hAreg j.2⟩
    (∀ (χ : 𝓓(U, ℝ)), (∀ x, 0 ≤ χ x) →
      ∀ η : 𝓓(G, ℝ), tsupport (⇑χ) ⊆ interior {x | η x = 1} →
        ∀ J, isLocalizedDomainFlux (3 * gamma / 4) κ (⇑u) η J →
          Tendsto (domainCommutatorIntegral κ (⇑u) (⇑χ) (⇑η) J) atTop (𝓝 0)) →
    ∀ ψ : 𝓓(U, (EuclideanSpace ℝ (Fin d))),
      (∫ x in (U : Set (Vec d)), u x * ∑ i, fderiv ℝ (⇑ψ) x (basisVec i) i) = 0 := by
  intro κ hvanish ψ
  let θ := 3 * gamma / 4
  let s : OmegaReg d gamma := ⟨j.1, hAreg j.2⟩
  have hθ₁ : gamma / 2 < θ := by dsimp only [θ]; linarith only [hg.1]
  have hθ₂ : θ < gamma := by dsimp only [θ]; linarith only [hg.1]
  obtain ⟨χ, hχ, hψχ⟩ := domain_exists_nonneg_cutoff U ψ.hasCompactSupport.isCompact ψ.tsupport_subset
  let χG : 𝓓(G, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, χ.tsupport_subset.trans hUG⟩
  obtain ⟨η, hχη⟩ := domain_exists_supported_cutoff G χ.hasCompactSupport.isCompact χG.tsupport_subset
  obtain ⟨ζ, hηζ⟩ := domain_exists_supported_cutoff G η.hasCompactSupport.isCompact η.tsupport_subset
  have hχζ := hχη.trans ((domain_cutoff_one_support η).trans hηζ)
  obtain ⟨M, hζQ, hM⟩ := domain_smallest_centered_cube (tsupport (⇑ζ)) ζ.hasCompactSupport
  let Q := originCube d (M : ℤ)
  let W : Opens (Vec d) := ⟨openCubeSet Q, isOpen_openCubeSet Q⟩
  have he : (triadicCube d M : Set (Vec d)) = (W : Set (Vec d)) :=
    triadicCube_eq_cellpair_openCubeSet d M
  have hζW : tsupport (⇑ζ) ⊆ (W : Set (Vec d)) := he ▸ hζQ
  have hWG : W ≤ G := by
    change (W : Set (Vec d)) ⊆ (G : Set (Vec d))
    rw [← he]
    rcases hG with hG | ⟨m, hm⟩
    · rw [hG]; exact subset_univ _
    · rw [hm]; exact hM m (hm ▸ ζ.tsupport_subset)
  have hW : IsOpenBoundedConvexDomain (W : Set (Vec d)) := by
    rw [← he]
    exact Resolvent.killed_openCube_domain (0 : Vec d) ((3 : ℝ) ^ M.val)
  obtain ⟨q, indices, K, C, hq, haθ, _, hK, _, hν, hcost, hsub⟩ :=
    domain_viscous_subsequence hd hg P hAcc hAccSign A hAreg L hL j hj M (hc M) (hjc M) θ hθ₁ hθ₂
  let a := gamma + (q : ℝ)
  let ν (n : ℕ) := cellDyadicViscosity (indices n)
  have ha : 0 < a := add_pos hg.1 hq
  have ha' : a ≤ 1 / 2 := by change a < 2 * θ at haθ; linarith only [haθ, hθ₂, hg.2]
  obtain ⟨v, w, Jv, hv, hw⟩ := hsub G hG hWG f u hu
  have hC (n : ℕ) (i : Fin d) : HasSobolevNormLE (-θ)
      ((W : Set (Vec d)).indicator (fun x => (w n).grad x i)) (C * ‖f‖) := by
    obtain ⟨D, hD, hDb⟩ := (hw n).2.2.2.2.2.2
    have hh : (D i) ^ 2 ≤ ∑ j, (D j) ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (D j)) (Finset.mem_univ i)
    have hle := (le_abs_self _).trans ((Real.sqrt_sq_eq_abs _).symm.le.trans (Real.sqrt_le_sqrt hh))
    obtain ⟨a, b, ha, hb, hn⟩ := hD i
    exact ⟨a, b, ha, hb, hn.trans (hle.trans hDb)⟩
  have hν' : Tendsto (fun n => (ν n).1) atTop (𝓝 0) :=
    (tendsto_comap_iff.mp hν).mono_right nhdsWithin_le_nhds
  obtain ⟨b, hb, hdef⟩ := domain_viscous_defect_limit hg s hθ₁ hθ₂ hW hWG χG ζ hζW hχζ
    (fun n => (ν n).1) hν' (fun n => (ν n).2.le) f u v hv w Jv
    (fun n => (hw n).1) (fun n => (hw n).2.1) (fun n => (hw n).2.2.1)
    (fun n => (hw n).2.2.2.1) (fun n => (hw n).2.2.2.2.1) (C * ‖f‖) hC
  have hcut := domain_subcritical_test_cutoff hd hg P hAcc hAccSign A hAreg L hL j hj cells hc hjc
    hG f u hu θ hθ₁
  obtain ⟨J, hJ, _⟩ := (domain_flux_locality_of_subcritical hg s hθ₁ hθ₂ u hcut).2 η
  obtain ⟨b', hb', hcom⟩ := domain_commutator_tendsto_defect hd hg P hAcc hAccSign A hAreg L hL j hj
    cells hc hjc hG f u hu θ hθ₁ hθ₂ χG η ζ hχη hηζ J hJ
  have hbb : b' = b := domain_flux_pairing_value_eq hb' hb
  rw [hbb] at hcom
  let Energy (n : ℕ) := ∫ x in (G : Set (Vec d)), χ x * (ν n).1 * vecNormSq ((w n).grad x)
  have h0 := tendsto_nhds_unique hcom (hvanish χ hχ η hχη J hJ)
  have hEnergy : Tendsto Energy atTop (𝓝 0) := h0 ▸ hdef
  obtain ⟨B, hB, hbound⟩ := domain_physical_local_pairing (d := d) ha ha'
  let ψv (x : Vec d) (i : Fin d) := ψ x i
  let p (i : Fin d) : (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
  have hψc (i : Fin d) : HasCompactSupport (fun x => ψv x i) :=
    ψ.hasCompactSupport.comp_left (map_zero (p i))
  have hψs (i : Fin d) : ContDiff ℝ 1 (fun x => ψv x i) :=
    ((p i).contDiff.comp ψ.contDiff).of_le (by simp)
  let t (i : Fin d) : H1Function (openCubeSet Q) :=
    H1Function.ofContDiff (isOpen_openCubeSet Q) (hψs i) (hψc i)
  have hψv : MemVectorL2 (openCubeSet Q) ψv := MemLp.of_eval fun i => (t i).memL2
  let T := ‖toHilbertVectorL2OfVecField hψv‖
  let D := Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ∫ x in openCubeSet Q, ((t i).grad x j) ^ 2)
  let V := interior {x | χ x = 1}
  have hψW : tsupport (⇑ψ) ⊆ openCubeSet Q :=
    hψχ.trans ((domain_cutoff_one_support χ).trans (hχζ.trans ((domain_cutoff_one_support ζ).trans hζW)))
  have hevent := domain_cells_meeting_compact ψ.hasCompactSupport.isCompact isOpen_interior hψχ hψW
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hevent
  let r (m : ℕ) := cubeScaleFactor Q / (3 : ℝ) ^ (m + m₀)
  have hr (m : ℕ) : 0 < r m := by dsimp [r, cubeScaleFactor]; positivity
  have hr₀ : Tendsto r atTop (𝓝 0) :=
    (domain_cell_scale_tendsto_zero Q).comp (tendsto_add_atTop_nat m₀)
  let Pair (n : ℕ) := ∫ x in (G : Set (Vec d)), vecDot ((w n).grad x) (ψv x)
  have hP : Tendsto Pair atTop
      (𝓝 (-(∫ x in (U : Set (Vec d)), u x * ∑ i, fderiv ℝ (⇑ψ) x (basisVec i) i))) := by
    apply domain_gradient_pairing_tendsto_weak hUG ψ w u
    exact hv.congr fun n => (hw n).1.symm
  have hscale (m n : ℕ) : |Pair n| ≤ B * K *
      ((r m) ^ (-a / 2) * Real.sqrt (Energy n) + (r m) ^ (1 - a) * ‖(Jv n).1.2‖) * (T + r m * D) := by
    obtain ⟨S, hS, hSV, hcover⟩ := hm₀ (m + m₀) (Nat.le_add_left _ _)
    have hcov : ∀ᵐ x ∂volume, x ∉ (⋃ R ∈ S, openCubeSet R) → ψv x = 0 := by
      filter_upwards [hcover] with x hx hx'
      have hzero : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx' (hx h))
      funext i
      change ψ x i = 0
      rw [hzero]
      rfl
    exact hbound hg s Q (ν n) hK (hcost n) hWG (w n) (Jv n) (hw n).2.2.2.1
      (m + m₀) S hS χG hχ t (fun x hx => interior_subset (s := {x | χ x = 1}) (hSV hx)) hcov hψv
  have hh := domain_pairing_zero_of_scale_estimate (a := a) (lt_of_le_of_lt ha' (by norm_num))
    (C := B * K) (B := 2 * ‖f‖)
    (mul_nonneg hB (zero_le_one.trans hK)) (norm_nonneg _)
    (show 0 ≤ D from Real.sqrt_nonneg _)
    hr hr₀ hP hEnergy (fun n => (hw n).2.2.2.2.2.1) hscale
  exact neg_eq_zero.mp hh

end SpontaneousStochasticity.Domain
