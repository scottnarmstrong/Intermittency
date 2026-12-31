module

public import SpontaneousStochasticity.Interfaces.Closed
public import SpontaneousStochasticity.Interfaces.Domain
public import SpontaneousStochasticity.Interfaces.Oplimit
import Mathlib.Topology.MetricSpace.Thickening
import SpontaneousStochasticity.Domain.Close.FluxInterface
import SpontaneousStochasticity.Domain.Close.LocalDivergence
import SpontaneousStochasticity.Domain.Close.MollifiedBalance
import SpontaneousStochasticity.Domain.Close.MollifiedLimits
import SpontaneousStochasticity.Domain.Close.PotentialBounds
import SpontaneousStochasticity.Domain.CubeSubcritical
import SpontaneousStochasticity.Domain.CutoffL2
import SpontaneousStochasticity.Domain.FluxUniqueness
import SpontaneousStochasticity.Resolvent.Killed.Stream

/-! # The commutator limit equals the local viscous defect -/

public section

namespace SpontaneousStochasticity.Domain

open Endpoint Filter Function Homogenization Interfaces.Closed Interfaces.Domain Interfaces.Killedgraph
open Interfaces.Oplimit LineDeriv MeasureTheory Set TemperedDistribution TopologicalSpace
open scoped Distributions ENNReal SchwartzMap Topology

variable {d : ℕ}

private theorem domain_cutoff_generator_density {G : Opens (Vec d)}
    (η : 𝓓(G, ℝ)) (u f : ScalarL2 (G : Set (Vec d))) :
    ∃ g : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume), (g : (EuclideanSpace ℝ (Fin d)) → ℂ) =ᵐ[volume] fun x => Complex.ofReal
      (η (WithLp.ofLp x) * (u (WithLp.ofLp x) - f (WithLp.ofLp x))) := by
  obtain ⟨M, hM⟩ := η.hasCompactSupport.exists_bound_of_continuous η.continuous
  obtain ⟨T, _, hT⟩ := domain_cutoff_l2 G.isOpen.measurableSet (⇑η) η.continuous
    (subset_closure.trans η.tsupport_subset) (max M 0) (le_max_right ..)
    (fun x => (hM x).trans (le_max_left ..))
  let m : (EuclideanSpace ℝ (Fin d)) ≃ᵐ Vec d := (MeasurableEquiv.toLp 2 (Vec d)).symm
  have he := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae_eq_comp
    ((ae_eq_restrict_iff_indicator_ae_eq G.isOpen.measurableSet).mp (Lp.coeFn_sub u f))
  refine ⟨T (u - f), ?_⟩
  filter_upwards [hT (u - f), he] with x hx hx'
  rw [hx]
  change Complex.ofReal (η (m x) * (u - f) (m x)) = _
  change (G : Set (Vec d)).indicator (⇑(u - f)) (m x) =
    (G : Set (Vec d)).indicator (fun z => u z - f z) (m x) at hx'
  by_cases h : m x ∈ (G : Set (Vec d))
  · rw [indicator_of_mem h, indicator_of_mem h] at hx'
    rw [hx']
    rfl
  · have hη : η (m x) = 0 := image_eq_zero_of_notMem_tsupport (fun H => h (η.tsupport_subset H))
    change _ = Complex.ofReal (η (m x) * (u (m x) - f (m x)))
    simp only [hη, zero_mul]

private theorem domain_local_source_limit_value {G : Opens (Vec d)}
    (χ η : 𝓓(G, ℝ)) (hχη : tsupport (⇑χ) ⊆ interior {x | η x = 1})
    (u f : ScalarL2 (G : Set (Vec d))) :
    (∫ x : (EuclideanSpace ℝ (Fin d)), χ (WithLp.ofLp x) * (η (WithLp.ofLp x) * u (WithLp.ofLp x)) *
      (η (WithLp.ofLp x) * (u (WithLp.ofLp x) - f (WithLp.ofLp x)))) =
      ∫ x in (G : Set (Vec d)), χ x * u x * (u x - f x) := by
  let m : (EuclideanSpace ℝ (Fin d)) ≃ᵐ Vec d := (MeasurableEquiv.toLp 2 (Vec d)).symm
  let F (x : Vec d) := χ x * u x * (u x - f x)
  have he (x : (EuclideanSpace ℝ (Fin d))) : χ (m x) * (η (m x) * u (m x)) *
      (η (m x) * (u (m x) - f (m x))) = F (m x) := by
    by_cases h : m x ∈ tsupport (⇑χ)
    · have hη : η (m x) = 1 := interior_subset (s := {x | η x = 1}) (hχη h)
      simp only [hη, one_mul, F]
    · have hχ : χ (m x) = 0 := image_eq_zero_of_notMem_tsupport h
      simp only [F, hχ, zero_mul]
  have hF (x : Vec d) (hx : x ∉ (G : Set (Vec d))) : F x = 0 := by
    have hχ : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun H => hx (χ.tsupport_subset H))
    simp only [F, hχ, zero_mul]
  calc
    _ = ∫ x : (EuclideanSpace ℝ (Fin d)), F (m x) := integral_congr_ae (.of_forall he)
    _ = ∫ x : Vec d, F x :=
      (PiLp.volume_preserving_ofLp (Fin d)).integral_comp m.measurableEmbedding F
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero hF).symm

/-- The commutator limit e.domain.commutator on every compact test.
Its value is the same flux pairing and source term as in e.domain.defect. -/
theorem domain_commutator_tendsto_defect [NeZero d] (hd : 2 ≤ d) {gamma : ℝ}
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    {Acc : Set (ShellSequence d)} (hAcc : isClosedCubeEvent hd hg P Acc) (hAccSign : SignInvariant Acc)
    (A : Set (ShellSequence d)) (hAreg : A ⊆ OmegaReg d gamma) (L : A → Vec d → PathLaw d)
    (hL : IsInviscidLimitFamily P (Viscous.livePathLawFor hd hg) A hAreg L) (j : A) (hj : j.1 ∈ Acc)
    (cells : ℕ+ → Set (ShellSequence d))
    (hc : ∀ M, isCurrentsCellEvent hg M (cells M)) (hjc : ∀ M, j.1 ∈ cells M)
    {G : Opens (Vec d)} (hG : isScalarGeneratorDomainSet G)
    (f u : ScalarL2 (G : Set (Vec d))) (hu : isKilledGraphResolvent (L j) G 1 f u)
    (θ : ℝ) (hθ₁ : gamma / 2 < θ) (hθ₂ : θ < gamma)
    (χ η ζ : 𝓓(G, ℝ)) (hχη : tsupport (⇑χ) ⊆ interior {x | η x = 1})
    (hηζ : tsupport (⇑η) ⊆ interior {x | ζ x = 1})
    (J : Fin d → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (hJ : isLocalizedDomainFlux θ (anchoredStream hg ⟨j.1, hAreg j.2⟩) (⇑u) η J) :
    ∃ a : ℂ, hasDomainFluxPairing θ (anchoredStream hg ⟨j.1, hAreg j.2⟩) (⇑u) (⇑ζ)
        (fun x i => Complex.ofReal (u (WithLp.ofLp x) * fderiv ℝ (⇑χ) (WithLp.ofLp x) (basisVec i))) a ∧
      Tendsto (domainCommutatorIntegral (anchoredStream hg ⟨j.1, hAreg j.2⟩) (⇑u) (⇑χ) (⇑η) J) atTop
        (𝓝 (-(∫ x in (G : Set (Vec d)), χ x * u x * (u x - f x)) - a.re)) := by
  let s : OmegaReg d gamma := ⟨j.1, hAreg j.2⟩
  let κ := anchoredStream hg s
  have hθ : 0 < θ := by linarith only [hg.1, hθ₁]
  have hθ' : θ < 1 / 2 := by linarith only [hg.2, hθ₂]
  let k : (EuclideanSpace ℝ (Fin d)) ≃L[ℝ] Vec d := PiLp.continuousLinearEquiv 2 ℝ _
  let χE : (EuclideanSpace ℝ (Fin d)) → ℝ := χ ∘ k
  let U (x : (EuclideanSpace ℝ (Fin d))) := η (k x) * u (k x)
  let F (x : (EuclideanSpace ℝ (Fin d))) := η (k x) * (u (k x) - f (k x))
  let O : Set (EuclideanSpace ℝ (Fin d)) := k ⁻¹' interior {x | η x = 1}
  have hχS : ContDiff ℝ (⊤ : ℕ∞) χE := χ.contDiff.comp k.contDiff
  have hχc : HasCompactSupport χE := χ.hasCompactSupport.comp_homeomorph k.toHomeomorph
  have hχO : tsupport χE ⊆ O := by
    change closure (k.toHomeomorph ⁻¹' support (⇑χ)) ⊆ _
    rw [← k.toHomeomorph.preimage_closure (support (⇑χ))]
    exact preimage_mono hχη
  have hcut := domain_subcritical_test_cutoff hd hg P hAcc hAccSign A hAreg L hL j hj cells hc hjc
    hG f u hu θ hθ₁
  obtain ⟨_, w, D, hw, hD, _⟩ := hcut ζ
  obtain ⟨_, v, Dη, hv, hDη, _⟩ := hcut η
  obtain ⟨b, hb, _⟩ := domain_potential_bessel_le hθ.le v Dη hDη
  obtain ⟨p, hp, _⟩ := domain_lower_bessel_gradient (show θ ≤ 1 - θ by linarith only [hθ']) hb
  obtain ⟨g, hgF⟩ := domain_cutoff_generator_density η u f
  obtain ⟨a, ha, halim⟩ := domain_mollified_cross_tendsto hg s hθ hθ₂ χ η ζ hχη hηζ u J hJ
    w D hw hD v p hv hp
  refine ⟨a, ha, ?_⟩
  have hsrc := domain_mollified_source_tendsto hθ (hθ'.trans (by norm_num)) χE U F hχS hχc v g p hv hgF hp
  have hvsrc := domain_local_source_limit_value χ η hχη u f
  rw [show (∫ x, χE x * U x * F x) = _ from hvsrc] at hsrc
  have hlim := hsrc.neg.sub halim
  refine hlim.congr' ?_
  obtain ⟨δ, hδ, hbuf⟩ := hχc.isCompact.exists_cthickening_subset_open
    (isOpen_interior.preimage k.continuous) hχO
  have ht : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [ht.eventually_lt_const hδ] with n hn
  have hO : Metric.cthickening ((2 : ℝ)⁻¹ ^ n) (tsupport χE) ⊆ O :=
    (Metric.cthickening_mono hn.le (tsupport χE)).trans hbuf
  have hJ' (i : Fin d) : ∃ z : (Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 volume), besselPotential _ ℂ (-θ) (J i) = Lp.toTemperedDistributionCLM ℂ volume 2 z := hJ.1 i
  choose z hz using hJ'
  have hb :=
    domain_mollified_energy_balance n (κ ∘ k)
      (fun x => Resolvent.killed_anchoredStream_skew hg s (k x)) χE (dyadicSmooth n U) F
      hχS hχc (contDiff_dyadicSmooth_of_locallyIntegrable n (domain_real_density_locallyIntegrable v U hv))
      J z hz g hgF O
      (domain_localized_flux_divergence hd hg P hAcc hAccSign A hAreg L hL j hj cells hc hjc
        hG f u hu θ hθ₁ hθ₂ η ζ hηζ J hJ) hO
  have hdχ (x : (EuclideanSpace ℝ (Fin d))) (i : Fin d) : fderiv ℝ χE x (EuclideanSpace.single (𝕜 := ℝ) i 1) =
      fderiv ℝ (⇑χ) (WithLp.ofLp x) (basisVec i) := domain_fourier_cutoff_fderiv χ x i
  dsimp only at hb
  simp only [hdχ] at hb
  exact hb.symm

end SpontaneousStochasticity.Domain
