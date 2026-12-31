module

public import AZCondensed.Local.ShellB.ComparisonData
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.sigmaBar
public import AZCondensed.Maximal.FunctionB.HarmonicReplacement
public import Algsuperdiff.Section3.Provider.MultiscaleEstimate.HomogenizationInput
import AZCondensed.Local.OneCube.PartitionComparison
import AZCondensed.Maximal.Elementary2.AffineInputs
import AZCondensed.Maximal.Elementary.Maximum
import AZCondensed.Prelim.DeGiorgi.AtomPartition
import AZCondensed.Prelim.Necas3.Pairing
import AZCondensed.Prelim.Necas3.DualOsc
import AZCondensed.Homogenization.Inputs.SmallCutoff
import AZCondensed.Local.Chain.Inputs
import AZCondensed.Prelim.AffineFit.Residual
import AZCondensed.Prelim.Necas32.DescendantError
import Algsuperdiff.Section4.Provider.ExcessDecay.HarmonicReplacement
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue
import Algsuperdiff.Section5.Support.CubeCarrier
import Homogenization.Deterministic.ConstantCoefficientDirichletBesov.PublicTheorems
import AZCondensed.Local.ShellA2.NormSplit
import AZCondensed.Local.ShellA2.Perturbation
import AZCondensed.Local.ShellB2.PoissonEstimate
import AZCondensed.Local.ShellB.GradientMeasurable
import AZCondensed.LocalStability.Fresh.Weight
import AZCondensed.Maximal.FunctionB.ForcedMoments
import AZCondensed.Maximal.FunctionB.ForcedMomentAssembly
import AZCondensed.Maximal.FunctionB.AffineSolution
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The deterministic residual and its leading weighted moment for a fixed admissible scale separation. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section5.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open scoped ENNReal NNReal

namespace AZCondensed.Local

/-- Equation (7.23). The deterministic estimate for the canonical harmonic residual. -/
theorem fresh_harmonic_residual_le (d J : ℕ) [NeZero d] (hd : 2 ≤ d) (hJ : 64 ≤ J) :
    ∃ C : ℝ≥0, ∀ (M : ABKModel d) (z x : Vec d) (m i L : ℤ), L < i → i ≤ m →
      ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ (η ξ : Vec d), euclideanNorm ξ = 1 →
      let S := cube x i
      ∀ w : H1Function S,
      w.toFun =ᵐ[volume.restrict S] shellComparisonRemainder M z m (m - L).toNat ω η ξ →
      let E := homogenizationError x i (1 / 16) (coeffField M.nu L ω) (sigmaBar M L)
      let G := vectorNormalizedL2On S (harmonicCubeGrad M z m ω η)
      let K := freshShellDerivativeNorm M z L m ω
      let Z := freshComparisonError M J z x m i L hx ω η ξ
      let X := freshComparisonGradientSize M z x m i L ω η
      ENNReal.ofReal (Maximal.localHarmonicResidual x i w) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal E * ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L)) *
          ENNReal.ofReal G +
          C * (ENNReal.ofReal K * ENNReal.ofReal Z * (1 + ENNReal.ofReal Z) ^ (4 : ℕ) *
            ENNReal.ofReal X) := by
  have hpartition := forced_partition_comparison_of_inputs
        (fun z n ↦ Maximal.affine_flux_response_bound
          (⟨cube z n, Maximal.affine_cube_domain z n, (Model.cube_isDomain z n).2.2⟩ :
            Book.Ch02.Domain d))
        Maximal.affine_homogenization_error_hasSum (Necas.exists_abs_poisson_pairing_le d)
        (fun z n a ha ν σ hν hσ hsym I _ P hP hdisj hcover ↦
          (Prelim.homogenizationAtom_partition_le z n a ha ν σ hν hσ hsym I P hP hdisj hcover).1)
        homogenizationError_subcube_bounds (Necas.exists_poisson_l2_le_besov d)
  obtain ⟨C, H⟩ := fresh_harmonic_residual_le_of_inputs d J
    (fresh_comparison_perturbation_le_of_inputs hd J hJ (homogenizationError_add_skew_le_matrixLInf d hd))
    (fresh_forcing_difference_norm_split d J) hpartition hJ
  refine ⟨C, ?_⟩
  intro M z x m i L hLi him hx hS ω hω η ξ hξ S w hw E G K Z X
  let u := (Maximal.harmonicCubeSobolev M z m ω η).restrict (Model.cube_isDomain x i).1 hS
  have hu : u.toFun =ᵐ[volume.restrict S] harmonicCubeFun M z m ω η := .rfl
  obtain ⟨v, hv, htrace, hbound⟩ := H M z x m i L hLi him hx hS ω hω η ξ hξ u w hu hw
  obtain ⟨v', hv', htrace', hrep⟩ := Maximal.localHarmonicReplacement_spec x i w
  have residual (f : H1Function S) (hf : IsWeaklyHarmonicOn S f)
      (htr : HasZeroTraceDifferenceOn S w f) :
      ∃ r : H10Function S, (∀ y, r y = w y - f y) ∧
        IsZeroTraceDirichletRhsWeakSolution (identityCoeffField d) S r w.grad := by
    obtain ⟨r, hr, hgr⟩ := htr
    have hg (y : Vec d) : r.grad y = w.grad y - f.grad y := by
      rw [hgr y, add_comm, add_sub_cancel_right]
    refine ⟨r, fun y ↦ by rw [hr y, add_comm, add_sub_cancel_right], ?_⟩
    intro φ
    simp only [matVecMul_identityCoeffField]
    exact (integral_vecDot_sub_left_split w.grad_memVectorL2 f.grad_memVectorL2 hg φ).trans
      (by rw [hf φ, sub_zero])
  obtain ⟨r, hr, hsolve⟩ := residual v hv htrace
  obtain ⟨r', hr', hsolve'⟩ := residual v' hv' htrace'
  have he := hsolve'.toScalarL2_eq_of_isOpenBoundedConvexDomain
    (isOpenBoundedConvexDomain_cubeSetAt x i) (cubeSetAt_nonempty x i) hsolve
    (isEllipticFieldOn_identityCoeffField (Model.cube_isDomain x i).1.measurableSet)
  have he' : (fun y ↦ w y - Maximal.localHarmonicReplacement x i w y) =ᵐ[volume.restrict S]
      fun y ↦ w y - v y := by
    have h := congrArg (fun f : ScalarL2 S ↦ (f : Vec d → ℝ)) he
    have hae := r'.toH1Function.coeFn_toScalarL2.symm.trans
      (h.eventuallyEq.trans r.toH1Function.coeFn_toScalarL2)
    filter_upwards [hae, hrep] with y hy hy'
    change r' y = r y at hy
    rwa [hr' y, hr y, hy'] at hy
  rw [Maximal.localHarmonicResidual,
    Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.normalizedL2On_congr_ae he']
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hg : u.grad = harmonicCubeGrad M z m ω η := rfl
  simpa only [E, G, K, Z, X, hg, ENNReal.ofReal_mul hE,
    ENNReal.ofReal_mul (Real.sqrt_nonneg (M.nu / sigmaBar M L)), mul_assoc] using hbound

/-- Equation (7.25). The leading term uses the normalized error below the observation scale. -/
theorem fresh_leading_weighted_moment_le (d J : ℕ) [NeZero d] (cstar : ℝ)
    (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (hsep : Provider.MultiscaleEstimate.homogenizationStepConst d ≤ (J : ℝ) / (2 * Real.log 3))
    (hcstar : 0 < cstar) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ A : ℝ, 1 ≤ A → ∀ Cζ : ℝ≥0, 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p →
      p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
    ∀ (z₀ x : Vec d) (m₀ i L : ℤ), L < i → i ≤ m₀ →
    cube x i ⊆ cube z₀ m₀ →
    ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
    ∀ (ζ : (ℤ → ShellField d) → ℝ≥0∞), AEMeasurable ζ M.P.toMeasure →
      (∫⁻ ω, ζ ω ∂M.P.toMeasure) = 1 →
      (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂M.P.toMeasure) ≤ (Cζ : ℝ≥0∞) ^ t →
    let E := fun ω ↦ ENNReal.ofReal (homogenizationError x i (1 / 16)
      (coeffField M.nu L ω) (sigmaBar M L))
    let G := fun ω ↦ ENNReal.ofReal (vectorNormalizedL2On (cube x i)
      (harmonicCubeGrad M z₀ m₀ ω (η ω)))
    AEMeasurable (fun ω ↦ E ω * G ω) M.P.toMeasure ∧
    (∫⁻ ω, ζ ω * (E ω * G ω) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
      ENNReal.ofReal (C * Real.sqrt (t * γ) *
        ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)) *
      (∫⁻ ω, G ω ^ (4 * t) ∂M.P.toMeasure) ^ (1 / (4 * t)) := by
  obtain ⟨D, δ, hD, hδ, hδ₄, H⟩ := small_cutoff_error_moment d hd J hJ hsep hcstar
  let C₀ : ℝ := max 256 (3 * (J : ℝ))
  have hC₀ : 0 < C₀ := (by norm_num : (0 : ℝ) < 256).trans_le (le_max_left _ _)
  refine ⟨C₀, le_rfl, ?_⟩
  intro A hA Cζ hCζ
  obtain ⟨K, HK⟩ := LocalStability.exists_weighted_moment_le Cζ hCζ
  let k := (K : ℝ) + 1
  let γ₀ := min δ (min C₀⁻¹ ((4 * A)⁻¹ ^ 2))
  refine ⟨2 * k ^ 2 * D, γ₀, by dsimp [k]; positivity, by dsimp [γ₀]; positivity,
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  intro γ hγ hsmall p hp hpγ M hs hr q t hq hqt ht z x m i L hi _ hsub η hη ζ hζ hmass hmoment E G
  have hγδ := hsmall.trans (min_le_left _ _)
  have htγ := Maximal.local_four_mul_order_le hγ (hγδ.trans hδ₄)
    ((by norm_num : (1 : ℝ) ≤ 256).trans (le_max_left _ _)) hA hp (hq.trans hqt) ht hpγ
    (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hE, hEc⟩ := H γ hγ hγδ M hs x i L (4 * t) hi.le (by linarith [hq.trans hqt]) htγ
  have hG : AEMeasurable G M.P.toMeasure := by
    refine (measurable_harmonicCubeGrad_norm M z m (cube x i) hsub (hη.mk η)
      hη.measurable_mk).ennreal_ofReal.aemeasurable.congr ?_
    filter_upwards [hη.ae_eq_mk] with ω hω
    dsimp [G]
    rw [hω]
  have hE' : AEMeasurable E M.P.toMeasure := hE.ennreal_ofReal
  let μ := M.P.toMeasure
  let ν := μ.withDensity ζ
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hν := withDensity_absolutelyContinuous μ ζ
  have hfactor (Y : (ℤ → ShellField d) → ℝ≥0∞) (hY : AEMeasurable Y μ) :
      Maximal.lintegralRootMoment ν (2 * q) Y ≤ (K : ℝ≥0∞) *
        Maximal.lintegralRootMoment μ (4 * t) Y := by
    have H := HK μ hζ hY hq hqt (a := 2) (by norm_num) hmass hmoment
    unfold Maximal.lintegralRootMoment
    rw [show (∫⁻ ω, Y ω ^ (2 * q) ∂ν) = ∫⁻ ω, ζ ω * Y ω ^ (2 * q) ∂μ by
      exact lintegral_withDensity_eq_lintegral_mul₀ hζ (hY.pow_const (2 * q))]
    simpa only [show (2 : ℝ) * 2 = 4 by norm_num] using H.1.trans (H.2.1.trans H.2.2)
  refine ⟨hE'.mul hG, ?_⟩
  have heq : Maximal.lintegralRootMoment ν q (fun ω ↦ E ω * G ω) =
      (∫⁻ ω, ζ ω * (E ω * G ω) ^ q ∂μ) ^ (1 / q) :=
    congrArg (· ^ (1 / q)) (lintegral_withDensity_eq_lintegral_mul₀ hζ ((hE'.mul hG).pow_const q))
  rw [← heq]
  have hmul := Maximal.lintegralRootMoment_mul_le (hE'.mono_ac hν) (hG.mono_ac hν)
    hq₀ (by positivity : 0 < 2 * q) (by positivity : 0 < 2 * q) (by field_simp; norm_num)
  rw [← Int.cast_sub] at hEc
  have hEc' : Maximal.lintegralRootMoment μ (4 * t) E ≤ _ := hEc
  have hbound := (hfactor E hE').trans (mul_le_mul' le_rfl hEc')
  refine hmul.trans ((mul_le_mul' hbound (hfactor G hG)).trans ?_)
  have hK : (K : ℝ≥0∞) ≤ ENNReal.ofReal k := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  let a := (3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ
  calc
    _ ≤ (ENNReal.ofReal k * ENNReal.ofReal (D * Real.sqrt (4 * t * γ) * a)) *
        (ENNReal.ofReal k * Maximal.lintegralRootMoment μ (4 * t) G) :=
      mul_le_mul' (mul_le_mul' hK le_rfl) (mul_le_mul' hK le_rfl)
    _ = (ENNReal.ofReal k * ENNReal.ofReal k * ENNReal.ofReal (D * Real.sqrt (4 * t * γ) * a)) *
        Maximal.lintegralRootMoment μ (4 * t) G := by ac_rfl
    _ = _ := by
      have hk : 0 ≤ k := by dsimp [k]; positivity
      rw [← ENNReal.ofReal_mul hk, ← ENNReal.ofReal_mul (mul_nonneg hk hk)]
      congr 2
      have hfour : Real.sqrt (4 : ℝ) = 2 := by
        rw [← show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [show 4 * t * γ = 4 * (t * γ) by ring, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ)), hfour]
      dsimp [a]
      ring

end AZCondensed.Local
