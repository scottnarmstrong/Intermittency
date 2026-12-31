module

public import AZCondensed.TwoLevel.Comparison.Chain
public import AZCondensed.TwoLevel.Comparison.ResidualData
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.sigmaLE
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.NormalizedEnergy
import AZCondensed.Local.Chain.Inputs
import AZCondensed.Local.Chain.Nonlinear
import AZCondensed.Local.OneCube.PartitionComparison
import AZCondensed.Local.ShellA2.NormSplit
import AZCondensed.Local.ShellA2.Perturbation
import all AZCondensed.Local.ShellA2.Difference -- for the weighted product and gradient measurability
import all AZCondensed.Local.ShellB.Independence -- for the lower-shell sigma algebra equality
import AZCondensed.Local.ShellB2.PoissonEstimate
import AZCondensed.Local.FreshSum.Residual
import AZCondensed.Homogenization.Inputs.SmallCutoff
import AZCondensed.Maximal.Elementary.Maximum
import AZCondensed.Maximal.Elementary2.AffineInputs
import AZCondensed.Maximal.FunctionB.ForcedMomentAssembly
import AZCondensed.Prelim.DeGiorgi.AtomPartition
import AZCondensed.Prelim.LocalCube.Parameters
import AZCondensed.Prelim.Necas3.DualOsc
import AZCondensed.Prelim.Necas3.Pairing
import AZCondensed.Prelim.Necas32.DescendantError
import AZCondensed.Slopes.SecondRemainder.Expectation
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.CubeEuclideanL8

/-! The weighted local comparison for two fresh-shell remainders on a common cube. -/

public section

open MeasureTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector (continuous_vecNorm)
open scoped ENNReal NNReal

namespace AZCondensed.Local

private theorem difference_correction_eq_residual {d : ℕ} [NeZero d] (x : Vec d) (i : ℤ)
    (u : H1Function (cube x i)) :
    (3 : ℝ) ^ (-i) * normalizedL2On (cube x i) (TwoLevel.cubeHarmonicCorrection x i u) =
      Maximal.localHarmonicResidual x i u := by
  have hg : (DirichletMap.memVectorL2_coeff_mul (Maximal.cube_isUniformlyElliptic_identity x i)
      u.grad_memVectorL2).toLp (fun y ↦ matVecMul (1 : Mat d) (u.grad y)) =
      u.grad_memVectorL2.toLp u.grad :=
    MemLp.toLp_congr _ _ (ae_of_all _ fun y ↦ Matrix.one_mulVec (u.grad y))
  unfold Maximal.localHarmonicResidual Maximal.localHarmonicReplacement
  rw [hg]
  change _ = (3 : ℝ) ^ (-i) * normalizedL2On (cube x i)
    (fun y ↦ u y - (u y + TwoLevel.cubeHarmonicCorrection x i u y))
  rw [show (fun y ↦ u y - (u y + TwoLevel.cubeHarmonicCorrection x i u y)) =
    (fun y ↦ -TwoLevel.cubeHarmonicCorrection x i u y) from funext fun y ↦ by ring,
    normalizedL2On_neg]

/-- Lemma 7.1 (difference defect). Subtract the equations on the common cube before estimating the
residual. -/
private theorem difference_defect_le (d J : ℕ) [NeZero d] (hd : 2 ≤ d) (hJ : 64 ≤ J) :
    ∃ C : ℝ≥0, ∀ (M : ABKModel d) (x : Vec d) (i L : ℤ), L < i →
      ∀ (z : Fin 2 → Vec d) (m : Fin 2 → ℤ), (∀ a, i ≤ m a) →
      ∀ hx : ∀ a, x ∈ cube (z a) (m a - 2),
      ∀ hsub : ∀ a, cube x i ⊆ cube (z a) (m a),
      ∀ (ω : ℤ → ShellField d), Cutoff.LowerTailGood ω →
      ∀ (η : Fin 2 → Vec d) (ξ : Vec d), euclideanNorm ξ = 1 →
      let S := cube x i
      let w := fun a ↦ (TwoLevel.freshComparisonH1 M (z a) (m a) L ω (η a) ξ).restrict
        (Model.cube_isDomain x i).1 (hsub a)
      let E := homogenizationError x i (1 / 16) (coeffField M.nu L ω) (sigmaBar M L)
      let G := harmonicCubeGrad M (z 0) (m 0) ω (η 0) -
        harmonicCubeGrad M (z 1) (m 1) ω (η 1)
      let F := fun a ↦ ENNReal.ofReal (freshShellDerivativeNorm M (z a) L (m a) ω) *
        ENNReal.ofReal (freshComparisonError M J (z a) x (m a) i L (hx a) ω (η a) ξ) *
        (1 + ENNReal.ofReal (freshComparisonError M J (z a) x (m a) i L (hx a) ω (η a) ξ)) ^ (4 : ℕ) *
        ENNReal.ofReal (freshComparisonGradientSize M (z a) x (m a) i L ω (η a))
      ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On S
        (TwoLevel.cubeHarmonicCorrection x i (w 0 - w 1))) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L)) *
          (ENNReal.ofReal E * ENNReal.ofReal (vectorNormalizedL2On S G)) + C * (F 0 + F 1) := by
  have hpartition := forced_partition_comparison_of_inputs
    (fun z n ↦ Maximal.affine_flux_response_bound
      (⟨cube z n, Maximal.affine_cube_domain z n, (Model.cube_isDomain z n).2.2⟩ :
        Book.Ch02.Domain d))
    Maximal.affine_homogenization_error_hasSum (Necas.exists_abs_poisson_pairing_le d)
    (fun z n a ha ν σ hν hσ hsym I _ P hP hdisj hcover ↦
      (Prelim.homogenizationAtom_partition_le z n a ha ν σ hν hσ hsym I P hP hdisj hcover).1)
    homogenizationError_subcube_bounds (Necas.exists_poisson_l2_le_besov d)
  obtain ⟨C, H⟩ := fresh_difference_harmonic_residual_le_of_inputs d J
    (fresh_comparison_perturbation_le_of_inputs hd J hJ (homogenizationError_add_skew_le_matrixLInf d hd))
    (fresh_forcing_difference_norm_split d J) hpartition hJ
  refine ⟨C, ?_⟩
  intro M x i L hLi z m hm hx hsub ω hω η ξ hξ S w E G F
  let u := fun a ↦ (Maximal.harmonicCubeSobolev M (z a) (m a) ω (η a)).restrict
    (Model.cube_isDomain x i).1 (hsub a)
  have hu (a : Fin 2) : (u a).toFun =ᵐ[volume.restrict S] harmonicCubeFun M (z a) (m a) ω (η a) := .rfl
  have hw (a : Fin 2) : (w a).toFun =ᵐ[volume.restrict S]
      shellComparisonRemainder M (z a) (m a) (m a - L).toNat ω (η a) ξ := by
    change (TwoLevel.freshComparisonH1 M (z a) (m a) L ω (η a) ξ).toFun =ᵐ[volume.restrict S] _
    rw [TwoLevel.freshComparisonH1_toFun]
    rfl
  obtain ⟨v, hv, htrace, hbound⟩ := H M x i L hLi z m hm hx hsub ω hω η ξ hξ u w hu hw
  have heq := (difference_correction_eq_residual x i (w 0 - w 1)).trans
    (freshSum_residual_eq x i hv htrace)
  have hg : (u 0 - u 1).grad = G := H1Function.sub_grad _ _
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  change _ ≤ (C : ℝ≥0∞) * ENNReal.ofReal
    (E * Real.sqrt (M.nu / sigmaBar M L) * vectorNormalizedL2On S (u 0 - u 1).grad) +
    C * (F 0 + F 1) at hbound
  rw [hg, ENNReal.ofReal_mul (mul_nonneg hE (Real.sqrt_nonneg _)),
    ENNReal.ofReal_mul hE] at hbound
  calc
    _ = _ := congrArg ENNReal.ofReal heq
    _ ≤ _ := hbound
    _ = _ := by ac_rfl

/-- Lemma 7.1 (difference). The weighted comparison holds for every scale separation above a
dimensional threshold. -/
theorem local_shell_difference (d : ℕ) (hd : 2 ≤ d) :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ (A Cη Cζ : ℝ), 1 ≤ A → 1 ≤ Cη → 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (L : ℤ) (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
    let μ := M.P.toMeasure.completion
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) →
      Measurable[sigmaLE M L] ζ → (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ t) →
    ∀ (x : Vec d) (i : ℤ) (z : Fin 2 → Vec d) (m : Fin 2 → ℤ),
      3 * (J : ℝ) * blockLength γ ≤ γ ^ (-(1 / 2 : ℝ)) →
      (∀ a, 1 ≤ m a - L ∧ m a - L ≤ 3 * (J : ℤ) * blockLength γ) →
      (∀ a, L < i ∧ i ≤ m a ∧ x ∈ cube (z a) (m a - 2)) →
    ∀ (hsub : ∀ a, cube x i ⊆ cube (z a) (m a)),
    ∀ (η : Fin 2 → (ℤ → ShellField d) → Vec d), (∀ a, AEMeasurable (η a) M.P.toMeasure) →
    ∀ ξ : Vec d, vecNorm ξ = 1 →
    (∀ a, eLpNorm (fun ω ↦ vecNorm (η a ω - ξ)) (ENNReal.ofReal (32 * t)) M.P.toMeasure ≤
      ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ))) →
    haveI := neZero_of_model M
    let hU : IsOpen (cube x i) := (Model.cube_isDomain x i).1
    let w := fun a ω ↦ (AZCondensed.TwoLevel.freshComparisonH1 M (z a) (m a) L ω (η a ω) ξ).restrict hU (hsub a)
    let R := fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On (cube x i)
      (AZCondensed.TwoLevel.cubeHarmonicCorrection x i (w 0 ω - w 1 ω)))
    let G := fun ω ↦ harmonicCubeGrad M (z 0) (m 0) ω (η 0 ω) -
      harmonicCubeGrad M (z 1) (m 1) ω (η 1 ω)
    (∫⁻ ω, ENNReal.ofReal (ζ ω) * R ω ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (C * Real.sqrt (t * γ) * ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / J) + Real.sqrt γ)) *
        (ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L)) *
          (∫⁻ ω, (ENNReal.ofReal (vectorNormalizedL2On (cube x i) (G ω))) ^ (4 * t)
            ∂M.P.toMeasure) ^ (1 / (4 * t))) +
      ENNReal.ofReal (C * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q)) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨J₀, hJ₀, hsep, _⟩ := Prelim.exists_homogenization_scale_separation d
  refine ⟨J₀, hJ₀, ?_⟩
  intro J hJ cstar hcstar
  have hJ' := hJ₀.trans hJ
  have hsep' : Provider.MultiscaleEstimate.homogenizationStepConst d ≤
      (J : ℝ) / (2 * Real.log 3) := by
    exact hsep.trans (div_le_div_of_nonneg_right (by exact_mod_cast hJ) (by positivity))
  obtain ⟨B, HB⟩ := difference_defect_le d J hd hJ'
  obtain ⟨D, δ, hD, hδ, hδ₄, HE⟩ := small_cutoff_error_moment d hd J hJ' hsep' hcstar.1
  obtain ⟨C₀, hC₀, HF⟩ := fresh_nonlinear_weighted_moment_le d J cstar hd hJ' hcstar
  refine ⟨C₀, hC₀, ?_⟩
  intro A Cη Cζ hA hCη hCζ
  let cζ : ℝ≥0 := ⟨Cζ, zero_le_one.trans hCζ⟩
  have hcζ : 1 ≤ cζ := hCζ
  obtain ⟨N, δF, hN, hδF, hδF', HF⟩ := HF A Cη hA (zero_le_one.trans hCη) cζ hcζ
  obtain ⟨W, HW⟩ := fresh_difference_weighted_product cζ hcζ
  let D' := 2 * ((W : ℝ) + 1) * D
  let C := ((B : ℝ) + 1) * (1 + D' + 2 * N)
  have hD' : 0 ≤ D' := by dsimp [D']; positivity
  have hB₀ : 0 ≤ (B : ℝ) := NNReal.coe_nonneg _
  have hBadd : 1 ≤ (B : ℝ) + 1 := le_add_of_nonneg_left hB₀
  have hC : 1 ≤ C := by
    dsimp [C]
    exact one_le_mul_of_one_le_of_one_le hBadd
      (by linarith only [hD', hN])
  have hB₁ : (B : ℝ) * D' ≤ C := by
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (by linarith only [hN]) hD' (by positivity)
  have hB₂ : (B : ℝ) * (2 * N) ≤ C := by
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) (by linarith only [hD']) (by positivity) (by positivity)
  let γ₀ := min δF (min δ ((4 * A)⁻¹ ^ 2))
  refine ⟨C, γ₀, hC, by dsimp [γ₀]; positivity, (min_le_left _ _).trans hδF', ?_⟩
  intro γ hγ hsmall p hp hpγ M hs hr L q t hq hqt ht μ ζ _ hζ hmass hmoment
    x i z m hshort hgap hadm hsub η hη ξ hξ hslope hU w R G
  let P := M.P.toMeasure
  let Z := fun ω ↦ ENNReal.ofReal (ζ ω)
  let ν := P.withDensity Z
  let E := fun ω ↦ ENNReal.ofReal (homogenizationError x i (1 / 16)
    (coeffField M.nu L ω) (sigmaBar M L))
  let Y := fun ω ↦ ENNReal.ofReal (vectorNormalizedL2On (cube x i) (G ω))
  let L₀ := ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L))
  let e := Real.sqrt (t * γ) * ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / J) + Real.sqrt γ)
  let a := (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q)
  let F := fun k ω ↦ ENNReal.ofReal (freshShellDerivativeNorm M (z k) L (m k) ω) *
    ENNReal.ofReal (freshComparisonError M J (z k) x (m k) i L (hadm k).2.2 ω (η k ω) ξ) *
    (1 + ENNReal.ofReal (freshComparisonError M J (z k) x (m k) i L (hadm k).2.2 ω (η k ω) ξ)) ^ (4 : ℕ) *
    ENNReal.ofReal (freshComparisonGradientSize M (z k) x (m k) i L ω (η k ω))
  have hq₀ := zero_lt_one.trans_le hq
  have ht₁ := hq.trans hqt
  have hLi := (hadm 0).1
  have hγδ := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hC₀₁ : 1 ≤ C₀ := (by norm_num : (1 : ℝ) ≤ 256).trans ((le_max_left _ _).trans hC₀)
  have horder := Maximal.local_four_mul_order_le hγ (hγδ.trans hδ₄) hC₀₁ hA hp ht₁ ht hpγ
    (hsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hZm : Measurable[lowerShellSigma P L] Z := by
    change Measurable[lowerShellSigma M.P.toMeasure L] Z
    rw [shellB_lowerShellSigma_eq M L]
    exact ENNReal.measurable_ofReal.comp hζ
  have hZ := aemeasurable_lowerShell_weight M L hZm
  have hZmass : (∫⁻ ω, Z ω ∂P) = 1 :=
    (Slopes.remainder_lintegral_completion_eq P Z).symm.trans hmass
  have hZmoment : (∫⁻ ω, Z ω ^ (2 : ℝ) ∂P) ≤ (cζ : ℝ≥0∞) ^ t := by
    rw [← Slopes.remainder_lintegral_completion_eq P (fun ω ↦ Z ω ^ (2 : ℝ))]
    have hc : (cζ : ℝ≥0∞) = ENNReal.ofReal Cζ := ENNReal.ofReal_coe_nnreal.symm
    have hpower : ENNReal.ofReal (Cζ ^ t) = (cζ : ℝ≥0∞) ^ t := by
      rw [hc]
      exact (ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans hCζ) (zero_le_one.trans ht₁)).symm
    simpa only [hpower, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast] using hmoment
  have hnorm (v : Vec d) : vecNorm v = euclideanNorm v := by
    rw [euclideanNorm, ← Book.Ch02.vecNorm_sq_eq_vecNormSq, Real.sqrt_sq (Book.Ch02.vecNorm_nonneg v)]
  have hslope' (k : Fin 2) :
      eLpNorm' (fun ω ↦ ENNReal.ofReal (euclideanNorm (η k ω - ξ))) (32 * t) P ≤
        ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) := by
    have hm : AEMeasurable (fun ω ↦ vecNorm (η k ω - ξ)) P :=
      continuous_vecNorm.measurable.comp_aemeasurable ((hη k).sub aemeasurable_const)
    have hnormE (v : Vec d) : ‖vecNorm v‖ₑ = ENNReal.ofReal (euclideanNorm v) := by
      rw [← hnorm v, Real.enorm_of_nonneg (Book.Ch02.vecNorm_nonneg v)]
    have h := hslope k
    rw [eLpNorm_eq_eLpNorm' (by positivity : ENNReal.ofReal (32 * t) ≠ 0)
      ENNReal.ofReal_ne_top hm.aestronglyMeasurable, ENNReal.toReal_ofReal (by positivity),
      eLpNorm'_eq_lintegral_enorm] at h
    simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, hnormE] using h
  have hFn (k : Fin 2) := HF γ hγ (hsmall.trans (min_le_left _ _)) p hp hpγ
    M hs hr q t hq hqt ht (z k) x (m k) i L (hgap k).1 (hgap k).2
    (by push_cast; simpa only [neg_div] using hshort) (hadm k).1 (hadm k).2.1 (hadm k).2.2 (hsub k)
    (η k) (hη k) ξ ((hnorm ξ).symm.trans hξ) (hslope' k) Z hZm hZmass hZmoment
  obtain ⟨hEm, hEb⟩ := HE γ hγ hγδ M hs x i L (4 * t) hLi.le (by linarith only [ht₁]) horder
  have hE : AEMeasurable E P := hEm.ennreal_ofReal
  have hY : AEMeasurable Y P := by
    let U := fun k ω ↦ (Maximal.harmonicCubeSobolev M (z k) (m k) ω (η k ω)).restrict
      (Model.cube_isDomain x i).1 (hsub k)
    have hG (ω : ℤ → ShellField d) : (U 0 ω - U 1 ω).grad = G ω := H1Function.sub_grad _ _
    have hm : AEMeasurable (fun ω ↦ ENNReal.ofReal
        (vectorNormalizedL2On (cube x i) (U 0 ω - U 1 ω).grad)) P :=
      fresh_difference_grad_measurable M x i z m hsub η hη
    simpa only [hG] using hm
  have hν := withDensity_absolutelyContinuous P Z
  have hcoarse : eLpNorm' (E * Y) q ν ≤
      ENNReal.ofReal (D' * e) * Maximal.lintegralRootMoment P (4 * t) Y := by
    simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hZ ((hE.mul hY).pow_const q)]
    have hb := HW P hZ hE hY hq hqt hZmass hZmoment
    have hW : (W : ℝ≥0∞) ≤ ENNReal.ofReal ((W : ℝ) + 1) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
    refine hb.trans ((mul_le_mul' (mul_le_mul' hW hEb) le_rfl).trans_eq ?_)
    rw [← Int.cast_sub, show 4 * t * γ = 4 * (t * γ) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt (4 : ℝ) = 2 by rw [← show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_sq (by norm_num)],
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    dsimp [D', e]
    ring
  let f₁ := fun ω ↦ ((B : ℝ≥0∞) * L₀) * (E * Y) ω
  let f₂ := fun ω ↦ (B : ℝ≥0∞) * (F 0 + F 1) ω
  have hf₁ := (hE.mul hY).const_mul ((B : ℝ≥0∞) * L₀)
  have hF (k : Fin 2) : AEMeasurable (F k) P := (hFn k).1
  have hf₂ := ((hF 0).add (hF 1)).const_mul (B : ℝ≥0∞)
  have hpoint : ∀ᵐ ω ∂P, R ω ≤ f₁ ω + f₂ ω := by
    filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
    exact HB M x i L hLi z m (fun k ↦ (hadm k).2.1) (fun k ↦ (hadm k).2.2) hsub
      ω hω (fun k ↦ η k ω) ξ ((hnorm ξ).symm.trans hξ)
  have ha : 0 ≤ a := by
    have hh : 0 ≤ (blockLength γ : ℝ) := by
      exact_mod_cast (Int.ceil_nonneg (by positivity : 0 ≤ (3 / 4 : ℝ) * |Real.logb 3 γ|))
    dsimp only [a]
    positivity
  have hsum : eLpNorm' (F 0 + F 1) q ν ≤ ENNReal.ofReal (2 * (N * a)) := by
    have H : eLpNorm' (F 0 + F 1) q ν ≤ eLpNorm' (F 0) q ν + eLpNorm' (F 1) q ν := by
      simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self] using
        ENNReal.lintegral_Lp_add_le ((hF 0).mono_ac hν) ((hF 1).mono_ac hν) hq
    have hF' (k : Fin 2) : eLpNorm' (F k) q ν ≤ ENNReal.ofReal (N * a) := by
      have h := (hFn k).2
      have hn : N * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q) = N * a := by
        dsimp only [a]
        ring
      rw [hn] at h
      exact h
    refine H.trans ((add_le_add (hF' 0) (hF' 1)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
  rw [show C * Real.sqrt (t * γ) * ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / J) + Real.sqrt γ) =
    C * e by dsimp only [e]; ring,
    show C * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q) = C * a by dsimp only [a]; ring]
  change (∫⁻ ω, Z ω * R ω ^ q ∂μ) ^ (1 / q) ≤
    ENNReal.ofReal (C * e) * (L₀ * Maximal.lintegralRootMoment P (4 * t) Y) + ENNReal.ofReal (C * a)
  rw [Slopes.remainder_lintegral_completion_eq P (fun ω ↦ Z ω * R ω ^ q)]
  have hmain : (∫⁻ ω, Z ω * R ω ^ q ∂P) ^ (1 / q) ≤ eLpNorm' f₁ q ν + eLpNorm' f₂ q ν := by
    refine le_trans ?_ (show eLpNorm' (f₁ + f₂) q ν ≤ _ from by
      simpa only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self] using
        ENNReal.lintegral_Lp_add_le (hf₁.mono_ac hν) (hf₂.mono_ac hν) hq)
    simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
    rw [lintegral_withDensity_eq_lintegral_mul₀ hZ ((hf₁.add hf₂).pow_const q)]
    exact ENNReal.rpow_le_rpow
      (lintegral_mono_ae (hpoint.mono fun _ h ↦ mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h hq₀.le)))
      (by positivity)
  refine hmain.trans (add_le_add ?_ ?_)
  · change eLpNorm' (fun ω ↦ ((B : ℝ≥0∞) * L₀) * (E * Y) ω) q ν ≤ _
    rw [eLpNorm'_ennreal_const_mul ((hE.mul hY).mono_ac hν) _ hq₀]
    refine (mul_le_mul' le_rfl hcoarse).trans ?_
    have hb : (B : ℝ≥0∞) * ENNReal.ofReal (D' * e) ≤ ENNReal.ofReal (C * e) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB₁ (by dsimp [e]; positivity))
    calc
      _ = ((B : ℝ≥0∞) * ENNReal.ofReal (D' * e)) *
          (L₀ * Maximal.lintegralRootMoment P (4 * t) Y) := by ac_rfl
      _ ≤ _ := mul_le_mul' hb le_rfl
  · change eLpNorm' (fun ω ↦ (B : ℝ≥0∞) * (F 0 + F 1) ω) q ν ≤ _
    rw [eLpNorm'_ennreal_const_mul (((hF 0).add (hF 1)).mono_ac hν) _ hq₀]
    refine (mul_le_mul' le_rfl hsum).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      calc
        _ = ((B : ℝ) * (2 * N)) * a := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hB₂ ha)

end AZCondensed.Local
