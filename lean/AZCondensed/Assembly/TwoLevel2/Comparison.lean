module

public import AZCondensed.TwoLevel.Comparison.Assembly

import AZCondensed.Assembly.TwoLevel.Comparison
import AZCondensed.Frozen.homogenization_inputs
import AZCondensed.Local.Chain.Comparison
import AZCondensed.Local.Chain.Energy
import AZCondensed.Local.FreshSum.Oscillation
import all AZCondensed.Local.FreshSum.Residual -- for fresh gradient measurability
import AZCondensed.Local.ShellB.ChainMoments
import AZCondensed.Local.ShellB.GradientMeasurable
import AZCondensed.Maximal.FunctionB.HarmonicCorrection
import AZCondensed.Maximal.ForcedEnergy2.Assembly
import AZCondensed.Prelim.LocalCube.Parameters

/-! The two-level assembly with the uniform fresh-shell sum and forced energy estimate. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02 DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.Section5.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed.Assembly

private theorem comparison_hilbertGradient_aestronglyMeasurable {d : ℕ} [NeZero d]
    (M : ABKModel d) (z x : Vec d) (m i L : ℤ)
    (hsub : cube x i ⊆ cube z m) (η : (ℤ → ShellField d) → Vec d)
    (hη : AEMeasurable η M.P.toMeasure) (ξ : Vec d) :
    AEStronglyMeasurable (fun ω ↦ ((TwoLevel.freshComparisonH1 M z m L ω (η ω) ξ).restrict
      (Model.cube_isDomain x i).1 hsub).gradToHilbertVectorL2) M.P.toMeasure := by
  let W := cube z m
  let S := cube x i
  let hW : IsOpen W ∧ Bornology.IsBounded W :=
    ⟨(Model.cube_isDomain z m).1, (Model.cube_isDomain z m).2.1⟩
  let U (ρ : (ℤ → ShellField d) → Vec d) (ω : ℤ → ShellField d) :=
    solutionZeroTrace W hW (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω hW.2) (ρ ω) 0
  let X ω := ZeroTraceSobolev.gradient (U η ω)
  let Y ω := ZeroTraceSobolev.gradient (freshSolutionZeroTrace M z m (m - L).toNat ω ξ)
  have hX : AEStronglyMeasurable X M.P.toMeasure := by
    refine (ZeroTraceSobolev.gradient.continuous.comp_stronglyMeasurable
      (Local.stronglyMeasurable_cutoffCorrection hW M m (hη.mk η)
        hη.measurable_mk)).aestronglyMeasurable.congr ?_
    filter_upwards [hη.ae_eq_mk] with ω hω
    dsimp [X, U]
    rw [hω]
  have hY : StronglyMeasurable Y :=
    Local.freshSum_fresh_gradient_measurable M z m (m - L).toNat ξ
  have hle : volumeMeasureOn S ≤ (1 : ℝ≥0∞) • volumeMeasureOn W := by
    rw [one_smul]
    exact Measure.restrict_mono_set _ hsub
  let R : HilbertVectorL2 W →L[ℝ] HilbertVectorL2 S := Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle
  refine (R.continuous.comp_aestronglyMeasurable (hX.sub hY.aestronglyMeasurable)).congr ?_
  refine ae_of_all _ fun ω ↦ Eq.symm (Lp.ext ?_)
  let w := (TwoLevel.freshComparisonH1 M z m L ω (η ω) ξ).restrict (Model.cube_isDomain x i).1 hsub
  change w.gradToHilbertVectorL2 =ᵐ[volumeMeasureOn S] R (X ω - Y ω)
  have hrestrict := ae_mono (Measure.restrict_mono_set volume hsub)
  filter_upwards [w.coeFn_gradToHilbertVectorL2,
    (coeFn_hilbertVectorL2ToVectorL2 (X ω)).filter_mono hrestrict,
    (coeFn_hilbertVectorL2ToVectorL2 (Y ω)).filter_mono hrestrict,
    (Lp.coeFn_sub (X ω) (Y ω)).filter_mono hrestrict,
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hle (X ω - Y ω)] with y hw hx hy hxy hr
  rw [hw, hr, hxy, Pi.sub_apply]
  have hwGrad : w.grad y = hilbertVectorL2ToVectorL2 (X ω) y -
      hilbertVectorL2ToVectorL2 (Y ω) y := by
    change (TwoLevel.freshComparisonH1 M z m L ω (η ω) ξ).grad y = _
    rw [TwoLevel.freshComparisonH1, H1Function.sub_grad]
    rfl
  rw [hilbertifyVecField, hwGrad, ← HilbertVec.ofVecL_apply, hx, hy, map_sub]
  simp only [HilbertVec.ofVecL_apply, HilbertVec.ofVec_toVec]

private theorem comparison_correction_aemeasurable {d : ℕ} (M : ABKModel d)
    (x : Vec d) (i L : ℤ) (z : Fin 2 → Vec d) (m : Fin 2 → ℤ)
    (hsub : ∀ a, cube x i ⊆ cube (z a) (m a))
    (η : Fin 2 → (ℤ → ShellField d) → Vec d) (hη : ∀ a, AEMeasurable (η a) M.P.toMeasure)
    (ξ : Vec d) :
    haveI := neZero_of_model M
    let w := fun a ω ↦ (TwoLevel.freshComparisonH1 M (z a) (m a) L ω (η a ω) ξ).restrict
      (Model.cube_isDomain x i).1 (hsub a)
    AEMeasurable (fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On (cube x i)
      (TwoLevel.cubeHarmonicCorrection x i (w 0 ω - w 1 ω)))) M.P.toMeasure.completion := by
  let := neZero_of_model M
  intro w
  let S := cube x i
  have hgrad (a : Fin 2) :=
    comparison_hilbertGradient_aestronglyMeasurable M (z a) x (m a) i L (hsub a) (η a) (hη a) ξ
  have hsubGrad (ω : ℤ → ShellField d) :
      (w 0 ω - w 1 ω).gradToHilbertVectorL2 =
        (w 0 ω).gradToHilbertVectorL2 - (w 1 ω).gradToHilbertVectorL2 := by
    apply Lp.ext
    filter_upwards [(w 0 ω - w 1 ω).coeFn_gradToHilbertVectorL2, (w 0 ω).coeFn_gradToHilbertVectorL2,
      (w 1 ω).coeFn_gradToHilbertVectorL2,
      Lp.coeFn_sub (w 0 ω).gradToHilbertVectorL2 (w 1 ω).gradToHilbertVectorL2] with y h h₀ h₁ hsub
    rw [h, hsub, Pi.sub_apply, h₀, h₁]
    simp only [hilbertifyVecField, H1Function.sub_grad, ← HilbertVec.ofVecL_apply]
    exact (HilbertVec.ofVecL d).map_sub _ _
  have heq (u : H1Function S) :
      (3 : ℝ) ^ (-i) * normalizedL2On S (TwoLevel.cubeHarmonicCorrection x i u) =
        Maximal.localHarmonicResidual x i u := by
    have hg : (DirichletMap.memVectorL2_coeff_mul (Maximal.cube_isUniformlyElliptic_identity x i)
        u.grad_memVectorL2).toLp (fun y ↦ matVecMul (1 : Mat d) (u.grad y)) =
        u.grad_memVectorL2.toLp u.grad :=
      MemLp.toLp_congr _ _ (ae_of_all _ fun y ↦ Matrix.one_mulVec (u.grad y))
    unfold Maximal.localHarmonicResidual Maximal.localHarmonicReplacement
    rw [hg]
    change _ = (3 : ℝ) ^ (-i) * normalizedL2On S
      (fun y ↦ u y - (u y + TwoLevel.cubeHarmonicCorrection x i u y))
    rw [show (fun y ↦ u y - (u y + TwoLevel.cubeHarmonicCorrection x i u y)) =
      (fun y ↦ -TwoLevel.cubeHarmonicCorrection x i u y) from funext fun y ↦ by ring,
      normalizedL2On_neg]
  have hm : AEMeasurable (fun ω ↦ (3 : ℝ) ^ (-i) *
      ‖Maximal.harmonicCorrectionL2 x i
        ((w 0 ω).gradToHilbertVectorL2 - (w 1 ω).gradToHilbertVectorL2)‖ /
      Real.sqrt (volume S).toReal) M.P.toMeasure :=
    (((Maximal.harmonicCorrectionL2 x i).continuous.comp_aestronglyMeasurable
      ((hgrad 0).sub (hgrad 1))).norm.aemeasurable.const_mul _).div_const _
  have hR_eq (ω : ℤ → ShellField d) :
      (3 : ℝ) ^ (-i) * normalizedL2On S (TwoLevel.cubeHarmonicCorrection x i (w 0 ω - w 1 ω)) =
        (3 : ℝ) ^ (-i) * ‖Maximal.harmonicCorrectionL2 x i
          ((w 0 ω).gradToHilbertVectorL2 - (w 1 ω).gradToHilbertVectorL2)‖ /
        Real.sqrt (volume S).toReal := by
    let u : H1Function (cube x i) := w 0 ω - w 1 ω
    exact (heq u).trans ((Maximal.localHarmonicResidual_eq_norm_correction x i u).trans
      (congrArg (fun g ↦ (3 : ℝ) ^ (-i) * ‖Maximal.harmonicCorrectionL2 x i g‖ /
        Real.sqrt (volume S).toReal) (hsubGrad ω)))
  have hR : AEMeasurable (fun ω : ℤ → ShellField d ↦ ENNReal.ofReal ((3 : ℝ) ^ (-i) *
      normalizedL2On S (TwoLevel.cubeHarmonicCorrection x i (w 0 ω - w 1 ω)))) M.P.toMeasure := by
    exact hm.ennreal_ofReal.congr (ae_of_all _ fun ω ↦ congrArg ENNReal.ofReal (hR_eq ω).symm)
  exact hR.comp_quasiMeasurePreserving
    (Local.measurePreserving_shellB_completion M.P.toMeasure).quasiMeasurePreserving

/-- Proposition 7.3 from the local comparison estimate for a difference. -/
theorem two_level_round_two_of_inputs (d : ℕ) (hd : 2 ≤ d)
    (local_shell_difference : ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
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
      ENNReal.ofReal (C * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q))) :
    ∃ J₀ : ℕ, 64 ≤ J₀ ∧ ∀ J : ℕ, J₀ ≤ J →
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ Cζ : ℝ, 1 ≤ Cζ →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n m L₁ c : ℤ, n + 2 ≤ c → blockLength γ ≤ m - L₁ →
      (J : ℤ) * blockLength γ ≤ L₁ - c → m - c ≤ 3 * (J : ℤ) * blockLength γ →
    ∀ k ∈ cellIndex d (L₁ - 2) (m - 2), ∀ k' ∈ cellIndex d (c - 2) (L₁ - 2),
    let z : Vec d := (3 : ℝ) ^ (L₁ - 2) • fun i ↦ (k i : ℝ)
    let z' : Vec d := z + (3 : ℝ) ^ (c - 2) • fun i ↦ (k' i : ℝ)
    let μ := M.P.toMeasure.completion
    let D := fun ω : ℤ → ShellField d ↦
      twoLevelSigma M m L₁ c z z' ω - twoLevelSigmaLin M m L₁ c z z' ω
    AEMeasurable D M.P.toMeasure ∧
    ∀ ζ : (ℤ → ShellField d) → ℝ, (∀ᵐ ω ∂μ, 0 ≤ ζ ω) → Measurable[sigmaLE M c] ζ →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) ∂μ) = 1 →
      (∫⁻ ω, (ENNReal.ofReal (ζ ω)) ^ (2 : ℕ) ∂μ) ≤ ENNReal.ofReal (Cζ ^ (4 * p)) →
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
      (∫⁻ ω, ENNReal.ofReal (ζ ω) *
        (ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (D ω))) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (C * γ * (p + (blockLength γ : ℝ) ^ 4 * Real.sqrt (p * q))) := by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨Jmin, hJmin, hsep, _⟩ := Prelim.exists_homogenization_scale_separation d
  obtain ⟨Jdiff, _, hdiff⟩ := local_shell_difference
  let J₀ := max Jmin Jdiff
  have hJ₀ : 64 ≤ J₀ := hJmin.trans (le_max_left _ _)
  refine two_level_of_inputs d J₀ AZCondensed.homogenization_inputs ?_ hd hJ₀
    (Maximal.forced_energy d hd J₀ hJ₀) ?_
  · intro J hJ cstar hcstar
    have hJ' : 64 ≤ J := hJ₀.trans hJ
    have hsep' : Provider.MultiscaleEstimate.homogenizationStepConst d ≤
        (J : ℝ) / (2 * Real.log 3) := by
      refine hsep.trans (div_le_div_of_nonneg_right ?_ (by positivity))
      exact_mod_cast (le_max_left Jmin Jdiff).trans hJ
    exact Local.weighted_fresh_oscillation_completion_le_of_inputs d J cstar
      (Local.e_local_fresh_comparison d J cstar hd hJ' hsep' hcstar)
      (Local.e_local_energy_osc d J cstar hd hJ' hcstar) hd hcstar hJ'
  · intro J hJ cstar hcstar
    obtain ⟨C₀, hC₀, H⟩ := hdiff J ((le_max_right _ _).trans hJ) cstar hcstar
    refine ⟨C₀, hC₀, fun A Cη Cζ hA hCη hCζ ↦ ?_⟩
    obtain ⟨C, γ₀, hC, hγ₀, hsmall, H⟩ := H A Cη Cζ hA hCη hCζ
    refine ⟨C, γ₀, hC, hγ₀, hsmall, ?_⟩
    intro γ hγ hγ₀ p hp hpγ M hs hr L q t hq hqt ht μ ζ hζ hζm hmass hmoment
      x i z m hshort hgap hadm hsub η hη ξ hξ hslope hU w R G
    exact ⟨comparison_correction_aemeasurable M x i L z m hsub η hη ξ,
      H γ hγ hγ₀ p hp hpγ M hs hr L q t hq hqt ht ζ hζ hζm hmass hmoment
        x i z m hshort hgap hadm hsub η hη ξ hξ hslope⟩

end AZCondensed.Assembly
