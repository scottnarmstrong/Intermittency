module

public import AZCondensed.Local.ShellB.ComparisonData
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Model.Law.Completion
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AZCondensed.Local.Chain.Inputs
import AZCondensed.Local.OneCube.PartitionComparison
import AZCondensed.Maximal.Elementary2.AffineInputs
import AZCondensed.Maximal.Elementary.Maximum
import AZCondensed.Prelim.DeGiorgi.AtomPartition
import AZCondensed.Prelim.Necas3.Pairing
import AZCondensed.Prelim.Necas3.DualOsc
import AZCondensed.Homogenization.Inputs.LargeCutoff
import AZCondensed.Local.Iteration.Assembly
import AZCondensed.Local.ShellA2.Error
import AZCondensed.Local.ShellB.ChainMoments
import AZCondensed.Local.OneCube.Caccioppoli
import AZCondensed.Local.OneCube.RotatedChain
import AZCondensed.Maximal.Elementary2.Affine
import AZCondensed.Maximal.FunctionB2.AffineConsequences
import AZCondensed.Maximal.FunctionB.AffineMeasurable
import AZCondensed.Maximal.FunctionB.HarmonicCorrection
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicSphereNorm
import AZCondensed.Prelim.DeGiorgi.DirichletMap
import AZCondensed.Prelim.Necas32.DescendantError
import Algsuperdiff.Section4.Provider.ExcessDecay.OneStepOddValue

/-! Local affine energy and the Poisson representation of the harmonic residual. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed.Local

private theorem localHarmonicResidual_eq_poisson {d : ℕ} [NeZero d] (x : Vec d) (i : ℤ)
    (w : H1Function (cube x i)) :
    let S := cube x i
    let hS : IsOpen S ∧ Bornology.IsBounded S :=
      ⟨(Model.cube_isDomain x i).1, (Model.cube_isDomain x i).2.1⟩
    Maximal.localHarmonicResidual x i w =
      (3 : ℝ) ^ (-i) * normalizedL2On S
        (ZeroTraceSobolev.toL2 (shellComparisonPoisson hS (w.grad_memVectorL2.toLp w.grad))) := by
  intro S hS
  let a : CoeffField d := fun _ ↦ 1
  let ha : IsUniformlyElliptic S a := Maximal.cube_isUniformlyElliptic_identity x i
  let F := w.grad_memVectorL2.toLp w.grad
  have hforce : (DirichletMap.memVectorL2_coeff_mul ha w.grad_memVectorL2).toLp
      (fun y ↦ matVecMul (a y) (w.grad y)) = F := by
    apply Lp.ext
    filter_upwards [(DirichletMap.memVectorL2_coeff_mul ha w.grad_memVectorL2).coeFn_toLp,
      w.grad_memVectorL2.coeFn_toLp] with y hy hy'
    rw [hy, hy']
    exact Matrix.one_mulVec _
  have hlin := (dirichlet_map_linear_measurable S hS).1 a ha
  have hpoisson : shellComparisonPoisson hS F = -solutionZeroTrace S hS a ha 0 F := by
    change solutionZeroTrace S hS a ha 0 (-F) = _
    simpa only [Prod.neg_mk, neg_zero] using hlin.map_neg (0, F)
  have hval : (fun y ↦ w y - Maximal.localHarmonicReplacement x i w y) =ᵐ[volume.restrict S]
      ZeroTraceSobolev.toL2 (shellComparisonPoisson hS F) := by
    rw [hpoisson, map_neg]
    filter_upwards [Lp.coeFn_neg (ZeroTraceSobolev.toL2 (solutionZeroTrace S hS a ha 0 F))]
      with y hy
    rw [hy, Maximal.localHarmonicReplacement, show
      (DirichletMap.memVectorL2_coeff_mul ha w.grad_memVectorL2).toLp
        (fun y ↦ matVecMul (a y) (w.grad y)) = F from hforce]
    change w y - (w y + (vecDot 0 y +
      ZeroTraceSobolev.toL2 (solutionZeroTrace S hS a ha 0 F) y)) = _
    rw [vecDot_zero_left, zero_add]
    rw [sub_add_eq_sub_sub, sub_self, zero_sub]
    rfl
  exact congrArg ((3 : ℝ) ^ (-i) * ·)
    (Algsuperdiff.Section4.Provider.ExcessDecay.Schauder.normalizedL2On_congr_ae hval)

/-- Equation (7.4). The local affine gradient and harmonic residual are controlled by the slope
moment. -/
theorem e_local_energy_osc (d J : ℕ) [NeZero d] (cstar : ℝ)
    (hd : 2 ≤ d) (hJ : 64 ≤ J) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
  ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
  ∀ B : ℝ, 1 ≤ B →
  ∃ K D γ₀ : ℝ, 1 ≤ K ∧ 1 ≤ D ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ (z x : Vec d) (m i : ℤ),
    0 ≤ m - i → ((m - i : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    ∀ hx : (x ∈ cube z (m - 2) ∧ i < m) ∨ (x = z ∧ i = m),
  let Ω := NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure
  let μ := M.P.toMeasure.completion
  ∀ (η : Ω → Vec d), AEMeasurable η μ →
  ∀ q : ℝ, 1 ≤ q → q ≤ B * p →
  let S := cube x i
  let hS : IsOpen S ∧ Bornology.IsBounded S :=
    ⟨(Model.cube_isDomain x i).1, (Model.cube_isDomain x i).2.1⟩
  let grad := fun ω ↦ harmonicCubeGrad M z m ω (η ω)
  let G := fun ω ↦ ENNReal.ofReal
    (Real.sqrt (M.nu / sigmaBar M i) * vectorNormalizedL2On S (grad ω))
  let R := fun ω ↦
    have hg : MemVectorL2 S (grad ω) := (memVectorL2_harmonicCubeGrad M z m ω (η ω)).mono_measure
      (Measure.restrict_mono_set _ (by
        rcases hx with h | ⟨rfl, rfl⟩
        · exact cube_subset_of_mem_inner_two h.1 h.2
        · exact le_rfl))
    ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On S
      (ZeroTraceSobolev.toL2 (shellComparisonPoisson hS (hg.toLp (grad ω)))))
  eLpNorm' G q μ + eLpNorm' R q μ / ENNReal.ofReal (Real.sqrt (q * γ)) ≤
    ENNReal.ofReal K * eLpNorm' G (4 * q / 3) μ ∧
  ENNReal.ofReal K * eLpNorm' G (4 * q / 3) μ ≤
    ENNReal.ofReal D * eLpNorm' (fun ω ↦ ENNReal.ofReal (Book.Ch02.vecNorm (η ω))) (2 * q) μ := by
  have hiter (n : ℕ) [NeZero n] :=
    oscillation_iteration_le_of_inputs n (forced_caccioppoli_on_cube n)
      homogenizationError_subcube_bounds
      (by
        simpa only [partitionErrorMax] using
          forced_partition_comparison_of_inputs
            (fun z b ↦ Maximal.affine_flux_response_bound
              (⟨cube z b, Maximal.affine_cube_domain z b, (Model.cube_isDomain z b).2.2⟩ :
                Book.Ch02.Domain n))
            Maximal.affine_homogenization_error_hasSum (Necas.exists_abs_poisson_pairing_le n)
            (fun z n a ha ν σ hν hσ hsym I _ P hP hdisj hcover ↦
              (Prelim.homogenizationAtom_partition_le z n a ha ν σ hν hσ hsym I P hP hdisj hcover).1)
            homogenizationError_subcube_bounds (Necas.exists_poisson_l2_le_besov n))
      (nested_rotCube_oscillation_excess_le n)
  have ha := affine_data_bounds_of_inputs d homogenizationError_subcube_bounds cstar
    dirichlet_map_linear_measurable
  obtain ⟨C₀, hC₀, H⟩ := Maximal.local_affine_gradient_and_residual_le_of_inputs
    d hd J hJ cstar hcstar hiter ha
    (homogenization_centered_cutoff_moment_le_of_inputs homogenizationError_add_skew_le_matrixLInf)
  refine ⟨C₀, hC₀, ?_⟩
  intro B hB
  obtain ⟨K, D, γ₀, hK, hD, hγ₀, hsmall, H⟩ := H B hB
  refine ⟨K, D, γ₀, hK, hD, hγ₀, hsmall, ?_⟩
  intro γ hγ hγsmall p hp hpγ M hs hr z x m i hmi hgap hx Ω μ η hη q hq hqB S hS grad G R
  have hR : R = fun ω ↦ ENNReal.ofReal (Maximal.localHarmonicResidual x i
      ((Maximal.harmonicCubeSobolev M z m ω (η ω)).restrict
        (Model.cube_isDomain x i).1 (Maximal.local_cube_subset_of_centre hx))) := by
    funext ω
    rw [localHarmonicResidual_eq_poisson]
    rfl
  have hmom (f : Ω → ℝ≥0∞) (r : ℝ) :
      eLpNorm' (α := Ω) f r μ = Maximal.lintegralRootMoment (Ω := Ω) μ r f := by
    simp only [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, Maximal.lintegralRootMoment]
  change eLpNorm' (α := Ω) G q μ + eLpNorm' (α := Ω) R q μ /
      ENNReal.ofReal (Real.sqrt (q * γ)) ≤ ENNReal.ofReal K * eLpNorm' (α := Ω) G (4 * q / 3) μ ∧
    ENNReal.ofReal K * eLpNorm' (α := Ω) G (4 * q / 3) μ ≤
      ENNReal.ofReal D * eLpNorm' (α := Ω)
        (fun ω ↦ ENNReal.ofReal (Book.Ch02.vecNorm (η ω))) (2 * q) μ
  simp only [hmom, hR]
  exact H γ hγ hγsmall p hp hpγ M hs hr z x m i hmi hgap hx η hη q hq hqB

/-- Equation (7.10). The gradient and error factors have the unweighted moments used in the fresh
comparison. -/
theorem fresh_comparison_factors_moment_le (d J : ℕ) (cstar : ℝ)
    (hd : 2 ≤ d) (hJ : 64 ≤ J) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
    ∀ (A Cη : ℝ), 1 ≤ A → 0 ≤ Cη →
  ∃ D γ₀ : ℝ, 0 < D ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ t : ℝ, 1 ≤ t → t ≤ A * p →
  ∀ (z x : Vec d) (m i L : ℤ), 1 ≤ m - L → m - L ≤ 3 * (J : ℤ) * blockLength γ →
    ((3 * (J : ℤ) * blockLength γ : ℤ) : ℝ) ≤ γ ^ (-(1 / 2 : ℝ)) →
    L < i → i ≤ m → ∀ hx : x ∈ cube z (m - 2), cube x i ⊆ cube z m →
  ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
  ∀ ξ : Vec d, euclideanNorm ξ = 1 →
    eLpNorm' (fun ω ↦ ENNReal.ofReal (euclideanNorm (η ω - ξ))) (32 * t) M.P.toMeasure ≤
      ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
    let X := fun ω ↦ ENNReal.ofReal (freshComparisonGradientSize M z x m i L ω (η ω))
    let Z := fun ω ↦ ENNReal.ofReal (freshComparisonError M J z x m i L hx ω (η ω) ξ)
    AEMeasurable X M.P.toMeasure ∧ eLpNorm' X (16 * t) M.P.toMeasure ≤ ENNReal.ofReal D ∧
      AEMeasurable Z M.P.toMeasure ∧ eLpNorm' Z (16 * t) M.P.toMeasure ≤
        ENNReal.ofReal (D * (blockLength γ : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (t * γ)) := by
  let : NeZero d := ⟨by omega⟩
  have hiter (n : ℕ) [NeZero n] :=
    oscillation_iteration_le_of_inputs n (forced_caccioppoli_on_cube n)
      homogenizationError_subcube_bounds
      (by
        simpa only [partitionErrorMax] using
          forced_partition_comparison_of_inputs
            (fun z b ↦ Maximal.affine_flux_response_bound
              (⟨cube z b, Maximal.affine_cube_domain z b, (Model.cube_isDomain z b).2.2⟩ :
                Book.Ch02.Domain n))
            Maximal.affine_homogenization_error_hasSum (Necas.exists_abs_poisson_pairing_le n)
            (fun z n a ha ν σ hν hσ hsym I _ P hP hdisj hcover ↦
              (Prelim.homogenizationAtom_partition_le z n a ha ν σ hν hσ hsym I P hP hdisj hcover).1)
            homogenizationError_subcube_bounds (Necas.exists_poisson_l2_le_besov n))
      (nested_rotCube_oscillation_excess_le n)
  have ha := affine_data_bounds_of_inputs d homogenizationError_subcube_bounds cstar
    dirichlet_map_linear_measurable
  have herrors := homogenization_centered_cutoff_moment_le_of_inputs
    homogenizationError_add_skew_le_matrixLInf
  refine fresh_comparison_factors_moment_le_of_inputs d hd J hJ cstar hcstar ?_
    (Maximal.local_affine_oscillation_defect_le_of_inputs d hd J hJ cstar hcstar hiter ha herrors)
  obtain ⟨C₀, hC₀, H⟩ := e_local_energy_osc d J cstar hd hJ hcstar
  refine ⟨C₀, hC₀, ?_⟩
  intro B hB
  obtain ⟨K, D, γ₀, hK, hD, hγ₀, hγ₀C₀, H⟩ := H B hB
  refine ⟨K, D, γ₀, hK, hD, hγ₀, hγ₀C₀, ?_⟩
  intro γ hγ hsmall p hp hpγ M hs hr z x m i hmi hgap hx η hη q hq hqB u v G R
  let μ := M.P.toMeasure
  let Ω := NullMeasurableSpace (ℤ → ShellField d) μ
  have hηc : AEMeasurable (show Ω → Vec d from η) μ.completion :=
    hη.comp_quasiMeasurePreserving (measurePreserving_shellB_completion μ).quasiMeasurePreserving
  have H := H γ hγ hsmall p hp hpγ M hs hr z x m i hmi hgap hx η hηc q hq hqB
  have hquant := Maximal.affine_cube_quantities_aemeasurable M z m (cube x i)
    (Model.cube_isDomain x i).1 (Maximal.local_cube_subset_of_centre hx) i η hηc
  have hG : AEMeasurable G μ := NullMeasurable.aemeasurable
    (aemeasurable_iff_measurable.mp ((hquant.2.1.const_mul (Real.sqrt (M.nu / sigmaBar M i))).ennreal_ofReal))
  have hRc : AEMeasurable (show Ω → ℝ≥0∞ from R) μ.completion := by
    have hn := ((Maximal.harmonicCorrectionL2 x i).continuous.comp_aestronglyMeasurable
      hquant.2.2.1).norm.aemeasurable
    have hh := (hn.const_mul ((3 : ℝ) ^ (-i))).div_const (Real.sqrt (volume (cube x i)).toReal)
    exact hh.ennreal_ofReal.congr (Filter.Eventually.of_forall fun ω ↦
      congrArg ENNReal.ofReal (Maximal.localHarmonicResidual_eq_norm_correction x i (v ω)).symm)
  have hR : AEMeasurable R μ := NullMeasurable.aemeasurable (aemeasurable_iff_measurable.mp hRc)
  have hηnorm : AEMeasurable (fun ω ↦ ENNReal.ofReal (Book.Ch02.vecNorm (η ω))) μ :=
    ((Algsuperdiff.Section3.Provider.Diffusivity.Corrector.continuous_vecNorm
      (d := d)).measurable.comp_aemeasurable hη).ennreal_ofReal
  rw [← eLpNorm'_ennreal_completion μ hG q, ← eLpNorm'_ennreal_completion μ hG (4 * q / 3),
    ← eLpNorm'_ennreal_completion μ hR q, ← eLpNorm'_ennreal_completion μ hηnorm (2 * q)]
  have heq : R = fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On (cube x i)
      (ZeroTraceSobolev.toL2 (shellComparisonPoisson
        ⟨(Model.cube_isDomain x i).1, (Model.cube_isDomain x i).2.1⟩
        ((v ω).grad_memVectorL2.toLp (v ω).grad)))) :=
    funext fun ω ↦ congrArg ENNReal.ofReal (localHarmonicResidual_eq_poisson x i (v ω))
  simp only [heq]
  exact H

end AZCondensed.Local
