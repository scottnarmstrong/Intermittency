module

public import SpontaneousStochasticity.Grad.StationaryGradients
public import SpontaneousStochasticity.Grad.CutoffConductivity
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! # Stationary cutoff gradients and their mean fluxes -/

public section

namespace SpontaneousStochasticity.Diffstat

open Homogenization MeasureTheory Grad Filter Algsuperdiff.Frozen.Assumptions
open scoped ENNReal InnerProductSpace Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- The stationary correction in the full shell potential space is uniquely determined
as an L² class. -/
theorem existsUnique_stationaryCorrection (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (e : Vec d) :
    ∃! F : ShellGradientL2 P,
      IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e F := by
  obtain ⟨F, hF, hu, _, _, _⟩ := existsUnique_shell_stationary_gradient hP
    ⟨MeasurableSpace.pi, le_rfl⟩ (fun y => ShellField.measurable_translateSequence y)
    hκ ((measurable_pi_apply (0 : Vec d)).comp hκ.1) ν.1 ν.2 e
  exact ⟨F, hF, hu⟩

/-- The correction for a fixed stationary skew field and positive viscosity. -/
noncomputable def stationaryCorrection (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (e : Vec d) : ShellGradientL2 P :=
  (existsUnique_stationaryCorrection hP hκ ν e).exists.choose

/-- Characterization of the canonical correction by the stationary equation. -/
theorem stationaryCorrection_spec (hP : ShellLaw d gamma cstar P)
    {κ : ShellSequence d → Vec d → Mat d} {ρ : ℝ} (hκ : Blocks.IsStationarySkewField P κ ρ)
    (ν : {v : ℝ // 0 < v}) (e : Vec d) :
    IsShellStationaryGradient P (fun ω => ν.1 • (1 : Mat d) + κ ω 0) e
      (stationaryCorrection hP hκ ν e) :=
  (existsUnique_stationaryCorrection hP hκ ν e).exists.choose_spec

/-- The full stationary gradient, including its constant slope, in sample L². -/
@[expose] noncomputable def stationaryFullGradient (P : ProbabilityMeasure (ShellSequence d))
    (e : Vec d) (F : ShellGradientL2 P) : ShellGradientL2 P :=
  Lp.const 2 P.toMeasure (HilbertVec.ofVec e) + F

theorem ae_stationaryFullGradient_apply (e : Vec d) (F : ShellGradientL2 P) :
    stationaryFullGradient P e F =ᵐ[P.toMeasure] fun ω => HilbertVec.ofVec e + F ω := by
  filter_upwards [Lp.coeFn_add (Lp.const 2 P.toMeasure (HilbertVec.ofVec e)) F,
    Lp.coeFn_const (p := 2) (μ := P.toMeasure) (c := HilbertVec.ofVec e)] with ω h₁ h₂
  exact h₁.trans (congrArg (· + F ω) h₂)

/-- The cutoff and its transpose have the same canonical effective flux and,
for unit slope, the same stationary energy. -/
theorem cutoff_stationary_flux_energy (hP : ShellLaw d gamma cstar P)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) (e : Vec d) (he : vecNormSq e = 1) :
    let κ (ω : ShellSequence d) (x : Vec d) := Blocks.retainedShellSum m ∅ ∅ ω x
    let hκ := Blocks.retainedShellSum_cutoff_isStationarySkewField hP m
    let F := stationaryCorrection hP hκ ν e
    let H := stationaryCorrection hP (stationarySkewField_neg hκ) ν e
    let s := (effectiveDiffusivity P hP m ν : ℝ)
    shellStationaryMeanFlux P ν.1 κ e F = s • HilbertVec.ofVec e ∧
      shellStationaryMeanFlux P ν.1 (fun ω x => -κ ω x) e H = s • HilbertVec.ofVec e ∧
      ν.1 * (∫ ω, ‖HilbertVec.ofVec e + F ω‖ ^ 2 ∂P.toMeasure) = s ∧
      ν.1 * (∫ ω, ‖HilbertVec.ofVec e + H ω‖ ^ 2 ∂P.toMeasure) = s := by
  intro κ hκ F H s
  have hF := stationaryCorrection_spec hP hκ ν e
  have hH := stationaryCorrection_spec hP (stationarySkewField_neg hκ) ν e
  have ht (ω : ShellSequence d) :
      (ν.1 • (1 : Mat d) + κ ω 0).transpose = ν.1 • (1 : Mat d) + -κ ω 0 := by
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one, hκ.2.2.1]
  have hNat := retainedCutoff_meanDefect_nat_tendsto_zero hP m ν
  have htoNat : Tendsto Int.toNat atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (n : ℤ)] with z hz
    omega
  have hlim : Tendsto (shellMeanDefect (shellSkewCoeffLaw P ν.1 hκ)) atTop (𝓝 0) := by
    refine (hNat.comp htoNat).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with z hz
    rw [Function.comp_apply, Int.toNat_of_nonneg hz]
  have hHt : IsShellStationaryGradient P
      (fun ω => (ν.1 • (1 : Mat d) + κ ω 0).transpose) e H := by
    simpa only [ht] using hH
  obtain ⟨hJ, hJt⟩ := shell_stationary_meanFlux_adjoint_eq hP hκ ν.1 ν.2 e F H hF hHt hlim
  rw [retainedCutoff_shellEffectiveConductivity_eq hP m ν] at hJ hJt
  have hunit : ⟪HilbertVec.ofVec e, HilbertVec.ofVec e⟫_ℝ = 1 := by
    simpa only [HilbertVec.inner_def, HilbertVec.toVec_ofVec, vecNormSq] using he
  refine ⟨hJ, hJt, ?_, ?_⟩
  · have h := shell_stationary_gradient_energy hP hκ ν.1 e F hF
    change _ = ⟪HilbertVec.ofVec e, shellStationaryMeanFlux P ν.1 κ e F⟫_ℝ at h
    change shellStationaryMeanFlux P ν.1 κ e F = s • HilbertVec.ofVec e at hJ
    simpa only [hJ, real_inner_smul_right, hunit, mul_one] using h
  · have h := shell_stationary_gradient_energy hP (stationarySkewField_neg hκ) ν.1 e H hH
    change _ = ⟪HilbertVec.ofVec e, shellStationaryMeanFlux P ν.1 (fun ω x => -κ ω x) e H⟫_ℝ at h
    change shellStationaryMeanFlux P ν.1 (fun ω x => -κ ω x) e H = s • HilbertVec.ofVec e at hJt
    simpa only [hJt, real_inner_smul_right, hunit, mul_one] using h

end SpontaneousStochasticity.Diffstat
