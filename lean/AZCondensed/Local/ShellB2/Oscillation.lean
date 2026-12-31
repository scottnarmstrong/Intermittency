module

public import AZCondensed.Local.ShellB.ComparisonData
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import Algsuperdiff.Section4.Support.Dirichlet
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import AZCondensed.Local.ShellB.Propagation
import AZCondensed.Local.ShellB.TwoOscillations
import AZCondensed.Local.OneCube.RotatedChain
import AZCondensed.Maximal.FunctionB.Sigma
import AZCondensed.Homogenization.Inputs.Diffusivity

/-! Weighted oscillation propagation along the local comparison chain. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal NNReal

namespace AZCondensed.Local

section

variable (d J : ℕ) [NeZero d] (cstar A Cη : ℝ) (Cζ : ℝ≥0)

variable (e_local_fresh_comparison :
  ∃ D C₀ γ₀ : ℝ, 0 < D ∧ max 256 (3 * (J : ℝ)) ≤ C₀ ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
  ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
  ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
  ∀ (L : ℤ) (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
  ∀ (ζ : (ℤ → ShellField d) → ℝ≥0∞), Measurable[lowerShellSigma M.P.toMeasure L] ζ →
    (∫⁻ ω, ζ ω ∂M.P.toMeasure) = 1 →
    (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂M.P.toMeasure) ≤ (Cζ : ℝ≥0∞) ^ t →
  ∀ (z x : Vec d) (m i : ℤ), 1 ≤ m - L → m - L ≤ 3 * (J : ℤ) * blockLength γ →
    ((3 * (J : ℤ) * blockLength γ : ℤ) : ℝ) ≤ γ ^ (-1 / 2 : ℝ) →
    L < i → i ≤ m → x ∈ cube z (m - 2) → cube x i ⊆ cube z m →
  ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
  ∀ ξ : Vec d, euclideanNorm ξ = 1 →
    (∫⁻ ω, (ENNReal.ofReal (euclideanNorm (η ω - ξ))) ^ (32 * t) ∂M.P.toMeasure) ^
      (1 / (32 * t)) ≤ ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
  let S := cube x i
  ∀ (w H : (ℤ → ShellField d) → H1Function S),
    (∀ ω, (w ω).toFun =ᵐ[volume.restrict S] shellComparisonRemainder M z m (m - L).toNat ω (η ω) ξ) →
    (∀ ω, IsWeaklyHarmonicOn S (H ω) ∧ HasZeroTraceDifferenceOn S (w ω) (H ω)) →
  let R := fun ω ↦ ENNReal.ofReal ((3 : ℝ) ^ (-i) * normalizedL2On S (fun y ↦ w ω y - H ω y))
  AEMeasurable R M.P.toMeasure ∧ (∫⁻ ω, ζ ω * R ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
    ENNReal.ofReal D * ENNReal.ofReal (Real.sqrt (t * γ) *
      ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)) *
      ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L)) *
      eLpNorm' (fun ω ↦ ENNReal.ofReal (vectorNormalizedL2On S (harmonicCubeGrad M z m ω (η ω))))
        (4 * t) M.P.toMeasure +
    ENNReal.ofReal (D * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q)))

variable (e_local_energy_osc :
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
    ENNReal.ofReal D * eLpNorm' (fun ω ↦ ENNReal.ofReal (Book.Ch02.vecNorm (η ω))) (2 * q) μ)

include e_local_fresh_comparison e_local_energy_osc in
/-- Equation (7.27). The fresh-shell remainder has scale-decaying weighted oscillation and a uniform
accumulated nonlinear error. -/
theorem weighted_fresh_oscillation_le_of_inputs
    (hd : 2 ≤ d) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hJ : 64 ≤ J) (hA : 1 ≤ A) :
      ∃ C C₀ γ₀ : ℝ, 0 < C ∧ max 256 (3 * (J : ℝ)) ≤ C₀ ∧
        0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p →
        p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (L : ℤ) (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
      ∀ (ζ : (ℤ → ShellField d) → ℝ≥0∞), Measurable[lowerShellSigma M.P.toMeasure L] ζ →
        (∫⁻ ω, ζ ω ∂M.P.toMeasure) = 1 →
        (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂M.P.toMeasure) ≤ (Cζ : ℝ≥0∞) ^ t →
      ∀ (z x : Vec d) (m j : ℤ), 1 ≤ m - L → m - L ≤ 3 * (J : ℤ) * blockLength γ →
        ((3 * (J : ℤ) * blockLength γ : ℤ) : ℝ) ≤ γ ^ (-1 / 2 : ℝ) →
        ((x ∈ cube z (m - 2) ∧ L ≤ j ∧ j < m) ∨ (x = z ∧ j = m)) →
      ∀ (η : (ℤ → ShellField d) → Vec d), AEMeasurable η M.P.toMeasure →
      ∀ ξ : Vec d, euclideanNorm ξ = 1 →
        (∫⁻ ω, (ENNReal.ofReal (euclideanNorm (η ω - ξ))) ^ (32 * t) ∂M.P.toMeasure) ^
          (1 / (32 * t)) ≤ ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ)) →
      let Y := fun ω ↦ ENNReal.ofReal (oscillationScaled j (cube x j)
        (shellComparisonRemainder M z m (m - L).toNat ω (η ω) ξ))
      AEMeasurable Y M.P.toMeasure ∧
      (∫⁻ ω, ζ ω * Y ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
          ENNReal.ofReal (C * Real.sqrt (t * γ) * (3 : ℝ) ^ (-((j - L : ℤ) : ℝ) / (J : ℝ)) +
            C * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q)) := by
  exact local_fresh_oscillation_le_of_inputs d J cstar A Cη Cζ
    (nested_rotCube_oscillation_excess_le d)
    (sigmaBar_comparison_of_local_gap_of_inputs d hd J hJ cstar hcstar (sigmaBar_scale_bounds d))
    e_local_fresh_comparison e_local_energy_osc hJ hA

include e_local_fresh_comparison e_local_energy_osc in
/-- Equation (7.28). The oscillation of the difference of two fresh-shell comparisons at gap at
least `J h` is bounded by the accumulated nonlinear error. -/
theorem weighted_separated_comparison_difference_le_of_inputs
    (hd : 2 ≤ d) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hJ : 64 ≤ J) (hA : 1 ≤ A) (hCζ : 1 ≤ Cζ) :
    ∃ C C₀ γ₀ : ℝ, 0 < C ∧ max 256 (3 * (J : ℝ)) ≤ C₀ ∧
      0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ p : ℝ, 2 ≤ p →
      p ^ 2 * γ * blockLength γ ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (L : ℤ) (q t : ℝ), 1 ≤ q → q ≤ t → t ≤ A * p →
    ∀ (ζ : (ℤ → ShellField d) → ℝ≥0∞), Measurable[lowerShellSigma M.P.toMeasure L] ζ →
      (∫⁻ ω, ζ ω ∂M.P.toMeasure) = 1 →
      (∫⁻ ω, ζ ω ^ (2 : ℝ) ∂M.P.toMeasure) ≤ (Cζ : ℝ≥0∞) ^ t →
    ∀ (x : Vec d) (j : ℤ), (J : ℤ) * blockLength γ ≤ j - L →
      ((3 * (J : ℤ) * blockLength γ : ℤ) : ℝ) ≤ γ ^ (-1 / 2 : ℝ) →
    ∀ (z : Fin 2 → Vec d) (m : Fin 2 → ℤ),
      (∀ a, 1 ≤ m a - L ∧ m a - L ≤ 3 * (J : ℤ) * blockLength γ) →
      (∀ a, (x ∈ cube (z a) (m a - 2) ∧ L ≤ j ∧ j < m a) ∨ (x = z a ∧ j = m a)) →
    ∀ (η : Fin 2 → (ℤ → ShellField d) → Vec d), (∀ a, AEMeasurable (η a) M.P.toMeasure) →
    ∀ ξ : Vec d, euclideanNorm ξ = 1 →
      (∀ a, (∫⁻ ω, (ENNReal.ofReal (euclideanNorm (η a ω - ξ))) ^ (32 * t) ∂M.P.toMeasure) ^
        (1 / (32 * t)) ≤ ENNReal.ofReal (Cη * Real.sqrt (t * γ * blockLength γ))) →
    let w := fun a ω ↦ shellComparisonRemainder M (z a) (m a) (m a - L).toNat ω (η a ω) ξ
    (∫⁻ ω, ζ ω * (ENNReal.ofReal (oscillationScaled j (cube x j)
      (fun y ↦ w 0 ω y - w 1 ω y))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * (blockLength γ : ℝ) ^ 4 * γ * Real.sqrt (t * q)) := by
  exact local_two_comparisons_oscillation_le_of_inputs d J hJ cstar A Cη hA Cζ hCζ
    (weighted_fresh_oscillation_le_of_inputs d J cstar A Cη Cζ e_local_fresh_comparison
      e_local_energy_osc hd hcstar hJ hA)

end

end AZCondensed.Local
