module

public import AZCondensed.Local.ShellB.ComparisonData
public import AZCondensed.Maximal.FunctionB.HarmonicReplacement
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Model.Law.Completion
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Algsuperdiff.Section3.Provider.MultiscaleEstimate.HomogenizationInput
import AZCondensed.Local.Chain.FreshInputs
import AZCondensed.Local.Chain.Nonlinear
import AZCondensed.Local.ShellA2.Comparison

/-! The weighted single-solution comparison across the fresh shells. -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal NNReal

namespace AZCondensed.Local

/-- Equation (7.6). The leading cutoff error and nonlinear fresh error control the weighted
residual. The scale-separation choice of `J` is the one in the proof of Proposition 3.3. -/
theorem e_local_fresh_comparison (d J : ℕ) [NeZero d] (cstar : ℝ)
    (hd : 2 ≤ d) (hJ : 64 ≤ J)
    (hsep : Provider.MultiscaleEstimate.homogenizationStepConst d ≤ (J : ℝ) / (2 * Real.log 3))
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
  ∃ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ ∧
  ∀ (A Cη : ℝ), 1 ≤ A → 0 ≤ Cη → ∀ Cζ : ℝ≥0, 1 ≤ Cζ →
  ∃ D γ₀ : ℝ, 0 < D ∧ 0 < γ₀ ∧ γ₀ ≤ C₀⁻¹ ∧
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
  ∀ w : (ℤ → ShellField d) → H1Function S,
    (∀ ω, (w ω).toFun =ᵐ[volume.restrict S] shellComparisonRemainder M z m (m - L).toNat ω (η ω) ξ) →
  let R := fun ω ↦ ENNReal.ofReal (Maximal.localHarmonicResidual x i (w ω))
  (∫⁻ ω, ζ ω * R ω ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
    ENNReal.ofReal D * ENNReal.ofReal (Real.sqrt (t * γ) *
      ((3 : ℝ) ^ (-((i - L : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)) *
      ENNReal.ofReal (Real.sqrt (M.nu / sigmaBar M L)) *
      eLpNorm' (fun ω ↦ ENNReal.ofReal (vectorNormalizedL2On S (harmonicCubeGrad M z m ω (η ω))))
        (4 * t) M.P.toMeasure +
    ENNReal.ofReal (D * (blockLength γ : ℝ) ^ 3 * γ * Real.sqrt (t * q)) := by
  exact fresh_weighted_residual_le_of_inputs d J cstar (fresh_harmonic_residual_le d J hd hJ)
    (fresh_leading_weighted_moment_le d J cstar hd hJ hsep hcstar.1)
    (fresh_nonlinear_weighted_moment_le d J cstar hd hJ hcstar)

end AZCondensed.Local
