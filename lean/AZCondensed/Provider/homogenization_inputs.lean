module

public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.Defs.sigmaBar
public import AZCondensed.Frozen.Defs.coarseShellAverage
public import AZCondensed.Frozen.Defs.homogenizationError
import AZCondensed.Homogenization.Inputs.LargeCutoff
import AZCondensed.Prelim.Necas32.Perturbation
import Algsuperdiff.Section3.Provider.BadEvents.IncrementBridge
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Basic

/-! # Homogenization inputs

The skew-perturbation estimate in real-valued essential-supremum norms supplies the
extended-real premise of the cutoff-moment proof. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.BadEvents
  (evalCLM frozen_matrixDerivativeNorm_eq frozen_matrixSecondDerivativeNorm_eq)
open Algsuperdiff.Section3.Provider.BadEvents renaming entryCLM → matrixEntryCLM
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Provider

private theorem ofReal_toReal_eLpNorm_top_le_essSup {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (eLpNorm f ⊤ μ).toReal ≤ essSup (fun x ↦ ENNReal.ofReal (f x)) μ := by
  by_cases hm : AEStronglyMeasurable f μ
  · rw [eLpNorm_exponent_top hm]
    simpa only [eLpNormEssSup, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hf _)] using
      ENNReal.ofReal_toReal_le (a := eLpNormEssSup f μ)
  · simp [eLpNorm_of_not_aestronglyMeasurable hm]

/-- Proposition 3.3, including both moment estimates and all three inequalities of (3.18). -/
theorem homogenization_inputs (d : ℕ) (hd : 2 ≤ d) :
    ∃ J : ℕ, 64 ≤ J ∧
    ∀ cstar : ℝ, 0 < cstar ∧ cstar ≤ 3 / 2 →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m L : ℤ) (q : ℝ), 1 ≤ q → q ≤ 3 * γ⁻¹ →
      AEMeasurable (fun ω ↦ homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω)
        (sigmaBar M m)) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (homogenizationError z m (1 / (J : ℝ)) (coeffField M.nu m ω)
          (sigmaBar M m))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ)) ∧
      AEMeasurable (fun ω ↦ homogenizationError z m (1 / 16)
        (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
        (sigmaBar M (min m L))) M.P.toMeasure ∧
      (∫⁻ ω, (ENNReal.ofReal
        (homogenizationError z m (1 / 16)
          (fun x ↦ coeffField M.nu L ω x - coarseShellAverage z m L ω)
          (sigmaBar M (min m L)))) ^ q ∂M.P.toMeasure) ^ (1 / q) ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ) *
          ((3 : ℝ) ^ (-((max (m - L) 0 : ℤ) : ℝ) / (J : ℝ)) + Real.sqrt γ)) ∧
      |1 - Real.sqrt (M.nu ^ 2 + cstar * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (m : ℝ))) /
        sigmaBar M m| ≤ C * Real.sqrt γ * |Real.log γ| ∧
      C * Real.sqrt γ * |Real.log γ| ≤ 1 / 4 ∧
      (sigmaBar M m)⁻¹ * (3 : ℝ) ^ (γ * (m : ℝ)) ≤
        (5 / 4 : ℝ) * cstar ^ (-(1 / 2 : ℝ)) * Real.sqrt γ := by
  refine AZCondensed.homogenization_inputs_of_inputs ?_ d hd
  intro fieldNorm derivNorm secondDerivNorm dim hdim
  obtain ⟨C, hC, hperturb⟩ := Necas.exists_homogenizationError_add_skew_le hdim
  refine ⟨C, hC, ?_⟩
  intro z m a ν σ J hν hσ hJ ha hsym H D DD hskew hH hD hDD hderiv hsecond
  let Q := cube z m
  have hSkewW2 : Necas.IsSkewW2InfinityOn Q H D DD := by
    refine ⟨hskew.mono fun x hx ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [symmPart_eq_smul_add_transpose, hx, add_neg_cancel, smul_zero]
    · intro i j
      exact hH.continuousLinearMap_comp (matrixEntryCLM i j)
    · intro k i j
      exact hD.continuousLinearMap_comp ((matrixEntryCLM i j).comp (evalCLM (basisVec k)))
    · intro l k i j
      exact hDD.continuousLinearMap_comp
        (((matrixEntryCLM i j).comp (evalCLM (basisVec k))).comp
          (ContinuousLinearMap.apply ℝ (ShellField.MatrixDerivative dim) (basisVec l)))
    · exact fun k i j ↦ hderiv i j k
    · exact fun l k i j ↦ hsecond i j k l
  have hscale : ENNReal.ofReal (Necas.skewW2ScaleNorm Q m H D DD) ≤
      fieldNorm Q H + ENNReal.ofReal ((3 : ℝ) ^ m) * derivNorm Q D +
        ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) * secondDerivNorm Q DD := by
    unfold Necas.skewW2ScaleNorm
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ) ^ m),
      ENNReal.ofReal_mul (sq_nonneg ((3 : ℝ) ^ m)),
      zpow_mul' (3 : ℝ) 2 m, zpow_ofNat]
    simp_rw [matrixNorm_eq_matrixOperatorNorm, frozen_matrixDerivativeNorm_eq,
      frozen_matrixSecondDerivativeNorm_eq]
    exact add_le_add (add_le_add
      (ofReal_toReal_eLpNorm_top_le_essSup fun x ↦ matrixOperatorNorm_nonneg (H x))
      (mul_le_mul' le_rfl
        (ofReal_toReal_eLpNorm_top_le_essSup fun x ↦ ShellField.matrixDerivativeNorm_nonneg (D x))))
      (mul_le_mul' le_rfl (ofReal_toReal_eLpNorm_top_le_essSup
        fun x ↦ ShellField.matrixSecondDerivativeNorm_nonneg (DD x)))
  let tReal := homogenizationError z m (1 / J) a σ + σ⁻¹ * Necas.skewW2ScaleNorm Q m H D DD
  have hError : 0 ≤ homogenizationError z m (1 / J) a σ := Real.sqrt_nonneg _
  have hCorrection : 0 ≤ σ⁻¹ * Necas.skewW2ScaleNorm Q m H D DD := by
    unfold Necas.skewW2ScaleNorm
    positivity
  have htReal : 0 ≤ tReal := add_nonneg hError hCorrection
  intro t
  have ht : ENNReal.ofReal tReal ≤ t := by
    change ENNReal.ofReal
      (homogenizationError z m (1 / J) a σ + σ⁻¹ * Necas.skewW2ScaleNorm Q m H D DD) ≤ t
    rw [ENNReal.ofReal_add hError hCorrection, ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le)]
    exact add_le_add le_rfl (mul_le_mul' le_rfl hscale)
  have hbound := ENNReal.ofReal_le_ofReal (hperturb z m a ha ν hν hsym J σ hJ hσ H D DD hSkewW2)
  change ENNReal.ofReal (homogenizationError z m (1 / 16) (fun x ↦ a x + H x) σ) ≤
    ENNReal.ofReal (C * tReal * (1 + tReal) ^ 2) at hbound
  rw [ENNReal.ofReal_mul (mul_nonneg hC.le htReal), ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add zero_le_one htReal, ENNReal.ofReal_one]
    at hbound
  exact hbound.trans (mul_le_mul' (mul_le_mul' le_rfl ht)
    (pow_le_pow_left' (add_le_add le_rfl ht) 2))

end AZCondensed.Provider
