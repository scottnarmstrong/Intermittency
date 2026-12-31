module

public import AZCondensed.Defs.Interface.MatrixNorms
public import AZCondensed.Frozen.Defs.homogenizationError
public import AZCondensed.Frozen.Defs.IsUniformlyElliptic
public import Homogenization.Sobolev.WeakDerivatives
import AZCondensed.Prelim.Necas32.Perturbation
import Algsuperdiff.Section3.Provider.BadEvents.IncrementBridge
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Basic

/-! Skew perturbation in the essential-supremum norms used by the local estimates. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.BadEvents
  (evalCLM frozen_matrixDerivativeNorm_eq frozen_matrixSecondDerivativeNorm_eq)
open Algsuperdiff.Section3.Provider.BadEvents renaming entryCLM → matrixEntryCLM
open scoped ENNReal Matrix.Norms.Elementwise

namespace AZCondensed.Local

private theorem ofReal_toReal_eLpNorm_top_le_essSup {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (eLpNorm f ⊤ μ).toReal ≤ essSup (fun x ↦ ENNReal.ofReal (f x)) μ := by
  by_cases hm : AEStronglyMeasurable f μ
  · rw [eLpNorm_exponent_top hm]
    simpa only [eLpNormEssSup, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hf _)] using
      ENNReal.ofReal_toReal_le (a := eLpNormEssSup f μ)
  · simp [eLpNorm_of_not_aestronglyMeasurable hm]

/-- The skew perturbation bound in the canonical extended-real matrix norms. -/
theorem homogenizationError_add_skew_le_matrixLInf (d : ℕ) (hdim : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (z : Vec d) (m : ℤ) (a : CoeffField d) (ν σ J : ℝ),
      0 < ν → 0 < σ → 64 ≤ J →
      IsUniformlyElliptic (cube z m) a →
      (∀ᵐ x ∂volume.restrict (cube z m), symmPart (a x) = ν • (1 : Mat d)) →
    ∀ (H : CoeffField d) (D : Vec d → ShellField.MatrixDerivative d)
      (DD : Vec d → ShellField.MatrixSecondDerivative d),
      (∀ᵐ x ∂volume.restrict (cube z m), matTranspose (H x) = -H x) →
      MemLp H ⊤ (volume.restrict (cube z m)) →
      MemLp D ⊤ (volume.restrict (cube z m)) →
      MemLp DD ⊤ (volume.restrict (cube z m)) →
      (∀ i j l, HasWeakPartialDerivOn (cube z m) l (fun x ↦ H x i j)
        (fun x ↦ D x (basisVec l) i j)) →
      (∀ i j l r, HasWeakPartialDerivOn (cube z m) r (fun x ↦ D x (basisVec l) i j)
        (fun x ↦ DD x (basisVec r) (basisVec l) i j)) →
      let t := ENNReal.ofReal (homogenizationError z m (1 / J) a σ) +
        ENNReal.ofReal σ⁻¹ * (matrixFieldLInf (cube z m) H +
          ENNReal.ofReal ((3 : ℝ) ^ m) * matrixDerivativeLInf (cube z m) D +
          ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) * matrixSecondDerivativeLInf (cube z m) DD)
      ENNReal.ofReal (homogenizationError z m (1 / 16) (fun x ↦ a x + H x) σ) ≤
        ENNReal.ofReal C * t * (1 + t) ^ (2 : ℕ) := by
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
          (ContinuousLinearMap.apply ℝ (ShellField.MatrixDerivative d) (basisVec l)))
    · exact fun k i j ↦ hderiv i j k
    · exact fun l k i j ↦ hsecond i j k l
  have hscale : ENNReal.ofReal (Necas.skewW2ScaleNorm Q m H D DD) ≤
      matrixFieldLInf Q H + ENNReal.ofReal ((3 : ℝ) ^ m) * matrixDerivativeLInf Q D +
        ENNReal.ofReal ((3 : ℝ) ^ (2 * m)) * matrixSecondDerivativeLInf Q DD := by
    unfold Necas.skewW2ScaleNorm
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ENNReal.ofReal_mul (by positivity : 0 ≤ (3 : ℝ) ^ m),
      ENNReal.ofReal_mul (sq_nonneg ((3 : ℝ) ^ m)),
      zpow_mul' (3 : ℝ) 2 m, zpow_ofNat]
    unfold matrixFieldLInf matrixDerivativeLInf matrixSecondDerivativeLInf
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

end AZCondensed.Local
