module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.sampleStructure
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import AnomalousScaling.Frozen.Defs.growthExponent
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.EReal.Inv
import AnomalousScaling.Proof.Main.Upper
import AnomalousScaling.Frozen.first_scales
import AnomalousScaling.Frozen.coarse_slope_mean
import AnomalousScaling.Frozen.recurrence

/-!
# Corollary 1.4

Proof of `AnomalousScaling.as_upper`: `AnomalousScaling.Proof.as_upper_of_inputs` applied to the Proposition 3.9,
Theorem 3.15 and Proposition 4.1.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

/-- AZ Corollary 1.4 (almost-sure upper bound), stated jointly with Theorem 1.3 because it
uses the constants `C`, `c`, `γ₀` of that theorem. -/
theorem as_upper (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧
    (∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → e' ≠ 0 →
      ∀ m : ℤ, n + 2 ≤ m →
        0 < structureFunction M n e e' p m ∧ structureFunction M n e e' p m < ⊤ ∧
        |Real.log ((structureFunction M n e e' p m).toReal /
            (structureFunction M n e e' p (n + 2)).toReal) -
          Real.log 3 * growthExponent d p * γ * (m - (n + 2))| ≤
          C * p * Real.sqrt γ + C / blockLength κ γ * growthExponent d p * γ * (m - (n + 2))) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ e e' : Vec d, Book.Ch02.vecNorm e = 1 → e' ≠ 0 →
      (∀ᵐ ω ∂M.P.toMeasure, ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
          limsup (fun m : ℤ ↦ ENNReal.log (sampleStructure M n e e' p m ω) /
              (Real.log 3 * (m - n) : ℝ)) atTop ≤
            ((γ * growthExponent d p * (1 + C / (blockLength κ γ * Real.log 3)) : ℝ) : EReal)) ∧
      ∀ R₀ : Matrix.orthogonalGroup (Fin d) ℝ,
        ∀ᵐ ω ∂M.P.toMeasure, ∀ p : ℝ, 2 ≤ p → p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
          ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
            limsup (fun m : ℤ ↦ ENNReal.log (ENNReal.ofReal (rotStructure M n e e' p m R₀ ω)) /
                (Real.log 3 * (m - n) : ℝ)) atTop ≤
              ((γ * growthExponent d p * (1 + C / (blockLength κ γ * Real.log 3)) : ℝ) :
                EReal) :=
  AnomalousScaling.Proof.as_upper_of_inputs AnomalousScaling.first_scales AnomalousScaling.coarse_slope_mean AnomalousScaling.recurrence d hd cstar hcstar κ hκ

end
end AnomalousScaling.Provider
