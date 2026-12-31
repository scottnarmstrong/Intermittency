module

public import AnomalousScaling.SecondOrder.Chain1.Geometry
public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.sigmaIoc
import AnomalousScaling.SecondOrder.Chain23.Shells
import AnomalousScaling.SecondOrder.Slopes.Measurable

/-! # Measurability of the factors in the second chain term -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- The slope and the exponential factor in AZ `sections/11-second-order.tex:211-215` have the
measurability needed for both the term estimates and their binomial sum. -/
theorem so_chain_slope_factors_measurable {d : ℕ} [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    {n k₀ k l : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) (y : Fin d → ℤ) (t : ℝ) :
    Measurable[completedSigma M] (fun ω ↦ ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs y ω))) ∧
    Measurable[sigmaIoc M k₀ k]
      (fun ω ↦ ENNReal.ofReal (Real.exp (t * matrixOperatorNorm (soFresh M hs.1 hs.2.1 y ω)))) := by
  refine ⟨(so_measurable_windowSlope M hM hrot hs (so_chain_pair n k₀ k l hs y)
    (latticePt n (soCentre n l y))).ennreal_ofReal, ?_⟩
  have hF := ShellField.continuous_matrixOperatorNorm.measurable.comp
    (so_chain_fresh_measurable M hs.1 hs.2.1 y)
  exact (Real.measurable_exp.comp (hF.const_mul t)).ennreal_ofReal

/-- `so_chain_slope_factors_measurable` with the measurability of the previous remainder. -/
theorem so_chain_term_factors_measurable {d : ℕ} [NeZero d] (M : ABKModel d) {γ cstar : ℝ}
    (hM : IsShellModel M γ cstar) (hrot : IsRotationInvariant M)
    {n k₀ k l : ℤ} (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l)
    (e' : Vec d) (y : Fin d → ℤ) (t : ℝ) :
    Measurable[completedSigma M] (fun ω ↦ ENNReal.ofReal (vecNorm (soRem M hs.1 hs.2.1 e' y ω))) ∧
    Measurable[completedSigma M] (fun ω ↦ ENNReal.ofReal (matrixOperatorNorm (so_chain_slope M hs y ω))) ∧
    Measurable[sigmaIoc M k₀ k]
      (fun ω ↦ ENNReal.ofReal (Real.exp (t * matrixOperatorNorm (soFresh M hs.1 hs.2.1 y ω)))) :=
  ⟨(so_chain_rem_norm_measurable M hs.1 hs.2.1 e' y).mono
    (completion_le_completedSigma M (shellsSigma_le_pi (Set.Iic k))) le_rfl,
    so_chain_slope_factors_measurable M hM hrot hs y t⟩

end AnomalousScaling.SecondOrder
