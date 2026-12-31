module

public import AnomalousScaling.SecondOrder.Chain23.Shells
import AnomalousScaling.SecondOrder.Slopes.Data
import Mathlib.Tactic.Linarith

/-!
# Factoring the upper-shell weight from the crude remainder bound

The first factor in Step 3 of AZ `sections/11-second-order.tex:235-241`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root
open scoped ENNReal

namespace AnomalousScaling.SecondOrder

/-- At high remainder orders, the power of the fresh weight fits inside the crude moment. -/
theorem so_chain_crude_factor_of_measurable {d : ℕ} [NeZero d] (M : ABKModel d)
    {n k₀ k L' m : ℤ} (hk₀ : n + 2 ≤ k₀) (hkk : k₀ ≤ k) (hk : k ≤ L') (y : Fin d → ℤ)
    {R : (ℤ → ShellField d) → ℝ≥0∞} (hR : Measurable[Block.blkShellSigma M (Set.Iic k)] R)
    {U : (ℤ → ShellField d) → ℝ≥0∞}
    (hU : Measurable[sigmaIoc M L' m] U) (hU₁ : ∀ ω, 1 ≤ U ω)
    {p q u : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hqp : q ≤ p) (hu : p / 2 < u)
    {C : ℝ≥0∞} (hC : (∫⁻ ω, U ω ^ (2 * p) ∂completedLaw M) ≤ C) :
    let T := fun ω ↦ matrixOperatorNorm (soFresh M hk₀ hkk y ω)
    (∫⁻ ω, (U ω ^ p * ENNReal.ofReal (Real.exp ((p - q) * T ω))) ^ (p / u) * R ω ^ p
        ∂completedLaw M) ≤
      C * ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * T ω)) * R ω ^ p ∂completedLaw M := by
  intro T
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hu₀ : 0 < u := by linarith only [hp, hu]
  have hpu : 0 ≤ p / u := div_nonneg hp.le hu₀.le
  have hpu₂ : p / u ≤ 2 := (div_le_iff₀ hu₀).2 (by linarith only [hu])
  have ht : Measurable[sigmaIoc M k₀ k] T :=
    ShellField.continuous_matrixOperatorNorm.measurable.comp (so_chain_fresh_measurable M hk₀ hkk y)
  have ht' : Measurable[Block.blkShellSigma M (Set.Iic k)] T :=
    ht.mono (Block.blk_shellSigma_mono M fun _ hz ↦ hz.2) le_rfl
  calc
    _ ≤ ∫⁻ ω, U ω ^ (2 * p) * (ENNReal.ofReal (Real.exp (2 * p * T ω)) * R ω ^ p)
        ∂completedLaw M := by
      refine lintegral_mono fun ω ↦ ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpu, ← ENNReal.rpow_mul,
        ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hpu, ← Real.exp_mul]
      have h₁ : p * (p / u) ≤ 2 * p :=
        (mul_le_mul_of_nonneg_left hpu₂ hp.le).trans_eq (mul_comm _ _)
      have ht₀ : 0 ≤ T ω := matrixOperatorNorm_nonneg _
      have h₂ : (p - q) * T ω * (p / u) ≤ 2 * p * T ω := by
        calc
          _ ≤ (p - q) * T ω * 2 :=
            mul_le_mul_of_nonneg_left hpu₂ (mul_nonneg (sub_nonneg.2 hqp) ht₀)
          _ = 2 * (p - q) * T ω := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ hq) (by norm_num)) ht₀
      have h := mul_le_mul' (mul_le_mul' (ENNReal.rpow_le_rpow_of_exponent_le (hU₁ ω) h₁)
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h₂))) (le_refl (R ω ^ p))
      exact h.trans_eq (mul_assoc _ _ _)
    _ = _ * _ := so_chain_lintegral_shells_mul M
      (Set.disjoint_left.2 fun _ (hu : _ ∈ Set.Ioc L' m) (hr : _ ∈ Set.Iic k) ↦
        (not_lt_of_ge (hr.trans hk)) hu.1)
      (hU.pow_const _) ((ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (ht'.const_mul _))).mul (hR.pow_const _))
    _ ≤ _ := mul_le_mul' hC le_rfl

/-- `so_chain_crude_factor_of_measurable` for the remainder of the cell vectors. -/
theorem so_chain_crude_factor_le {d : ℕ} [NeZero d] (M : ABKModel d)
    {n k₀ k L' m : ℤ} (hk₀ : n + 2 ≤ k₀) (hkk : k₀ ≤ k) (hk : k ≤ L')
    (e' : Vec d) (y : Fin d → ℤ)
    {U : (ℤ → ShellField d) → ℝ≥0∞}
    (hU : Measurable[sigmaIoc M L' m] U) (hU₁ : ∀ ω, 1 ≤ U ω)
    {p q u : ℝ} (hp : 0 < p) (hq : 0 ≤ q) (hqp : q ≤ p) (hu : p / 2 < u)
    {C : ℝ≥0∞} (hC : (∫⁻ ω, U ω ^ (2 * p) ∂completedLaw M) ≤ C) :
    let T := fun ω ↦ matrixOperatorNorm (soFresh M hk₀ hkk y ω)
    let R := fun ω ↦ ENNReal.ofReal (vecNorm (soRem M hk₀ hkk e' y ω))
    (∫⁻ ω, (U ω ^ p * ENNReal.ofReal (Real.exp ((p - q) * T ω))) ^ (p / u) * R ω ^ p
        ∂completedLaw M) ≤
      C * ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * p * T ω)) * R ω ^ p ∂completedLaw M :=
  so_chain_crude_factor_of_measurable M hk₀ hkk hk y (so_chain_rem_norm_measurable M hk₀ hkk e' y)
    hU hU₁ hp hq hqp hu hC

end AnomalousScaling.SecondOrder
