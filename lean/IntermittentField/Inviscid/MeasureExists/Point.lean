module

public import IntermittentField.Inviscid.MeasureExists.Basic
public import IntermittentField.Inviscid.MeasureExists.Pre
import IntermittentField.Inviscid.Measure.Total

/-!
# The pointwise bound of Step 5 (Theorem 3.1(d), 07:281)

For `F` continuous, `g` an approximant with `|F - g| ≤ δ + K 1_N` on `D`, and `μ ω` a positive
semidefinite matrix measure carried by `D`:
`‖∫F dMg^ν - ∫F dμ‖ ≤ ‖∫g dMg^ν - ∫g dμ‖ + d²(δ τ^ν(D̄) + K τ^ν(N)) + d²(δ tr μ(D) + K tr μ(N))`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Metric Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- **The pointwise bound** of Step 5, in the form used for the `L^p` estimate. -/
theorem ivmex_pointwise (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    {μ : VectorMeasure (Vec d) (Mat d)} (hpsd : ∀ E, MeasurableSet E → (μ E).PosSemidef)
    (hcar : ∀ E, MeasurableSet E → μ E = μ (E ∩ ball (0 : Vec d) (1 / 2)))
    {F g : Vec d → ℝ} (hF : Continuous F) (hg : Continuous g) {δ K : ℝ} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    {N : Set (Vec d)} (hN : MeasurableSet N)
    (hh : ∀ x ∈ ball (0 : Vec d) (1 / 2), |F x - g x| ≤ δ + K * N.indicator 1 x) :
    ENNReal.ofReal (matrixOperatorNorm (ivmeasC_A M ν ω F - ∫ᵛ x, F x ∂•μ)) ≤
      ENNReal.ofReal (matrixOperatorNorm (ivmeasC_A M ν ω g - ∫ᵛ x, g x ∂•μ)) +
      ((d : ℝ≥0∞) ^ 2 * ENNReal.ofReal δ) * (ENNReal.ofReal d * ENNReal.ofReal (ivpre_R M ν ω) ^ 2) +
      ((d : ℝ≥0∞) ^ 2 * ENNReal.ofReal δ) * ENNReal.ofReal (μ Set.univ).trace +
      ((d : ℝ≥0∞) ^ 2 * ENNReal.ofReal K) * ENNReal.ofReal (μ N).trace +
      ((d : ℝ≥0∞) ^ 2 * ENNReal.ofReal K) * ivmeasA_tau M ν ω N := by
  set U := fun h : Vec d → ℝ ↦ ivmeasC_A M ν ω h with hU
  have e : ivmeasC_A M ν ω F - ∫ᵛ x, F x ∂•μ = (U (fun x ↦ F x - g x) +
      (ivmeasC_A M ν ω g - ∫ᵛ x, g x ∂•μ)) + ∫ᵛ x, (g x - F x) ∂•μ := by
    rw [hU]; dsimp only
    rw [ivmex_A_sub M ν ω hF hg, ivmex_integral_sub (isCompact_closedBall _ _) (ivmex_carried_closedBall hcar) hg hF]
    abel
  have h3 := ivmex_op_add₃ (U (fun x ↦ F x - g x)) (ivmeasC_A M ν ω g - ∫ᵛ x, g x ∂•μ) (∫ᵛ x, (g x - F x) ∂•μ)
  have hp1 : ENNReal.ofReal (matrixOperatorNorm (U (fun x ↦ F x - g x))) ≤ (d : ℝ≥0∞) ^ 2 *
      (ENNReal.ofReal δ * ivmeasA_tau M ν ω Set.univ + ENNReal.ofReal K * ivmeasA_tau M ν ω N) :=
    ivmex_pre_le M ν ω hδ hK hN hh
  have hp3 : ENNReal.ofReal (matrixOperatorNorm (∫ᵛ x, (g x - F x) ∂•μ)) ≤ (d : ℝ≥0∞) ^ 2 *
      (ENNReal.ofReal δ * ENNReal.ofReal (μ Set.univ).trace + ENNReal.ofReal K * ENNReal.ofReal (μ N).trace) :=
    ivmex_integral_le μ hpsd measurableSet_ball hcar hδ hK hN fun x hx ↦ by
      rw [abs_sub_comm]; exact hh x hx
  have hτ : ivmeasA_tau M ν ω Set.univ ≤ ENNReal.ofReal d * ENNReal.ofReal (ivpre_R M ν ω) ^ 2 := by
    refine (ivmeasA_tau_le M ν ω _).trans_eq ?_
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg d), ENNReal.ofReal_pow (zero_le_one.trans (ivpre_one_le_R M ν ω))]
  rw [e]
  refine (ENNReal.ofReal_le_ofReal h3).trans ?_
  rw [ENNReal.ofReal_add (add_nonneg (matrixOperatorNorm_nonneg _) (matrixOperatorNorm_nonneg _)) (matrixOperatorNorm_nonneg _), ENNReal.ofReal_add
    (matrixOperatorNorm_nonneg _) (matrixOperatorNorm_nonneg _)]
  calc _ ≤ ((d : ℝ≥0∞) ^ 2 * (ENNReal.ofReal δ * ivmeasA_tau M ν ω Set.univ + ENNReal.ofReal K * ivmeasA_tau M ν ω N)) +
        ENNReal.ofReal (matrixOperatorNorm (ivmeasC_A M ν ω g - ∫ᵛ x, g x ∂•μ)) +
        ((d : ℝ≥0∞) ^ 2 * (ENNReal.ofReal δ * ENNReal.ofReal (μ Set.univ).trace +
          ENNReal.ofReal K * ENNReal.ofReal (μ N).trace)) := by gcongr
    _ ≤ _ := by
        have := hτ
        calc _ ≤ ((d : ℝ≥0∞) ^ 2 * (ENNReal.ofReal δ * (ENNReal.ofReal d * ENNReal.ofReal (ivpre_R M ν ω) ^ 2) +
              ENNReal.ofReal K * ivmeasA_tau M ν ω N)) +
            ENNReal.ofReal (matrixOperatorNorm (ivmeasC_A M ν ω g - ∫ᵛ x, g x ∂•μ)) +
            ((d : ℝ≥0∞) ^ 2 * (ENNReal.ofReal δ * ENNReal.ofReal (μ Set.univ).trace +
              ENNReal.ofReal K * ENNReal.ofReal (μ N).trace)) := by gcongr
          _ = _ := by ring

end IntermittentField
