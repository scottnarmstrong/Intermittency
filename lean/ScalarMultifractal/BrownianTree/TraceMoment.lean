module

public import MatrixChaos.Frozen.Defs.brownianSL
import Mathlib.Analysis.MeanInequalitiesPow
import MatrixChaos.Frozen.chatAExp_eq
import MatrixChaos.Frozen.hasLaw_log_norm_brownianSL
import ScalarMultifractal.SigmaOne.Law.Upper

/-! # The fractional trace moment of the matrix Brownian motion

Source: *The multifractal structure*, `sections/05-dimension.tex:222-224`. For `q ∈ (0, 1)`,
`E[(tr e^{-Λ} F_Λᵗ F_Λ)^q] ≤ ∑_a E[(e^{-Λ}|F_Λ e_a|²)^q] = d exp(-2Λ q(1-q)/(d+2))`. -/

public section

open MeasureTheory ProbabilityTheory Matrix MatrixChaos
open scoped NNReal

namespace ScalarMultifractal.BrownianTree

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}

private theorem trace_gram_eq (c : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    trace (c • (Aᵀ * A)) = ∑ a, c * euclidNorm (A *ᵥ Pi.single a 1) ^ 2 := by
  rw [trace_smul, smul_eq_mul, trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [SigmaOne.Law.euclidNorm_sq_eq_dotProduct, mulVec_single_one]
  rfl

/-- `E[((tr e^{-Λ} F_Λᵗ F_Λ)₊)^q] ≤ d e^{-2Λ q(1-q)/(d+2)}` for `q ∈ (0, 1)`, `Λ ≥ 0`. -/
theorem integral_trace_brownianSL_rpow_le (hd : 2 ≤ d) (hG : IsSlBrownian P G (1 / 2) (1 / 2))
    {q : ℝ} (hq : 0 < q) (hq1 : q < 1) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∫ ω, max (trace (Real.exp (-Λ) • ((brownianSL hG Λ.toNNReal ω)ᵀ *
        brownianSL hG Λ.toNNReal ω))) 0 ^ q ∂P ≤
      d * Real.exp (-(2 * Λ / (d + 2) * q * (1 - q))) := by
  have hnn (v : Fin d → ℝ) : 0 ≤ euclidNorm v := Real.sqrt_nonneg _
  have hlaw (a : Fin d) := (hasLaw_log_norm_brownianSL hd hG
    (e := Pi.single a 1) (by simp) Λ.toNNReal).2 (2 * q)
  have hterm (A : Matrix (Fin d) (Fin d) ℝ) (a : Fin d) :
      (Real.exp (-Λ) * euclidNorm (A *ᵥ Pi.single a 1) ^ 2) ^ q =
        Real.exp (-Λ * q) * euclidNorm (A *ᵥ Pi.single a 1) ^ (2 * q) := by
    rw [Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
      ← Real.rpow_natCast_mul (hnn _), Nat.cast_ofNat]
  have hpt (ω : Ω) : max (trace (Real.exp (-Λ) • ((brownianSL hG Λ.toNNReal ω)ᵀ *
        brownianSL hG Λ.toNNReal ω))) 0 ^ q ≤ ∑ a, Real.exp (-Λ * q) *
          euclidNorm (brownianSL hG Λ.toNNReal ω *ᵥ Pi.single a 1) ^ (2 * q) := by
    have h0 (a : Fin d) : 0 ≤ Real.exp (-Λ) *
        euclidNorm (brownianSL hG Λ.toNNReal ω *ᵥ Pi.single a 1) ^ 2 := by positivity
    rw [trace_gram_eq, max_eq_left (Finset.sum_nonneg fun a _ ↦ h0 a)]
    simp only [← hterm]
    exact Finset.le_sum_of_subadditive_on_pred (fun x : ℝ ↦ x ^ q) (fun x ↦ 0 ≤ x)
      (Real.zero_rpow hq.ne').le (fun _ _ hx hy ↦ Real.rpow_add_le_add_rpow hx hy hq.le hq1.le)
      (fun _ _ ↦ add_nonneg) _ fun a _ ↦ h0 a
  refine (integral_mono_of_nonneg (.of_forall fun ω ↦ Real.rpow_nonneg (le_max_right _ _) _)
    (integrable_finsetSum _ fun a _ ↦ (hlaw a).1.const_mul _) (.of_forall hpt)).trans_eq ?_
  rw [integral_finsetSum _ fun a _ ↦ (hlaw a).1.const_mul _]
  simp only [integral_const_mul, fun a ↦ (hlaw a).2, ← Real.exp_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  congr 2
  rw [chatAExp_eq hd, Real.coe_toNNReal _ hΛ]
  field_simp
  ring

end ScalarMultifractal.BrownianTree
