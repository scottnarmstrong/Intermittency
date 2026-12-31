module

public import AnomalousScaling.Proof.Recurrence.Matrix
public import AnomalousScaling.Proof.Recurrence.Sampling
import AnomalousScaling.Fresh.Vector.Moments
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration
import Algsuperdiff.Assumptions.ShellField.J2Observable

/-! # The lagged factor in the linear term

The coarse-slope mean already supplies a factor (γh^4). Together with
(γh^9 ≤ 1), this permits a first-order bound for replacing the lagged factor
by the identity inside the test matrix.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Proof

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Fourth and exponential moments of the lagged deviation control its exponentially weighted
first moment. -/
private theorem recurrence_lagged_exp_weight {δ : Ω → ℝ} (hδ : AEMeasurable δ μ) (hδ0 : ∀ ω, 0 ≤ δ ω)
    {p B A : ℝ} (hp : 2 ≤ p) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hfour : eLpNorm δ 4 μ ^ 2 ≤ ENNReal.ofReal B)
    (hexp : (∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p * δ ω)) ∂μ) ≤ ENNReal.ofReal A) :
    (∫⁻ ω, ENNReal.ofReal (δ ω * Real.exp (2 * (p - 2) * δ ω)) ∂μ) ≤
      ENNReal.ofReal (Real.sqrt B * Real.sqrt A) := by
  let f (ω : Ω) := ENNReal.ofReal (δ ω)
  let g (ω : Ω) := ENNReal.ofReal (Real.exp (2 * (p - 2) * δ ω))
  have hf : AEMeasurable f μ := hδ.ennreal_ofReal
  have hg : AEMeasurable g μ := ((hδ.const_mul _).exp).ennreal_ofReal
  have hH : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hδ₂ : (∫⁻ ω, f ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal (Real.sqrt B) := by
    have hnorm : (∫⁻ ω, f ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = eLpNorm δ 2 μ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hδ.aestronglyMeasurable]
      norm_num
      congr 2
      funext ω
      rw [Real.enorm_eq_ofReal (hδ0 ω)]
    rw [hnorm]
    refine (eLpNorm_le_eLpNorm_of_exponent_le (p := 2) (q := 4) (by norm_num)).trans ?_
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hB (by norm_num)]
    have h := ENNReal.rpow_le_rpow hfour (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h
  have hg₂ : (∫⁻ ω, g ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≤ ENNReal.ofReal (Real.sqrt A) := by
    rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hA (by norm_num)]
    refine ENNReal.rpow_le_rpow ((lintegral_mono fun ω ↦ ?_).trans hexp) (by norm_num)
    dsimp [g]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le (by norm_num), ← Real.exp_mul]
    apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    calc
      _ = (4 * (p - 2)) * δ ω := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hδ0 ω)
  simp_rw [ENNReal.ofReal_mul (hδ0 _)]
  refine (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hH hf hg).trans ?_
  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg B)]
  exact mul_le_mul' hδ₂ hg₂

variable {d : ℕ}

/-- Replacing the lagged factor by the identity inside the deterministic mean-slope pairing. -/
theorem recurrence_lagged_test_replace [NeZero d] {p B A : ℝ} (hp : 2 ≤ p) (hB : 0 ≤ B)
    (hA : 0 ≤ A) {P : Ω → Mat d} {X : Ω → Vec d}
    (hP : AEMeasurable P μ) (hX : AEMeasurable X μ) (hind : IndepFun P X μ)
    (hXp : Integrable (fun ω ↦ vecNorm (X ω) ^ p) μ)
    (hfour : eLpNorm (fun ω ↦ matrixOperatorNorm (P ω - 1)) 4 μ ^ 2 ≤ ENNReal.ofReal B)
    (hexp : (∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p * matrixOperatorNorm (P ω - 1))) ∂μ) ≤
      ENNReal.ofReal A) (K : Mat d) :
    Integrable (fun ω ↦ matInner (recurrenceTest p (X ω) (P ω)) K) μ ∧
    Integrable (fun ω ↦ matInner (recurrenceTest p (X ω) 1) K) μ ∧
    |(∫ ω, matInner (recurrenceTest p (X ω) (P ω)) K ∂μ) -
      (∫ ω, matInner (recurrenceTest p (X ω) 1) K ∂μ)| ≤
      (d : ℝ) * (p - 1) * matrixOperatorNorm K * Real.sqrt B * Real.sqrt A *
        (∫ ω, vecNorm (X ω) ^ p ∂μ) := by
  let δ (T : Mat d) := matrixOperatorNorm (T - 1)
  let W (T : Mat d) := δ T * Real.exp (2 * (p - 2) * δ T)
  let V (x : Vec d) := vecNorm x ^ p
  let U (ω : Ω) := matInner (recurrenceTest p (X ω) (P ω)) K
  let U₀ (ω : Ω) := matInner (recurrenceTest p (X ω) 1) K
  let c : ℝ := (d : ℝ) * (p - 1) * matrixOperatorNorm K
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hc : 0 ≤ c := mul_nonneg (by positivity) (matrixOperatorNorm_nonneg _)
  have hδ : Continuous δ := ShellField.continuous_matrixOperatorNorm.comp (continuous_id.sub continuous_const)
  have hW : Continuous W := hδ.mul (Real.continuous_exp.comp (hδ.const_mul _))
  have hW0 (T : Mat d) : 0 ≤ W T := mul_nonneg (matrixOperatorNorm_nonneg _) (Real.exp_pos _).le
  have hV : Continuous V := AnomalousScaling.Fresh.Vector.continuous_euclideanVecNorm.rpow_const (fun _ ↦ Or.inr hp0)
  have hV0 (x : Vec d) : 0 ≤ V x := Real.rpow_nonneg (vecNorm_nonneg _) _
  have hinner : Continuous (fun T : Mat d ↦ matInner T K) := by
    unfold matInner Matrix.trace Matrix.diag matTranspose
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    fun_prop
  have hU : AEStronglyMeasurable U μ :=
    (hinner.measurable.comp_aemeasurable ((continuous_recurrenceTest hp).measurable.comp_aemeasurable
      (hX.prodMk hP))).aestronglyMeasurable
  have hU₀ : AEStronglyMeasurable U₀ μ :=
    (hinner.measurable.comp_aemeasurable ((continuous_recurrenceTest hp).measurable.comp_aemeasurable
      (hX.prodMk aemeasurable_const))).aestronglyMeasurable
  have haux : (∫⁻ ω, ENNReal.ofReal (W (P ω)) ∂μ) ≤ ENNReal.ofReal (Real.sqrt B * Real.sqrt A) :=
    recurrence_lagged_exp_weight (hδ.measurable.comp_aemeasurable hP)
      (fun _ ↦ matrixOperatorNorm_nonneg _) hp hB hA hfour hexp
  have heprod :
      (∫⁻ ω, ENNReal.ofReal (W (P ω)) * ENNReal.ofReal (V (X ω)) ∂μ) =
      (∫⁻ ω, ENNReal.ofReal (W (P ω)) ∂μ) * (∫⁻ ω, ENNReal.ofReal (V (X ω)) ∂μ) :=
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
      ((hW.measurable.comp_aemeasurable hP).ennreal_ofReal)
      ((hV.measurable.comp_aemeasurable hX).ennreal_ofReal)
      (hind.comp hW.measurable.ennreal_ofReal hV.measurable.ennreal_ofReal)
  have hWint : Integrable (fun ω ↦ W (P ω) * V (X ω)) μ := by
    refine ⟨(hW.measurable.comp_aemeasurable hP).aestronglyMeasurable.mul hXp.1,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω ↦ mul_nonneg (hW0 _) (hV0 _))).2 ?_⟩
    simp_rw [ENNReal.ofReal_mul (hW0 _)]
    rw [heprod,
      ← ofReal_integral_eq_lintegral_ofReal hXp (ae_of_all _ fun ω ↦ hV0 (X ω))]
    exact (mul_le_mul' haux le_rfl).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hWbound : (∫ ω, W (P ω) * V (X ω) ∂μ) ≤
      Real.sqrt B * Real.sqrt A * (∫ ω, V (X ω) ∂μ) := by
    have hn : 0 ≤ (∫ ω, V (X ω) ∂μ) := integral_nonneg fun ω ↦ hV0 (X ω)
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hn)).mp
    rw [ofReal_integral_eq_lintegral_ofReal hWint (ae_of_all _ fun _ ↦ mul_nonneg (hW0 _) (hV0 _))]
    simp_rw [ENNReal.ofReal_mul (hW0 _)]
    rw [heprod,
      ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal hXp (ae_of_all _ fun ω ↦ hV0 (X ω))]
    exact mul_le_mul' haux le_rfl
  have hpoint₀ (ω : Ω) : |U₀ ω| ≤ ((d : ℝ) * matrixOperatorNorm K) * V (X ω) := by
    refine (recurrence_abs_matInner_le _ _).trans ?_
    have h := recurrenceTest_norm_le hp (X ω) (1 : Mat d)
    rw [sub_self, matrixOperatorNorm_zero, mul_zero, Real.exp_zero, one_mul] at h
    calc
      _ ≤ (d : ℝ) * V (X ω) * matrixOperatorNorm K := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
          (matrixOperatorNorm_nonneg _)
      _ = _ := by ring
  have hpoint (ω : Ω) : |U ω - U₀ ω| ≤ c * (W (P ω) * V (X ω)) := by
    have he : U ω - U₀ ω =
        matInner (recurrenceTest p (X ω) (P ω) - recurrenceTest p (X ω) 1) K := by
      simp only [U, U₀, matInner, matTranspose, Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]
    rw [he]
    refine (recurrence_abs_matInner_le _ _).trans ?_
    have h := recurrenceTest_sub_norm_le hp (X ω) (P ω) 1
    rw [← two_mul, show (p - 2) * (2 * matrixOperatorNorm (P ω - 1)) =
      2 * (p - 2) * matrixOperatorNorm (P ω - 1) by ring] at h
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
      (matrixOperatorNorm_nonneg _)).trans_eq ?_
    dsimp [c, W, V, δ]
    ring
  have hint₀ : Integrable U₀ μ :=
    (hXp.const_mul _).mono' hU₀ (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact hpoint₀ ω)
  have hintD : Integrable (fun ω ↦ U ω - U₀ ω) μ :=
    (hWint.const_mul c).mono' (hU.sub hU₀) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      exact hpoint ω)
  have hint : Integrable U μ := by
    have hh : Integrable (fun ω ↦ U ω - U₀ ω + U₀ ω) μ := hintD.add hint₀
    simpa only [sub_add_cancel] using hh
  refine ⟨hint, hint₀, ?_⟩
  change |(∫ ω, U ω ∂μ) - ∫ ω, U₀ ω ∂μ| ≤ _
  rw [← integral_sub hint hint₀]
  refine abs_integral_le_integral_abs.trans ((integral_mono hintD.abs (hWint.const_mul c) hpoint).trans ?_)
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hWbound hc).trans_eq (by simp only [c, V, mul_assoc])

end AnomalousScaling.Proof
