module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Upper bounds for the moments of a perturbed unit vector. -/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace AZCondensed.Fresh.Multiplier

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → E}

/-- The two moments are at most one plus a product of the square roots of the
second moment and the scaled exponential moment, times the exponent. -/
theorem max_integral_norm_add_rpow_integral_exp_le {p : ℝ} (hp : 0 ≤ p)
    {η : E} (hη : ‖η‖ = 1) (hX : MemLp X 2 μ)
    (he : Integrable (fun ω ↦ Real.exp (2 * p * ‖X ω‖)) μ) :
    Integrable (fun ω ↦ ‖η + X ω‖ ^ p) μ ∧
    Integrable (fun ω ↦ Real.exp (p * ⟪η, X ω⟫_ℝ)) μ ∧
    max (∫ ω, ‖η + X ω‖ ^ p ∂μ) (∫ ω, Real.exp (p * ⟪η, X ω⟫_ℝ) ∂μ) ≤
      1 + p * Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ) *
        Real.sqrt (∫ ω, Real.exp (2 * p * ‖X ω‖) ∂μ) := by
  let G (ω : Ω) := Real.exp (p * ‖X ω‖)
  have hGc : AEStronglyMeasurable G μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hX.aestronglyMeasurable.norm.const_mul p)
  have hGsq (ω : Ω) : G ω ^ 2 = Real.exp (2 * p * ‖X ω‖) := by
    change Real.exp (p * ‖X ω‖) ^ 2 = _
    rw [pow_two, ← Real.exp_add]
    ring_nf
  have hG₂ : MemLp G 2 μ := (memLp_two_iff_integrable_sq hGc).2 (by simpa only [hGsq] using he)
  have hGi : Integrable G μ := hG₂.integrable (by norm_num)
  have hnorm (ω : Ω) : ‖η + X ω‖ ^ p ≤ G ω := by
    rw [show G ω = (Real.exp ‖X ω‖) ^ p by rw [← Real.exp_mul]; dsimp [G]; ring_nf]
    apply Real.rpow_le_rpow (norm_nonneg _) _ hp
    exact (by simpa only [hη] using norm_add_le η (X ω) : _ ≤ 1 + ‖X ω‖).trans
      (by simpa only [add_comm] using Real.add_one_le_exp ‖X ω‖)
  have hproj (ω : Ω) : Real.exp (p * ⟪η, X ω⟫_ℝ) ≤ G ω := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hp
    rw [← one_mul ‖X ω‖, ← hη]
    exact (le_abs_self _).trans (abs_real_inner_le_norm η (X ω))
  have hi := hX.aestronglyMeasurable
  have hn := hGi.mono_nonneg
    ((Real.continuous_rpow_const hp).comp_aestronglyMeasurable
      (aestronglyMeasurable_const.add hi).norm)
    (.of_forall fun _ ↦ by positivity) (.of_forall hnorm)
  have hj := hGi.mono_nonneg
    (Real.continuous_exp.comp_aestronglyMeasurable
      (((innerSL ℝ η).continuous.comp_aestronglyMeasurable hi).const_mul p))
    (.of_forall fun _ ↦ Real.exp_nonneg _) (.of_forall hproj)
  refine ⟨hn, hj, (max_le (integral_mono hn hGi hnorm) (integral_mono hj hGi hproj)).trans ?_⟩
  have hFG : Integrable (fun ω ↦ ‖X ω‖ * G ω) μ := hX.norm.integrable_mul hG₂
  have hCS : (∫ ω, ‖X ω‖ * G ω ∂μ) ≤
      Real.sqrt (∫ ω, ‖X ω‖ ^ 2 ∂μ) * Real.sqrt (∫ ω, Real.exp (2 * p * ‖X ω‖) ∂μ) := by
    simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow, hGsq] using
      integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := fun ω ↦ ‖X ω‖) (g := G)
        Real.HolderConjugate.two_two
        (.of_forall fun ω ↦ norm_nonneg (X ω)) (.of_forall fun _ ↦ Real.exp_nonneg _)
        (by simpa using hX.norm) (by simpa using hG₂)
  calc
    _ ≤ ∫ ω, 1 + p * (‖X ω‖ * G ω) ∂μ := by
      apply integral_mono hGi ((integrable_const 1).add (hFG.const_mul p))
      intro ω
      have h := Real.add_one_le_exp (-(p * ‖X ω‖))
      rw [Real.exp_neg, ← one_div] at h
      have h' := (le_div_iff₀ (Real.exp_pos (p * ‖X ω‖))).1 h
      dsimp [G]
      linarith only [h', show (-(p * ‖X ω‖) + 1) * Real.exp (p * ‖X ω‖) =
        Real.exp (p * ‖X ω‖) - p * (‖X ω‖ * Real.exp (p * ‖X ω‖)) by ring]
    _ = 1 + p * (∫ ω, ‖X ω‖ * G ω ∂μ) := by
      rw [integral_add (integrable_const 1) (hFG.const_mul p), integral_const_mul]
      simp
    _ ≤ _ := by
      rw [mul_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hCS hp) 1

end AZCondensed.Fresh.Multiplier
