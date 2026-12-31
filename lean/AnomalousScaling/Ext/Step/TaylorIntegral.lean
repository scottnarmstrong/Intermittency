module

public import AnomalousScaling.Ext.Step.Pointwise
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import AnomalousScaling.Ext.Step.Moments
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Integrated localized Taylor estimate

*The multifractal structure*, §6.1, Step 2. The measure can include the normalized cell average.
-/

public section

open MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace AnomalousScaling.Step

open AnomalousScaling.Proof

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

private theorem step_integral_norm_comparison {f g : Ω → ℝ} (hf : Measurable f)
    (hg : Integrable g μ) (h : ∀ᵐ ω ∂μ, |f ω| ≤ g ω) :
    Integrable f μ ∧ (∫ ω, |f ω| ∂μ) ≤ ∫ ω, g ω ∂μ := by
  have hi := hg.mono' hf.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using h)
  exact ⟨hi, integral_mono_ae hi.abs hg h⟩

omit [InnerProductSpace ℝ E] in
private theorem step_tail_control {p γ C S : ℝ} (hp : 1 ≤ p)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hC : 0 ≤ C) (hS : 0 ≤ S)
    {η z r s : Ω → E} {σ : Ω → ℝ≥0} {B : Set Ω}
    (hη : Measurable η) (hz : Measurable z) (hr : Measurable r) (hs : Measurable s)
    (hσ : Measurable σ) (hB : MeasurableSet B)
    (hs_le : ∀ ω, ‖s ω‖ ≤ ‖η ω‖ * (σ ω : ℝ))
    (hZ : Integrable (fun ω ↦ ‖z ω‖ ^ p) μ ∧ (∫ ω, ‖z ω‖ ^ p ∂μ) ≤ C * S)
    (hζ : Integrable (fun ω ↦ ‖z ω + r ω‖ ^ p) μ ∧ (∫ ω, ‖z ω + r ω‖ ^ p ∂μ) ≤ 4 * C * S)
    (hEp : Integrable (fun ω ↦ ‖η ω‖ ^ p * (σ ω : ℝ) ^ (2 * p)) μ ∧
        (∫ ω, ‖η ω‖ ^ p * (σ ω : ℝ) ^ (2 * p) ∂μ) ≤ C * γ ^ p * S)
    (hEB : IntegrableOn (fun ω ↦ ‖η ω‖ ^ p) B μ ∧
      (∫ ω in B, ‖η ω‖ ^ p ∂μ) ≤ C * γ ^ p * S) :
    let T (ω : Ω) := (‖z ω + r ω‖ ^ (p - 1) * ‖s ω‖ + ‖s ω‖ ^ p) +
      (‖z ω‖ ^ (p - 1) * ‖s ω‖ + ‖s ω‖ ^ p)
    IntegrableOn T B μ ∧ (∫ ω in B, T ω ∂μ) ≤ 16 * C * γ * S := by
  intro T
  have hp₀ : 0 ≤ p := by linarith
  have hTail := step_tail_moment_of_relative_bounds hp hγ hC hS
    (Real.rpow_nonneg hγ.le p) hB hη.nnnorm hσ hEB hEp
  have hs_pow (ω : Ω) : ‖s ω‖ ^ p ≤ ‖η ω‖ ^ p * (σ ω : ℝ) ^ p := by
    rw [← Real.mul_rpow (norm_nonneg _) (NNReal.coe_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (hs_le ω) hp₀
  have hSB : IntegrableOn (fun ω ↦ ‖s ω‖ ^ p) B μ ∧
      (∫ ω in B, ‖s ω‖ ^ p ∂μ) ≤ C * γ ^ p * S := by
    have hi : IntegrableOn (fun ω ↦ ‖s ω‖ ^ p) B μ := hTail.1.mono'
      (hs.norm.pow_const _).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact hs_pow ω)
    refine ⟨hi, (integral_mono hi hTail.1 hs_pow).trans (hTail.2.trans_eq ?_)⟩
    rw [← Real.rpow_mul hγ.le, mul_one_div, mul_assoc C, ← Real.rpow_add hγ, add_halves]
  have hTailCost {v : Ω → E} (hv : Measurable v)
      (hvP : Integrable (fun ω ↦ ‖v ω‖ ^ p) μ)
      (hvB : (∫ ω, ‖v ω‖ ^ p ∂μ) ≤ 4 * C * S) :=
    step_final_moment_of_relative_bounds (μ := μ.restrict B) hp hγ hγ₁
      (show 0 ≤ 4 * C by positivity) hS hv.nnnorm hs.nnnorm
      ⟨hvP.integrableOn, (setIntegral_le_integral hvP
        (ae_of_all _ fun ω ↦ Real.rpow_nonneg (norm_nonneg (v ω)) _)).trans hvB⟩
      ⟨hSB.1, hSB.2.trans (by gcongr; linarith)⟩
  have hTζ := hTailCost (hz.add hr) hζ.1 hζ.2
  have hTz := hTailCost hz hZ.1 (hZ.2.trans (by gcongr; linarith))
  simp only [coe_nnnorm, Pi.add_apply] at hTζ hTz
  refine ⟨hTζ.1.add hTz.1, ?_⟩
  dsimp only [T]
  rw [integral_add hTζ.1 hTz.1]
  linarith only [hTζ.2, hTz.2]


omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem step_cutoff_partition {p χ σ : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (η z r s : E) (hσ : 0 ≤ σ) (hχ₀ : 0 ≤ χ) (hχ₁ : χ ≤ 1)
    (bad : Prop) [Decidable bad] (hnear : ¬bad → χ = 1 ∧ ‖η‖ / 2 ≤ ‖z‖)
    (hs_le : ‖s‖ ≤ ‖η‖ * σ) :
    let G := 80 * (‖η‖ ^ p * σ ^ (2 : ℝ)) + 16 * (‖η‖ ^ (p - 1) * ‖r‖ * σ) +
      40 * (‖r‖ ^ p * (σ + σ ^ p))
    let T := (‖z + r‖ ^ (p - 1) * ‖s‖ + ‖s‖ ^ p) + (‖z‖ ^ (p - 1) * ‖s‖ + ‖s‖ ^ p)
    |‖z + r + s‖ ^ p - ‖z + r‖ ^ p -
        p * χ * inner ℝ (recurrenceVectorPower p z) s| ≤
        G + 2 * (if bad then T else 0) := by
    intro G T
    have hG₀ : 0 ≤ G := by dsimp [G]; positivity
    by_cases h : bad
    · rw [ite_eq_left h]
      have hχp : χ * ‖z‖ ^ (p - 1) ≤ ‖z‖ ^ (p - 1) :=
        mul_le_of_le_one_left (by positivity) (hχ₁)
      refine (abs_step_cutoff_error_le hp hp₂ (hχ₀) _ _ _).trans ?_
      dsimp only [T]
      have hχs := mul_le_mul_of_nonneg_right hχp (norm_nonneg s)
      rw [add_mul]
      linarith only [hχs, hG₀, Real.rpow_nonneg (norm_nonneg s) p]
    · rw [ite_eq_right h, mul_zero, add_zero, (hnear h).1, mul_one]
      by_cases h' : ‖r‖ ≤ ‖z‖ / 2
      · refine (abs_step_cutoff_error_small hp hp₂ _ _ _ _ hσ
          (hnear h).2 h' hs_le).trans ?_
        dsimp only [G]
        rw [Real.rpow_two]
        simp only [mul_assoc]
        exact le_add_of_nonneg_right (by positivity)
      · refine (abs_step_cutoff_error_large hp hp₂ _ _ _ _ hσ
          (hnear h).2 (le_of_not_ge h') hs_le).trans ?_
        dsimp only [G]
        simp only [mul_assoc]
        exact le_add_of_nonneg_left (show 0 ≤ 80 * (‖η‖ ^ p * σ ^ (2 : ℝ)) +
          16 * (‖η‖ ^ (p - 1) * (‖r‖ * σ)) by positivity)

/-- Step 2 from the relative moments and the restricted base moment furnished by
independence of the exceptional event. -/
theorem step_taylor_integral_of_relative_bounds {p γ C S : ℝ} (hp : 1 ≤ p) (hp₂ : p ≤ 2)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hC : 0 ≤ C) (hS : 0 ≤ S)
    {η z r s w : Ω → E} {σ : Ω → ℝ≥0} {χ : Ω → ℝ} {B : Set Ω}
    (hη : Measurable η) (hz : Measurable z) (hr : Measurable r) (hs : Measurable s)
    (hw : Measurable w) (hσ : Measurable σ) (hχ : Measurable χ) (hB : MeasurableSet B)
    (hχ₀ : ∀ ω, 0 ≤ χ ω) (hχ₁ : ∀ ω, χ ω ≤ 1)
    (hnear : ∀ ω ∉ B, χ ω = 1 ∧ ‖η ω‖ / 2 ≤ ‖z ω‖)
    (hs_le : ∀ ω, ‖s ω‖ ≤ ‖η ω‖ * (σ ω : ℝ))
    (hZ : Integrable (fun ω ↦ ‖z ω‖ ^ p) μ ∧ (∫ ω, ‖z ω‖ ^ p ∂μ) ≤ C * S)
    (hR : ∀ k ∈ ({0, 1, p} : Set ℝ),
      Integrable (fun ω ↦ ‖r ω‖ ^ p * (σ ω : ℝ) ^ k) μ ∧
        (∫ ω, ‖r ω‖ ^ p * (σ ω : ℝ) ^ k ∂μ) ≤ C * γ ^ ((p + k) / 2) * S)
    (hE : ∀ v : ℝ, 0 < v → v ≤ 2 * p →
      Integrable (fun ω ↦ ‖η ω‖ ^ p * (σ ω : ℝ) ^ v) μ ∧
        (∫ ω, ‖η ω‖ ^ p * (σ ω : ℝ) ^ v ∂μ) ≤ C * γ ^ (v / 2) * S)
    (hW : Integrable (fun ω ↦ ‖w ω‖ ^ p) μ ∧
      (∫ ω, ‖w ω‖ ^ p ∂μ) ≤ C * γ ^ p * S)
    (hEB : IntegrableOn (fun ω ↦ ‖η ω‖ ^ p) B μ ∧
      (∫ ω in B, ‖η ω‖ ^ p ∂μ) ≤ C * γ ^ p * S) :
    let F (ω : Ω) := ‖z ω + r ω + s ω + w ω‖ ^ p - ‖z ω + r ω‖ ^ p -
      p * χ ω * inner ℝ (recurrenceVectorPower p (z ω)) (s ω)
    Integrable F μ ∧ |∫ ω, F ω ∂μ| ≤ 248 * C * γ * S := by
  classical
  intro F
  have hRp0 := hR 0 (by simp)
  have hRp1 := hR 1 (by simp)
  have hRpp := hR p (by simp)
  simp only [Real.rpow_zero, mul_one, add_zero] at hRp0
  simp only [Real.rpow_one] at hRp1
  have hEp1 := hE 1 (by norm_num) (by linarith)
  simp only [Real.rpow_one] at hEp1
  have hEp2 := hE 2 (by norm_num) (by linarith)
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one] at hEp2
  have hEpp := hE p (by linarith) (by linarith)
  obtain ⟨hζ, hV⟩ := step_updated_moments_of_relative_bounds (η := fun ω ↦ ‖η ω‖₊) (σ := σ) hp hp₂ hγ hγ₁ hC hS
    hz.aestronglyMeasurable hr.aestronglyMeasurable hs.aestronglyMeasurable
    (ae_of_all _ hs_le) hZ hRp0 hEpp
  have hM := step_mixed_moment_of_relative_bounds hp hγ hC hS
    hr.nnnorm hη.nnnorm hσ hRp1 hEp1
  simp only [coe_nnnorm] at hM
  have hL := step_large_moment_of_relative_bounds (r := fun ω ↦ ‖r ω‖₊) (σ := σ) hp hγ hγ₁ hC hS hRp1 hRpp
  simp only [coe_nnnorm] at hL
  have hFinal := step_final_moment_of_relative_bounds hp hγ hγ₁
    (show 0 ≤ 10 * C by positivity) hS (((hz.add hr).add hs).nnnorm) hw.nnnorm hV
    ⟨hW.1, hW.2.trans (by gcongr; linarith)⟩
  simp only [coe_nnnorm, Pi.add_apply] at hFinal
  obtain ⟨hT, hTi⟩ := step_tail_control hp hγ hγ₁ hC hS hη hz hr hs hσ hB hs_le hZ hζ
    (by simpa only [show (2 * p) / 2 = p by ring] using
      hE (2 * p) (by linarith) le_rfl) hEB
  let G (ω : Ω) := 80 * (‖η ω‖ ^ p * (σ ω : ℝ) ^ (2 : ℝ)) +
    16 * (‖η ω‖ ^ (p - 1) * ‖r ω‖ * σ ω) +
    40 * (‖r ω‖ ^ p * ((σ ω : ℝ) + (σ ω : ℝ) ^ p))
  have hG : Integrable G μ := ((hEp2.1.const_mul 80).add (hM.1.const_mul 16)).add
    (hL.1.const_mul 40)
  have hGi : (∫ ω, G ω ∂μ) ≤ 176 * C * γ * S := by
    have h₁ := integral_add (hEp2.1.const_mul 80) (hM.1.const_mul 16)
    have h₂ := integral_add ((hEp2.1.const_mul 80).add (hM.1.const_mul 16)) (hL.1.const_mul 40)
    simp only [Pi.add_apply, integral_const_mul] at h₁ h₂
    dsimp only [G]
    rw [h₂, h₁]
    linarith only [hEp2.2, hM.2, hL.2]
  let T (ω : Ω) := (‖z ω + r ω‖ ^ (p - 1) * ‖s ω‖ + ‖s ω‖ ^ p) +
    (‖z ω‖ ^ (p - 1) * ‖s ω‖ + ‖s ω‖ ^ p)
  let W (ω : Ω) := ‖z ω + r ω + s ω‖ ^ (p - 1) * ‖w ω‖ + ‖w ω‖ ^ p
  have hχz : Measurable (fun ω ↦ recurrenceVectorPower p (z ω)) := by
    simp only [recurrenceVectorPower]
    exact (hz.norm.pow_const _).smul hz
  have hF : Measurable F := (((((hz.add hr).add hs).add hw).norm.pow_const _).sub
    ((hz.add hr).norm.pow_const _)).sub ((measurable_const.mul hχ).mul (hχz.inner hs))
  have hFinalPt (ω : Ω) :
      |‖z ω + r ω + s ω + w ω‖ ^ p - ‖z ω + r ω + s ω‖ ^ p| ≤ 2 * W ω := by
    simpa only [zero_mul, mul_zero, add_zero, sub_zero, W] using
      abs_step_cutoff_error_le hp hp₂ (χ := 0) le_rfl _ (z ω) (w ω)
  have hCost : Integrable (fun ω ↦ G ω + 2 * B.indicator T ω + 2 * W ω) μ :=
    (hG.add ((hT.integrable_indicator hB).const_mul 2)).add (hFinal.1.const_mul 2)
  have hBound := step_integral_norm_comparison hF hCost (ae_of_all _ fun ω ↦ by
    dsimp only [F]
    rw [show ‖z ω + r ω + s ω + w ω‖ ^ p - ‖z ω + r ω‖ ^ p -
      p * χ ω * inner ℝ (recurrenceVectorPower p (z ω)) (s ω) =
      (‖z ω + r ω + s ω‖ ^ p - ‖z ω + r ω‖ ^ p -
        p * χ ω * inner ℝ (recurrenceVectorPower p (z ω)) (s ω)) +
        (‖z ω + r ω + s ω + w ω‖ ^ p - ‖z ω + r ω + s ω‖ ^ p) by ring]
    have h := step_cutoff_partition hp hp₂ (η ω) (z ω) (r ω) (s ω) (NNReal.coe_nonneg _)
      (hχ₀ ω) (hχ₁ ω) (ω ∈ B) (hnear ω) (hs_le ω)
    change _ ≤ G ω + 2 * (if ω ∈ B then T ω else 0) at h
    exact (abs_add_le _ _).trans (add_le_add (by simpa only [Set.indicator] using h) (hFinalPt ω)))
  refine ⟨hBound.1, abs_integral_le_integral_abs.trans (hBound.2.trans ?_)⟩
  have h₂ := integral_add (hG.add ((hT.integrable_indicator hB).const_mul 2)) (hFinal.1.const_mul 2)
  simp only [Pi.add_apply, integral_const_mul] at h₂
  rw [h₂]
  rw [integral_add hG ((hT.integrable_indicator hB).const_mul 2)]
  simp only [integral_const_mul, integral_indicator hB]
  linarith only [hGi, hTi, hFinal.2]

end AnomalousScaling.Step
