module

public import SpontaneousStochasticity.LocalBlock.OmittedMatrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Summing the exceptional estimates over a fine partition -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory
open scoped ENNReal

/-- A finite fine partition preserves the probability power (3/8) in
the bound for the omitted expectation. The volume factor of the partition
stays outside the sum. -/
theorem localBlock_omittedMean_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : Finset ι) (G : Set Ω) (hG : MeasurableSet G) (f : Ω → ℝ)
    (hf : Integrable f μ) (P A B : ι → Ω → ℝ≥0∞) (V K ρ : ℝ≥0∞)
    (hP : ∀ l ∈ S, AEMeasurable (P l) μ) (hA : ∀ l ∈ S, AEMeasurable (A l) μ)
    (hB : ∀ l ∈ S, AEMeasurable (B l) μ)
    (hP4 : ∀ l ∈ S, (∫⁻ ω, (P l ω) ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ) ≤ ρ)
    (hA16 : ∀ l ∈ S, (∫⁻ ω, (A l ω) ^ (16 / 3 : ℝ) ∂μ) ^ (3 / 16 : ℝ) ≤ K)
    (hB16 : ∀ l ∈ S, (∫⁻ ω, (B l ω) ^ (16 / 3 : ℝ) ∂μ) ^ (3 / 16 : ℝ) ≤ K)
    (hbound : ∀ᵐ ω ∂μ, ENNReal.ofReal |f ω| ≤ V * ∑ l ∈ S, P l ω * A l ω * B l ω) :
    ENNReal.ofReal |∫ ω, G.indicator f ω ∂μ| ≤
      V * (S.card : ℝ≥0∞) * ρ * K ^ 2 * (μ G) ^ (3 / 8 : ℝ) := by
  let g (l : ι) (ω : Ω) : ℝ≥0∞ := G.indicator (fun x => P l x * A l x * B l x) ω
  have hg (l : ι) (hl : l ∈ S) : AEMeasurable (g l) μ :=
    ((hP l hl).mul (hA l hl) |>.mul (hB l hl)).indicator hG
  have hsum : AEMeasurable (fun ω => ∑ l ∈ S, g l ω) μ :=
    Finset.aemeasurable_fun_sum S hg
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal |G.indicator f ω| ≤ V * ∑ l ∈ S, g l ω := by
    filter_upwards [hbound] with ω hw
    by_cases h : ω ∈ G
    · simpa only [Set.indicator_of_mem h, g] using hw
    · rw [Set.indicator_of_notMem h, abs_zero, ENNReal.ofReal_zero]
      exact bot_le
  calc
    _ ≤ ENNReal.ofReal (∫ ω, ‖G.indicator f ω‖ ∂μ) := by
      apply ENNReal.ofReal_le_ofReal
      simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (μ := μ) (G.indicator f))
    _ = ∫⁻ ω, ENNReal.ofReal |G.indicator f ω| ∂μ := by
      rw [ofReal_integral_norm_eq_lintegral_enorm (hf.indicator hG)]
      simp only [Real.enorm_eq_ofReal_abs]
    _ ≤ ∫⁻ ω, V * ∑ l ∈ S, g l ω ∂μ := lintegral_mono_ae hpt
    _ = V * ∑ l ∈ S, ∫⁻ ω, g l ω ∂μ := by
      rw [lintegral_const_mul'' V hsum, lintegral_finsetSum' S hg]
    _ ≤ V * ∑ l ∈ S, ρ * K * K * (μ G) ^ (3 / 8 : ℝ) := by
      apply mul_le_mul_right
      exact Finset.sum_le_sum fun l hl => (localBlock_omittedPairing_le
        (P l) (A l) (B l) G (hP l hl) (hA l hl) (hB l hl) hG).trans
          (mul_le_mul_left (mul_le_mul' (mul_le_mul' (hP4 l hl) (hA16 l hl)) (hB16 l hl)) _)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, pow_two]
      ac_rfl

end SpontaneousStochasticity.LocalBlock
