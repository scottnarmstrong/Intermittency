module

public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! # Recombining cell averages over a finite coloring -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory
open scoped ENNReal

/-- A bound on the fourth norm of each nonempty color average bounds the
full average. The weights are exactly the fractions of cells in their
respective classes. -/
theorem localBlock_colorAverage_eLpNorm {Ω ι κ : Type*} [MeasurableSpace Ω]
    [DecidableEq κ] (μ : Measure Ω) (S : Finset ι) (color : ι → κ) (f : ι → Ω → ℝ)
    (K : ℝ≥0∞)
    (h : ∀ c ∈ S.image color,
      eLpNorm (fun ω => (∑ i ∈ S.filter (fun i => color i = c), f i ω) /
        ((S.filter (fun i => color i = c)).card : ℝ)) 4 μ ≤ K) :
    eLpNorm (fun ω => (∑ i ∈ S, f i ω) / (S.card : ℝ)) 4 μ ≤ K := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have h₀ : (fun ω => (∑ i ∈ (∅ : Finset ι), f i ω) / (((∅ : Finset ι).card) : ℝ)) = 0 := by
      funext ω
      simp
    rw [h₀, eLpNorm_zero]
    exact bot_le
  let T := S.image color
  let U (c : κ) := S.filter fun i => color i = c
  let g (c : κ) (ω : Ω) := (∑ i ∈ U c, f i ω) / ((U c).card : ℝ)
  let w (c : κ) := ((U c).card : ℝ) / (S.card : ℝ)
  have hcard : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hw (c : κ) : 0 ≤ w c := by dsimp only [w]; positivity
  have hn (c : κ) (hc : c ∈ T) : (0 : ℝ) < (U c).card := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
    have hpos : 0 < (U (color i)).card := Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩
    exact_mod_cast hpos
  have hf : (fun ω => (∑ i ∈ S, f i ω) / (S.card : ℝ)) = ∑ c ∈ T, w c • g c := by
    funext ω
    rw [Finset.sum_apply]
    have he (c : κ) (hc : c ∈ T) :
        (w c • g c) ω = (∑ i ∈ U c, f i ω) / (S.card : ℝ) := by
      dsimp only [w, g, Pi.smul_apply, smul_eq_mul]
      field_simp [(hn c hc).ne', hcard.ne']
    rw [Finset.sum_congr rfl he, ← Finset.sum_div]
    congr 1
    exact (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem color hi) (fun i => f i ω)).symm
  have hW : ∑ c ∈ T, w c = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    have hc : ∑ c ∈ T, ((U c).card : ℝ) = S.card := by
      simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
        (Finset.sum_fiberwise_of_maps_to (g := color) (f := fun _ => (1 : ℝ))
          (fun i hi => Finset.mem_image_of_mem color hi))
    rw [hc, div_self hcard.ne']
  rw [hf]
  refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans ?_
  calc
    _ ≤ ∑ c ∈ T, ENNReal.ofReal (w c) * K := by
      apply Finset.sum_le_sum
      intro c hc
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (hw c)]
      exact mul_le_mul_right (h c hc) _
    _ = _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun c _ => hw c), hW,
        ENNReal.ofReal_one, one_mul]

end SpontaneousStochasticity.LocalBlock
