module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-! # Recombining operator-norm moments with the exact color weights -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory
open scoped ENNReal

private theorem localBlock_color_weighted_sum {Ω ι κ E : Type*}
    [DecidableEq κ] [AddCommGroup E] [Module ℝ E]
    (S : Finset ι) (hS : 0 < S.card) (color : ι → κ) (M : ι → Ω → E) :
    let U (r : κ) := S.filter fun a => color a = r
    let V (r : κ) (ω : Ω) := (((U r).card : ℝ)⁻¹) • (∑ a ∈ U r, M a ω)
    let F (ω : Ω) := ((S.card : ℝ)⁻¹) • (∑ a ∈ S, M a ω)
    let W := S.image color
    let w (r : κ) := ((U r).card : ℝ) / (S.card : ℝ)
    (∑ r ∈ W, w r) = 1 ∧ (∀ r ∈ W, 0 ≤ w r) ∧
      ∀ ω, F ω = ∑ r ∈ W, w r • V r ω := by
  intro U V F
  let W := S.image color
  let w (r : κ) := ((U r).card : ℝ) / (S.card : ℝ)
  have hS' : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hw (r : κ) : 0 ≤ w r := by dsimp only [w]; positivity
  have hW : ∑ r ∈ W, w r = 1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    have hh : ∑ r ∈ W, ((U r).card : ℝ) = S.card := by
      simpa only [U, Finset.sum_const, nsmul_eq_mul, mul_one] using
        (Finset.sum_fiberwise_of_maps_to (g := color) (f := fun _ => (1 : ℝ))
          (fun a ha => Finset.mem_image_of_mem color ha))
    rw [hh, div_self hS'.ne']
  refine ⟨?_, ?_, ?_⟩
  · exact hW
  · exact fun r _ => hw r
  · have hF (ω : Ω) : F ω = ∑ r ∈ W, w r • V r ω := by
      have hterm (r : κ) (hr : r ∈ W) :
          w r • V r ω = ((S.card : ℝ)⁻¹) • (∑ a ∈ U r, M a ω) := by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hr
        have hU : (0 : ℝ) < (U (color a)).card := by
          have haU : a ∈ U (color a) := Finset.mem_filter.2 ⟨ha, rfl⟩
          exact_mod_cast Finset.card_pos.mpr ⟨a, haU⟩
        dsimp only [V, w]
        rw [smul_smul, show ((U (color a)).card : ℝ) / (S.card : ℝ) *
          ((U (color a)).card : ℝ)⁻¹ = (S.card : ℝ)⁻¹ by field_simp [hU.ne', hS'.ne']]
      rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum]
      dsimp only [F]
      exact congrArg (fun A : E => ((S.card : ℝ)⁻¹) • A)
        ((Finset.sum_fiberwise_of_maps_to (s := S) (fun a ha => Finset.mem_image_of_mem color ha)
          (fun a => M a ω)).symm)
    exact hF

private theorem localBlock_real_weightedBound {Ω κ : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : Finset κ) (w : κ → ℝ) (g : κ → Ω → ℝ)
    (L : ℝ≥0∞) (hw : ∀ i ∈ W, 0 ≤ w i) (hW : (∑ i ∈ W, w i) = 1)
    (hg : ∀ i ∈ W, eLpNorm (g i) 4 μ ≤ L) :
    eLpNorm (fun ω => ∑ i ∈ W, w i * g i ω) 4 μ ≤ L := by
  let f (i : κ) := w i • g i
  have he : (fun ω => ∑ i ∈ W, w i * g i ω) = ∑ i ∈ W, f i := by
    funext ω
    rw [Finset.sum_apply]
    rfl
  rw [he]
  refine (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans ?_
  calc
    _ ≤ ∑ i ∈ W, ENNReal.ofReal (w i) * L := by
      apply Finset.sum_le_sum
      intro i hi
      dsimp only [f]
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
      exact mul_le_mul_right (hg i hi) _
    _ = _ := by
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg hw, hW,
        ENNReal.ofReal_one, one_mul]

/-- A common fourth-moment bound on the norms of the color averages
carries over to the norm of the complete average. -/
theorem localBlock_matrixWeightedMoment {Ω ι κ E : Type*}
    [MeasurableSpace Ω] [DecidableEq κ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (S : Finset ι) (hS : 0 < S.card) (color : ι → κ) (M : ι → Ω → E)
    (L : ℝ≥0∞)
    (hMeas : AEStronglyMeasurable (fun ω => ‖((S.card : ℝ)⁻¹) • (∑ a ∈ S, M a ω)‖) μ)
    (hVbound : ∀ r ∈ S.image color, eLpNorm (fun ω =>
      ‖(((S.filter (fun a => color a = r)).card : ℝ)⁻¹) •
        (∑ a ∈ S.filter (fun a => color a = r), M a ω)‖) 4 μ ≤ L) :
    eLpNorm (fun ω => ‖((S.card : ℝ)⁻¹) • (∑ a ∈ S, M a ω)‖) 4 μ ≤ L := by
  let W := S.image color
  let U (r : κ) := S.filter fun a => color a = r
  let w (r : κ) := ((U r).card : ℝ) / (S.card : ℝ)
  let V (r : κ) (ω : Ω) : E := (((U r).card : ℝ)⁻¹) • (∑ a ∈ U r, M a ω)
  let F (ω : Ω) := ((S.card : ℝ)⁻¹) • (∑ a ∈ S, M a ω)
  obtain ⟨hW, hw, hF⟩ := localBlock_color_weighted_sum S hS color M
  have hpoint (ω : Ω) : ‖‖F ω‖‖ ≤ ∑ i ∈ W, w i * ‖V i ω‖ := by
    have hh : F ω = ∑ r ∈ W, w r • V r ω := hF ω
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hh]
    refine (norm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i hi
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw i hi)]
  exact (eLpNorm_mono_real hMeas hpoint).trans
    (localBlock_real_weightedBound μ W w (fun r ω => ‖V r ω‖) L hw hW hVbound)

end SpontaneousStochasticity.LocalBlock
