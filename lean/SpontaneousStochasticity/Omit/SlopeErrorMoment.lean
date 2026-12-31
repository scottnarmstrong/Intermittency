module

public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
public import Mathlib.Basic.ENNReal.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The finite sum of slope-weighted base gradient errors -/

public section

namespace SpontaneousStochasticity.Omit

open MeasureTheory
open scoped ENNReal

/-- The order-p bound for a finite sum of absolute slope-energy products.
The exponent triple can be taken as (24,8,6) for the moving projection
or as (16,16,8) for the local pairing. -/
theorem omission_slope_error_moment {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {r s t : ℝ≥0∞} [ENNReal.HolderTriple s t r] (hr : 1 ≤ r)
    (p E : ι → Ω → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hp : ∀ i, MemLp (p i) s μ) (hE : ∀ i, MemLp (E i) t μ)
    (hpn : ∀ i, eLpNorm (p i) s μ ≤ ENNReal.ofReal A)
    (hEn : ∀ i, eLpNorm (E i) t μ ≤ ENNReal.ofReal B) :
    let V := fun ω => ∑ i, |p i ω| * |E i ω|
    MemLp V r μ ∧ eLpNorm V r μ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * (A * B)) := by
  intro V
  let F (i : ι) := fun ω => |p i ω| * |E i ω|
  have hFi (i : ι) : eLpNorm (F i) r μ ≤ ENNReal.ofReal (A * B) := by
    have H := eLpNorm_smul_le_mul_eLpNorm (p := s) (q := t) (r := r) (𝕜 := ℝ) ((hp i).norm.aestronglyMeasurable)
      ((hE i).norm.aestronglyMeasurable)
    rw [eLpNorm_norm _ (hp i).aestronglyMeasurable, eLpNorm_norm _ (hE i).aestronglyMeasurable] at H
    rw [ENNReal.ofReal_mul hA]
    exact (by simpa only [F, Pi.smul_def, smul_eq_mul, Pi.mul_def, Real.norm_eq_abs] using H :
      eLpNorm (F i) r μ ≤ eLpNorm (p i) s μ * eLpNorm (E i) t μ).trans (mul_le_mul' (hpn i) (hEn i))
  have he : V = ∑ i, F i := by
    funext ω
    rw [Finset.sum_apply]
  have hVm : AEStronglyMeasurable V μ := by
    rw [he]
    exact Finset.aestronglyMeasurable_sum _ fun i _ => by
      change AEStronglyMeasurable ((fun ω => |p i ω|) * (fun ω => |E i ω|)) μ
      simpa only [Real.norm_eq_abs] using (hp i).norm.aestronglyMeasurable.mul (hE i).norm.aestronglyMeasurable
  have hV : eLpNorm V r μ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * (A * B)) := by
    rw [he]
    refine (eLpNorm_sum_le hr).trans ?_
    have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hFi i)
    refine H.trans_eq ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg hA hB), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  exact ⟨hV.trans_lt ENNReal.ofReal_lt_top, hV⟩

end SpontaneousStochasticity.Omit
