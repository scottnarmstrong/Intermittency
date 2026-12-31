module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # The forcing of the difference recursion

`E (ρ |a| |n|)² ≤ ρ² (t E|a|⁴ + E|n|⁴ / t) / 2` for every `t > 0`, from two fourth moments
(`sections/07-pf-composition.tex:68`, the Cauchy–Schwarz step for `g_k`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MatrixChaos

/-- Cauchy–Schwarz for the forcing term, in the form of Young's inequality. -/
theorem couple_forcing_sq_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {a n : Ω → EuclideanSpace ℝ (Fin d)} (ha : MemLp a ((4 : ℕ) : ℝ≥0∞) P)
    (hn : MemLp n ((4 : ℕ) : ℝ≥0∞) P) (ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun ω => (ρ * ‖a ω‖ * ‖n ω‖) ^ 2) P ∧
      ∫ ω, (ρ * ‖a ω‖ * ‖n ω‖) ^ 2 ∂P ≤
        ρ ^ 2 * (t * ∫ ω, ‖a ω‖ ^ 4 ∂P + (∫ ω, ‖n ω‖ ^ 4 ∂P) / t) / 2 := by
  have h4 : (4 : ℕ) ≠ 0 := by norm_num
  have ia := ha.integrable_norm_pow h4
  have iN := hn.integrable_norm_pow h4
  have hb : Integrable (fun ω => ρ ^ 2 * (t * ‖a ω‖ ^ 4 + ‖n ω‖ ^ 4 / t) / 2) P :=
    ((ia.const_mul t).add (iN.div_const t)).const_mul (ρ ^ 2) |>.div_const 2
  have hpt : ∀ ω, (ρ * ‖a ω‖ * ‖n ω‖) ^ 2 ≤ ρ ^ 2 * (t * ‖a ω‖ ^ 4 + ‖n ω‖ ^ 4 / t) / 2 := by
    intro ω
    set x := ‖a ω‖ ^ 2
    set y := ‖n ω‖ ^ 2
    have key : 2 * x * y ≤ t * x ^ 2 + y ^ 2 / t := by
      rw [← sub_nonneg]
      have e : t * x ^ 2 + y ^ 2 / t - 2 * x * y = (t * x - y) ^ 2 / t := by
        field_simp
        ring
      rw [e]
      positivity
    have e1 : (ρ * ‖a ω‖ * ‖n ω‖) ^ 2 = ρ ^ 2 * (x * y) := by simp only [x, y]; ring
    have e2 : ‖a ω‖ ^ 4 = x ^ 2 := by simp only [x]; ring
    have e3 : ‖n ω‖ ^ 4 = y ^ 2 := by simp only [y]; ring
    rw [e1, e2, e3]
    nlinarith [sq_nonneg ρ]
  have hm : AEStronglyMeasurable (fun ω => (ρ * ‖a ω‖ * ‖n ω‖) ^ 2) P :=
    (((ha.aestronglyMeasurable.norm.const_mul ρ).mul hn.aestronglyMeasurable.norm).pow 2)
  have hi : Integrable (fun ω => (ρ * ‖a ω‖ * ‖n ω‖) ^ 2) P :=
    hb.mono' hm (.of_forall fun ω => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpt ω)
  refine ⟨hi, (integral_mono hi hb hpt).trans (le_of_eq ?_)⟩
  rw [integral_div, integral_const_mul, integral_add (ia.const_mul t) (iN.div_const t),
    integral_const_mul, integral_div]
