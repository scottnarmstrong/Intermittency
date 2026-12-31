module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Young's inequality `L¹ * L² → L²` in `ℝ≥0∞`

For measurable `a, b : G → ℝ≥0∞` on a group with an invariant measure,
`∫ (∫ a(ξ - η) b(η) dη)² dξ ≤ (∫ a)² ∫ b²` (`sglift_young`). Used for the Fourier side of the
multiplication by a test function (`sections/07-inviscid.tex:157`).
-/

public section

namespace IntermittentField

open MeasureTheory
open scoped ENNReal

variable {d : ℕ}

local notation "G" => EuclideanSpace ℝ (Fin d)

/-- Cauchy–Schwarz for the finite weight `a(ξ - ·)`. -/
private theorem sglift_cs (a b : G → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) (ξ : G) :
    (∫⁻ η, a (ξ - η) * b η) ^ 2 ≤ (∫⁻ η, a (ξ - η)) * ∫⁻ η, a (ξ - η) * b η ^ 2 := by
  have hm : Measurable fun η => a (ξ - η) := ha.comp (measurable_const.sub measurable_id)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume (p := 2) (q := 2) (Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩)
    (f := fun η => (a (ξ - η)) ^ (1 / (2 : ℝ))) (g := fun η => (a (ξ - η)) ^ (1 / (2 : ℝ)) * b η)
    (hm.pow_const _).aemeasurable ((hm.pow_const _).mul hb).aemeasurable
  have e1 : ∀ η, (a (ξ - η)) ^ (1 / (2 : ℝ)) * ((a (ξ - η)) ^ (1 / (2 : ℝ)) * b η) = a (ξ - η) * b η := by
    intro η
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have e2 : ∀ η, ((a (ξ - η)) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) = a (ξ - η) := by
    intro η; rw [← ENNReal.rpow_mul]; norm_num
  have e3 : ∀ η, ((a (ξ - η)) ^ (1 / (2 : ℝ)) * b η) ^ (2 : ℝ) = a (ξ - η) * b η ^ 2 := by
    intro η
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), e2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast]
  have h' : ∫⁻ η, a (ξ - η) * b η ≤ (∫⁻ η, a (ξ - η)) ^ (1 / (2 : ℝ)) *
      (∫⁻ η, a (ξ - η) * b η ^ 2) ^ (1 / (2 : ℝ)) := by
    simpa only [Pi.mul_apply, e1, e2, e3] using h
  have hh : ∀ x : ℝ≥0∞, (x ^ (1 / (2 : ℝ))) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc _ ≤ _ := pow_le_pow_left' h' 2
    _ = _ := by rw [mul_pow, hh, hh]

/-- **Young's inequality** `‖a * b‖_{L²} ≤ ‖a‖_{L¹} ‖b‖_{L²}` in `ℝ≥0∞`, squared form. -/
theorem sglift_young (a b : G → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) :
    ∫⁻ ξ, (∫⁻ η, a (ξ - η) * b η) ^ 2 ≤ (∫⁻ x, a x) ^ 2 * ∫⁻ x, b x ^ 2 := by
  have : (volume : Measure G).IsNegInvariant := ⟨Measure.map_neg_eq_self _⟩
  have hint : ∀ ξ, ∫⁻ η, a (ξ - η) = ∫⁻ x, a x := fun ξ => by
    exact lintegral_sub_left_eq_self a ξ
  calc _ ≤ ∫⁻ ξ, (∫⁻ x, a x) * ∫⁻ η, a (ξ - η) * b η ^ 2 :=
        lintegral_mono fun ξ => (sglift_cs a b ha hb ξ).trans_eq (by rw [hint])
    _ = (∫⁻ x, a x) * ∫⁻ η, ∫⁻ ξ, a (ξ - η) * b η ^ 2 := by
        have hP : Measurable fun p : G × G => a (p.1 - p.2) * b p.2 ^ 2 :=
          (ha.comp (measurable_fst.sub measurable_snd)).mul ((hb.comp measurable_snd).pow_const 2)
        rw [lintegral_const_mul _ (hP.lintegral_prod_right'), lintegral_lintegral_swap hP.aemeasurable]
    _ = _ := by
        have : ∀ η, ∫⁻ ξ, a (ξ - η) * b η ^ 2 = (∫⁻ x, a x) * b η ^ 2 := fun η => by
          rw [lintegral_mul_const (b η ^ 2) (f := fun ξ => a (ξ - η))
            (ha.comp (measurable_id.sub measurable_const)), lintegral_sub_right_eq_self a η]
        simp only [this]
        rw [lintegral_const_mul _ (hb.pow_const 2), sq, mul_assoc]

end IntermittentField
