module

public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Measurability of parameter-dependent tests against a locally finite random measure. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MatrixChaos.Spectra

variable {T V : Type*} [MeasurableSpace T] [MeasurableSpace V] {R : T → Measure V}

private theorem measurable_setLIntegral_randomMeasure (hR : Measurable R) {K : Set V}
    (hK : MeasurableSet K) (hf : ∀ t, R t K < ⊤) {h : T × V → ℝ≥0∞} (hh : Measurable h) :
    Measurable (fun t => ∫⁻ y in K, h (t, y) ∂R t) := by
  let c (t : T) : ℝ≥0∞ := (1 + R t K)⁻¹
  have hRK : Measurable (fun t => R t K) := (Measure.measurable_coe hK).comp hR
  have hc : Measurable c := (hRK.const_add 1).inv
  let κ : Kernel T V :=
    { toFun := fun t => c t • (R t).restrict K
      measurable' := by
        refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
        simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
        exact hc.mul ((Measure.measurable_coe (hs.inter hK)).comp hR) }
  have hκ (t : T) : κ t = c t • (R t).restrict K := rfl
  have : IsFiniteKernel κ := ⟨⟨1, ENNReal.one_lt_top, fun t => by
    rw [hκ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_le_iff (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (hf t).ne⟩)
      |>.2 (by simp)⟩⟩
  have he (t : T) : ∫⁻ y in K, h (t, y) ∂R t = (1 + R t K) * ∫⁻ y, h (t, y) ∂κ t := by
    rw [hκ, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (hf t).ne⟩),
      one_mul]
  simp_rw [he]
  exact (hRK.const_add 1).mul hh.lintegral_kernel_prod_right'

/-- Bounded parameter-dependent tests vanishing off a set of finite mass have measurable
integrals against a random measure. -/
theorem measurable_integral_randomMeasure (hR : Measurable R) {K : Set V}
    (hK : MeasurableSet K) (hf : ∀ t, R t K < ⊤) {g : T × V → ℝ} (hg : Measurable g)
    (hb : ∀ t, ∃ b, ∀ y, |g (t, y)| ≤ b) (hs : ∀ t, ∀ y ∉ K, g (t, y) = 0) :
    Measurable (fun t => ∫ y, g (t, y) ∂R t) := by
  have hi (t : T) : IntegrableOn (fun y => g (t, y)) K (R t) := by
    obtain ⟨b, hb⟩ := hb t
    exact Measure.integrableOn_of_bounded (hf t).ne
      (hg.comp measurable_prodMk_left).aestronglyMeasurable
      (.of_forall fun y => by simpa only [Real.norm_eq_abs] using hb y)
  have he (t : T) : ∫ y, g (t, y) ∂R t =
      (∫⁻ y in K, ENNReal.ofReal (g (t, y)) ∂R t).toReal -
        (∫⁻ y in K, ENNReal.ofReal (-g (t, y)) ∂R t).toReal := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hs t),
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi t)]
  simp_rw [he]
  exact (measurable_setLIntegral_randomMeasure hR hK hf
    (ENNReal.measurable_ofReal.comp hg)).ennreal_toReal.sub
      (measurable_setLIntegral_randomMeasure hR hK hf
        (ENNReal.measurable_ofReal.comp hg.neg)).ennreal_toReal

end MatrixChaos.Spectra
