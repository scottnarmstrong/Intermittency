module

public import SpontaneousStochasticity.Bilinear.LocalEnergy
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The bound for a bounded spatial weight on any subsample region -/

public section

namespace SpontaneousStochasticity.Bilinear

open Homogenization MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

/-- Localize the full L² gradient bound by a weight between zero and one.
This is the deterministic estimate off the boundary good-depth event. -/
theorem bilinear_weighted_pairing_le {d : ℕ} {Q H : Set (Vec d)}
    (hH : MeasurableSet H) (hHQ : H ⊆ Q)
    {ν : ℝ} (hν : 0 ≤ ν) (u v : HilbertVectorL2 Q)
    {w : Vec d → ℝ} (hw : Measurable w) (hwb : ∀ x ∈ H, 0 ≤ w x ∧ w x ≤ 1) :
    IntegrableOn (fun x => ν * inner ℝ (u x) (v x)) Q ∧
      |∫ x in H, w x * (ν * inner ℝ (u x) (v x))| ≤ ν * (‖u‖ * ‖v‖) := by
  let μ := volume.restrict Q
  let f (x : Vec d) := ν * inner ℝ (u x) (v x)
  let b (x : Vec d) := ν * (‖u x‖ * ‖v x‖)
  have hu := (Lp.memLp u).norm
  have hv := (Lp.memLp v).norm
  have hB : Integrable b μ := (hu.integrable_mul hv).const_mul ν
  have hdom (x : Vec d) : ‖f x‖ ≤ b x := by
    change ‖ν * inner ℝ (u x) (v x)‖ ≤ b x
    rw [norm_mul, Real.norm_of_nonneg hν]
    exact mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) hν
  have hF : Integrable f μ :=
    hB.mono' ((Lp.aestronglyMeasurable u).inner (Lp.aestronglyMeasurable v) |>.const_mul ν)
      (Filter.Eventually.of_forall hdom)
  have hBnon (x : Vec d) : 0 ≤ b x := mul_nonneg hν (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hμ : volume.restrict H ≤ μ := Measure.restrict_mono hHQ le_rfl
  have hdomH : ∀ᵐ x ∂volume.restrict H, ‖w x * f x‖ ≤ b x := by
    filter_upwards [ae_restrict_mem hH] with x hx
    rw [norm_mul, Real.norm_of_nonneg (hwb x hx).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hwb x hx).2).trans (hdom x)
  have hW : IntegrableOn (fun x => w x * f x) H :=
    (hB.mono_measure hμ).mono'
      (hw.aestronglyMeasurable.mul (hF.mono_measure hμ).aestronglyMeasurable) hdomH
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg h22
    (Filter.Eventually.of_forall (fun x => norm_nonneg (u x)))
    (Filter.Eventually.of_forall (fun x => norm_nonneg (v x)))
    (by simpa only [ENNReal.ofReal_ofNat] using hu) (by simpa only [ENNReal.ofReal_ofNat] using hv)
  have hnorm (g : HilbertVectorL2 Q) :
      (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = ‖g‖ := by
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow]
    rw [← toReal_eLpNorm_two_sq_eq_integral_sq (Lp.memLp g).norm,
      eLpNorm_norm g (Lp.aestronglyMeasurable g), ← Lp.norm_def, Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm u, hnorm v] at hcs
  refine ⟨hF, ?_⟩
  calc
    _ ≤ ∫ x in H, ‖w x * f x‖ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := volume.restrict H) (fun x => w x * f x)
    _ ≤ ∫ x in H, b x := integral_mono_ae hW.norm (hB.mono_measure hμ) hdomH
    _ ≤ ∫ x, b x ∂μ :=
      integral_mono_measure hμ (Filter.Eventually.of_forall hBnon) hB
    _ ≤ _ := by
      dsimp only [b]
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hcs hν

end SpontaneousStochasticity.Bilinear
