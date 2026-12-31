module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! # A square-integrable majorant for the spatial slices -/

public section

namespace SpontaneousStochasticity.Omit

open MeasureTheory
open scoped ENNReal

private theorem omission_l2_eq_lintegral {A : Type*} [MeasurableSpace A] {F : Type*} [NormedAddCommGroup F] {m : Measure A}
    {g : A → F} (hg : AEStronglyMeasurable g m) :
    eLpNorm g 2 m = (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂m) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hg, ENNReal.toReal_ofNat]

/-- An almost sure bound for the spatial L² seminorm by a scalar random
variable controls the L² seminorm on the product law. -/
theorem omission_product_l2_le_slice_majorant {X Y E : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup E]
    {μ : Measure X} {η : Measure Y} [SFinite μ] [SFinite η]
    {f : X × Y → E} {V : X → ℝ} (hf : MemLp f 2 (μ.prod η)) (hV : MemLp V 2 μ)
    (h : ∀ᵐ ω ∂μ, MemLp (fun x => f (ω, x)) 2 η ∧
      eLpNorm (fun x => f (ω, x)) 2 η ≤ ‖V ω‖ₑ) :
    eLpNorm f 2 (μ.prod η) ≤ eLpNorm V 2 μ := by
  have hpoint : ∀ᵐ ω ∂μ, (∫⁻ x, ‖f (ω, x)‖ₑ ^ (2 : ℝ) ∂η) ≤ ‖V ω‖ₑ ^ (2 : ℝ) := by
    filter_upwards [h] with ω hω
    have hh := ENNReal.rpow_le_rpow ((omission_l2_eq_lintegral hω.1.aestronglyMeasurable).symm ▸ hω.2) (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hh
  rw [omission_l2_eq_lintegral hf.aestronglyMeasurable, omission_l2_eq_lintegral hV.aestronglyMeasurable,
    lintegral_prod _ (hf.aestronglyMeasurable.enorm.pow_const 2)]
  exact ENNReal.rpow_le_rpow (lintegral_mono_ae hpoint) (by norm_num)

/-- A signed integral of an inner product obeys the L² Cauchy–Schwarz
bound in extended-real form. -/
theorem omission_inner_integral_bound {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure Ω}
    {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => inner ℝ (f ω) (g ω)) μ ∧
      ENNReal.ofReal |∫ ω, inner ℝ (f ω) (g ω) ∂μ| ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  let a := hf.toLp f
  let b := hg.toLp g
  have h : (fun ω => inner ℝ (a ω) (b ω)) =ᵐ[μ] fun ω => inner ℝ (f ω) (g ω) := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hfω hgω
    rw [hfω, hgω]
  refine ⟨(L2.integrable_inner a b).congr h, ?_⟩
  rw [← integral_congr_ae h, ← L2.inner_def, ← Real.norm_eq_abs]
  exact (ENNReal.ofReal_le_ofReal (norm_inner_le_norm (𝕜 := ℝ) a b)).trans_eq (by
    rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm, Lp.enorm_toLp, Lp.enorm_toLp])

end SpontaneousStochasticity.Omit
