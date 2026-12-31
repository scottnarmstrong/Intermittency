module

public import SpontaneousStochasticity.Grad.PotentialSpace
public import SpontaneousStochasticity.Grad.Realization
import SpontaneousStochasticity.Compare.Translation
import Homogenization.Sobolev.Fractional.ConvexApproxGagliardoSmoothing
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.L2Space

/-! # Spatial averaging on the stationary potential space -/

public section

namespace SpontaneousStochasticity.Omit

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Grad Compare
open scoped ENNReal InnerProductSpace

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem omission_shift_potential (hP : ShellLaw d gamma cstar P) (x : Vec d)
    {v : ShellGradientL2 P}
    (hv : v ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩) :
    comparisonPullback hP x v ∈ shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩ := by
  let S := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
  apply S.starProjection_eq_self_iff.mp
  change comparisonProjection P (comparisonPullback hP x v) = _
  rw [comparisonProjection_pullback, S.starProjection_eq_self_iff.mpr hv]

private theorem omission_shift_inner_reverse (hP : ShellLaw d gamma cstar P) (x : Vec d)
    (v w : ShellGradientL2 P) :
    ⟪comparisonPullback hP x v, w⟫_ℝ = ⟪v, comparisonPullback hP (-x) w⟫_ℝ := by
  rw [← (comparisonPullback hP x).inner_map_map v (comparisonPullback hP (-x) w),
    comparisonPullback_neg]

private theorem omission_average_memLp (hP : ShellLaw d gamma cstar P)
    (η : Measure (Vec d)) [IsProbabilityMeasure η] (v : Lp (HilbertVec d) 2 P.toMeasure) :
    MemLp (fun ω => ∫ x, shellRealization v ω x ∂η) 2 P.toMeasure := by
  let μ := P.toMeasure
  let g := Function.uncurry (shellRealization (v : ShellSequence d → HilbertVec d))
  have hg : MemLp g 2 (μ.prod η) := memLp_shellRealization (Lp.memLp v) hP η
  have hgint : Integrable g (μ.prod η) := memLp_one_iff_integrable.mp (hg.mono_exponent (by norm_num))
  have hg₂ : Integrable (fun p => ‖g p‖ ^ (2 : ℝ)) (μ.prod η) := by
    have hh := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
    simpa only [Real.rpow_two] using hh
  have hjensen := lintegral_enorm_rpow_integral_le_lintegral_lintegral μ η
    (H := fun x ω => g (ω, x)) (by norm_num : (1 : ℝ) ≤ 2)
    hgint.prod_right_ae hg₂.prod_right_ae
    (hg.aestronglyMeasurable.aemeasurable.enorm.pow_const 2)
  have he (x : Vec d) : (∫⁻ ω, ‖g (ω, x)‖ₑ ^ (2 : ℝ) ∂μ) =
      ∫⁻ ω, ‖v ω‖ₑ ^ (2 : ℝ) ∂μ := by
    exact (Shell.measurePreserving_translate hP x).lintegral_comp
      ((Lp.stronglyMeasurable v).measurable.enorm.pow_const 2)
  simp_rw [he, lintegral_const, measure_univ, mul_one] at hjensen
  have hv := (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (p := 2)
    (by norm_num) (by norm_num) (Lp.memLp v).eLpNorm_lt_top)
  have hmeas : AEStronglyMeasurable (fun ω => ∫ x, g (ω, x) ∂η) μ :=
    hg.aestronglyMeasurable.integral_prod_right'
  exact (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := 2) (by norm_num)
    (by norm_num) hmeas).2 (by
      simp only [ENNReal.toReal_ofNat] at hv ⊢
      exact hjensen.trans_lt hv)

/-- Average the stationary realization over a spatial probability measure.
For the moving box, the measure is normalized volume on the centered box. -/
noncomputable def omissionStationaryAverage (hP : ShellLaw d gamma cstar P)
    (η : Measure (Vec d)) [IsProbabilityMeasure η] (v : Lp (HilbertVec d) 2 P.toMeasure) :
    Lp (HilbertVec d) 2 P.toMeasure :=
  (omission_average_memLp hP η v).toLp _

/-- The probability-space average agrees with the literal spatial average
of the stationary realization. -/
theorem omissionStationaryAverage_ae (hP : ShellLaw d gamma cstar P)
    (η : Measure (Vec d)) [IsProbabilityMeasure η] (v : Lp (HilbertVec d) 2 P.toMeasure) :
    (omissionStationaryAverage hP η v : ShellSequence d → HilbertVec d) =ᵐ[P.toMeasure]
      fun ω => ∫ x, shellRealization v ω x ∂η :=
  (omission_average_memLp hP η v).coeFn_toLp

private theorem omission_average_inner (hP : ShellLaw d gamma cstar P)
    (η : Measure (Vec d)) [IsProbabilityMeasure η]
    (v w : Lp (HilbertVec d) 2 P.toMeasure) :
    ⟪omissionStationaryAverage hP η v, w⟫_ℝ = ∫ x, ⟪comparisonPullback hP x v, w⟫_ℝ ∂η := by
  let μ := P.toMeasure
  let g := Function.uncurry (shellRealization (v : ShellSequence d → HilbertVec d))
  let f := fun t : ShellSequence d × Vec d => w t.1
  have hg : MemLp g 2 (μ.prod η) := memLp_shellRealization (Lp.memLp v) hP η
  have hf : MemLp f 2 (μ.prod η) := (Lp.memLp w).comp_measurePreserving measurePreserving_fst
  have hi : Integrable (fun t => ⟪g t, f t⟫_ℝ) (μ.prod η) := by
    exact ((hg.norm).integrable_mul (hf.norm)).mono
      (hg.aestronglyMeasurable.inner hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => by
        simpa only [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (norm_nonneg (g t)) (norm_nonneg (f t)))] using norm_inner_le_norm (𝕜 := ℝ) (g t) (f t))
  have hgint : Integrable g (μ.prod η) := memLp_one_iff_integrable.mp (hg.mono_exponent (by norm_num))
  calc
    _ = ∫ ω, ∫ x, ⟪g (ω, x), w ω⟫_ℝ ∂η ∂μ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [omissionStationaryAverage_ae hP η v, hgint.prod_right_ae] with ω hv hgω
      rw [hv]
      change ⟪∫ x, g (ω, x) ∂η, w ω⟫_ℝ = _
      rw [real_inner_comm, ← integral_inner hgω]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => real_inner_comm _ _)
    _ = ∫ t, ⟪g t, f t⟫_ℝ ∂(μ.prod η) := (integral_prod _ hi).symm
    _ = ∫ x, ∫ ω, ⟪g (ω, x), w ω⟫_ℝ ∂μ ∂η := integral_prod_symm _ hi
    _ = _ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      change (∫ ω, ⟪g (ω, x), w ω⟫_ℝ ∂μ) = ⟪comparisonPullback hP x v, w⟫_ℝ
      rw [L2.inner_def]
      exact integral_congr_ae ((ae_comparisonPullback hP x v).mono fun ω hω => by
        change ⟪v (ShellField.translateSequence x ω), w ω⟫_ℝ =
          ⟪comparisonPullback hP x v ω, w ω⟫_ℝ
        rw [hω]
        rfl)

/-- Averaging preserves both the stationary potential space and its
orthogonal complement. Thus a mean-zero gradient stays in the potential
space while a solenoidal flux still pairs to zero with every potential
test, as needed in sections/05-contraction.tex:228 and 276. -/
theorem omissionStationaryAverage_preserves (hP : ShellLaw d gamma cstar P)
    (η : Measure (Vec d)) [IsProbabilityMeasure η] (v : Lp (HilbertVec d) 2 P.toMeasure) :
    let pot := (shellPotentialSpace P ⟨MeasurableSpace.pi, le_rfl⟩).toSubmodule
    (v ∈ pot → omissionStationaryAverage hP η v ∈ pot) ∧
    (v ∈ potᗮ → omissionStationaryAverage hP η v ∈ potᗮ) := by
  intro pot
  have hperp {x : Vec d} {w : Lp (HilbertVec d) 2 P.toMeasure} (hw : w ∈ potᗮ) :
      comparisonPullback hP x w ∈ potᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rw [real_inner_comm, omission_shift_inner_reverse, real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal (omission_shift_potential hP (-x) hu) hw
  constructor
  · intro hv
    rw [← Submodule.orthogonal_orthogonal pot, Submodule.mem_orthogonal]
    intro w hw
    rw [real_inner_comm, omission_average_inner]
    have hz (x : Vec d) : ⟪comparisonPullback hP x v, w⟫_ℝ = 0 := by
      rw [omission_shift_inner_reverse]
      exact Submodule.inner_right_of_mem_orthogonal hv (hperp hw)
    simp only [hz, integral_zero]
  · intro hv
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [real_inner_comm, omission_average_inner]
    have hz (x : Vec d) : ⟪comparisonPullback hP x v, w⟫_ℝ = 0 := by
      rw [omission_shift_inner_reverse, real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal (omission_shift_potential hP (-x) hw) hv
    simp only [hz, integral_zero]

end SpontaneousStochasticity.Omit
