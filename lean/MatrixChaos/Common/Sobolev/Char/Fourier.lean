module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import MatrixChaos.Common.Sobolev.Char.Cutoff
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Compact Schwartz tests in weighted Fourier coordinates. -/

public section

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MatrixChaos

variable {E : Type*} [NormedAddCommGroup E]

/-- The multiplier of order `2r` with the Fourier convention of the norm. -/
@[expose] noncomputable def sobolevFourierWeight (r : ℝ) (ξ : E) : ℝ :=
  (1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ r

private theorem sobolevFourierWeight_pos (r : ℝ) (ξ : E) :
    0 < sobolevFourierWeight r ξ :=
  Real.rpow_pos_of_pos (by positivity) _

theorem sobolevFourierWeight_neg_mul (r : ℝ) (ξ : E) :
    sobolevFourierWeight (-r) ξ * sobolevFourierWeight r ξ = 1 := by
  unfold sobolevFourierWeight
  rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]

section

variable [InnerProductSpace ℝ E]

private theorem sobolevFourierWeight_temperate (r : ℝ) :
    (sobolevFourierWeight (E := E) r).HasTemperateGrowth := by
  have h := (Function.hasTemperateGrowth_one_add_norm_sq_rpow E r).comp
    (show (fun x : E => (2 * Real.pi) • x).HasTemperateGrowth by fun_prop)
  convert h using 1
  funext x
  simp only [sobolevFourierWeight, Function.comp_apply]
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
  congr 1
  ring

theorem continuous_sobolevFourierWeight (r : ℝ) :
    Continuous (sobolevFourierWeight (E := E) r) :=
  (sobolevFourierWeight_temperate r).1.continuous

end

theorem sobolevFourierWeight_enorm_sq (r : ℝ) (ξ : E) (z : ℂ) :
    ‖sobolevFourierWeight (r / 2) ξ • z‖ₑ ^ 2 =
      ENNReal.ofReal (sobolevFourierWeight r ξ) * ‖z‖ₑ ^ 2 := by
  have hw := (sobolevFourierWeight_pos (r / 2) ξ).le
  rw [enorm_smul, mul_pow, ← ofReal_norm, Real.norm_of_nonneg hw, ← ENNReal.ofReal_pow hw]
  unfold sobolevFourierWeight
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

variable [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- A Schwartz function's weighted Fourier transform, viewed in `L²`. -/
noncomputable def sobolevWeightedFourierLp (r : ℝ) : 𝓢(E, ℂ) →L[ℝ] Lp (α := E) ℂ 2 :=
  SchwartzMap.toLpCLM ℝ ℂ 2 (volume : Measure E) ∘L
    SchwartzMap.smulLeftCLM ℂ (sobolevFourierWeight r) ∘L SchwartzMap.fourierTransformCLM ℝ

theorem sobolevWeightedFourierLp_ae (r : ℝ) (f : 𝓢(E, ℂ)) :
    sobolevWeightedFourierLp r f =ᵐ[volume]
      (fun ξ => sobolevFourierWeight r ξ • 𝓕 (f : E → ℂ) ξ) := by
  unfold sobolevWeightedFourierLp
  simp only [ContinuousLinearMap.comp_apply, SchwartzMap.toLpCLM_apply,
    SchwartzMap.fourierTransformCLM_apply]
  filter_upwards [(SchwartzMap.smulLeftCLM ℂ (sobolevFourierWeight r) (𝓕 f)).coeFn_toLp 2 volume]
    with ξ h
  rw [h, SchwartzMap.smulLeftCLM_apply_apply (sobolevFourierWeight_temperate r),
    ← SchwartzMap.fourier_coe]

theorem sobolev_denseRange_weightedFourierLp (r : ℝ) :
    DenseRange (fun f : {f : 𝓢(E, ℂ) // HasCompactSupport f} => sobolevWeightedFourierLp r f.1) := by
  have hs : Function.Surjective (fun f : 𝓢(E, ℂ) =>
      SchwartzMap.smulLeftCLM ℂ (sobolevFourierWeight r) (𝓕 f)) := by
    intro f
    refine ⟨𝓕⁻ (SchwartzMap.smulLeftCLM ℂ (sobolevFourierWeight (-r)) f), ?_⟩
    dsimp only
    rw [fourier_fourierInv_eq]
    apply DFunLike.ext
    intro ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply (sobolevFourierWeight_temperate r),
      SchwartzMap.smulLeftCLM_apply_apply (sobolevFourierWeight_temperate (-r)), smul_smul,
      mul_comm, sobolevFourierWeight_neg_mul, one_smul]
  have hd : DenseRange (sobolevWeightedFourierLp (E := E) r) :=
    (SchwartzMap.denseRange_toLpCLM (μ := (volume : Measure E)) (p := 2)
      ENNReal.ofNat_ne_top).comp hs.denseRange (SchwartzMap.toLpCLM ℝ ℂ 2 volume).continuous
  exact hd.comp sobolev_denseRange_compactSchwartz (sobolevWeightedFourierLp r).continuous

/-- Squared `L²` norm in the nonnegative extended reals. -/
theorem sobolev_ofReal_norm_sq_eq_lintegral (u : Lp (α := E) ℂ 2) :
    ENNReal.ofReal (‖u‖ ^ 2) = ∫⁻ ξ, ‖u ξ‖ₑ ^ 2 := by
  rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm, Lp.enorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (Lp.aestronglyMeasurable u), ← ENNReal.rpow_mul_natCast]
  simp

private theorem sobolev_fourier_conj (f : E → ℂ) (ξ : E) :
    𝓕 (fun x => conj (f x)) ξ = conj (𝓕 f (-ξ)) := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul, inner_neg_right, neg_neg,
    ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

private theorem norm_sobolevWeightedFourierLp_conj (r : ℝ) (f : 𝓢(E, ℂ)) :
    ‖sobolevWeightedFourierLp r
      (f.postcompCLM Complex.conjCLE.toContinuousLinearMap)‖ = ‖sobolevWeightedFourierLp r f‖ := by
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
  apply (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp
  rw [sobolev_ofReal_norm_sq_eq_lintegral, sobolev_ofReal_norm_sq_eq_lintegral]
  have hl (g : 𝓢(E, ℂ)) :
      (∫⁻ ξ, ‖sobolevWeightedFourierLp r g ξ‖ₑ ^ 2) =
        ∫⁻ ξ, ‖sobolevFourierWeight r ξ • 𝓕 (g : E → ℂ) ξ‖ₑ ^ 2 :=
    lintegral_congr_ae ((sobolevWeightedFourierLp_ae r g).mono fun _ h => congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) h)
  rw [hl, hl]
  have hcoe : (⇑(f.postcompCLM Complex.conjCLE.toContinuousLinearMap) : E → ℂ) =
      fun x => conj (f x) := rfl
  simp_rw [hcoe, sobolev_fourier_conj]
  have he (ξ : E) :
      ‖sobolevFourierWeight r ξ • conj (𝓕 (f : E → ℂ) (-ξ))‖ₑ ^ 2 =
        ‖sobolevFourierWeight r (-ξ) • 𝓕 (f : E → ℂ) (-ξ)‖ₑ ^ 2 := by
    simp only [← ofReal_norm, norm_smul, sobolevFourierWeight, norm_neg, Complex.norm_conj]
  simp_rw [he]
  exact (Measure.measurePreserving_neg (volume : Measure E)).lintegral_comp
    (((continuous_sobolevFourierWeight r).smul (𝓕 f).continuous).enorm.measurable.pow_const 2)

/-- Taking a real part contracts the weighted Fourier norm. -/
theorem norm_sobolevWeightedFourierLp_re (r : ℝ) (f : 𝓢(E, ℂ)) :
    ‖sobolevWeightedFourierLp r
      (f.postcompCLM (Complex.ofRealCLM.comp Complex.reCLM))‖ ≤ ‖sobolevWeightedFourierLp r f‖ := by
  have he : f.postcompCLM (Complex.ofRealCLM.comp Complex.reCLM) =
      (1 / 2 : ℝ) • (f + f.postcompCLM Complex.conjCLE.toContinuousLinearMap) := by
    ext x
    change ((f x).re : ℂ) = (1 / 2 : ℝ) • (f x + conj (f x))
    rw [Complex.add_conj, Complex.real_smul]
    push_cast
    ring
  rw [he, map_smul, map_add, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖sobolevWeightedFourierLp r f‖ +
        ‖sobolevWeightedFourierLp r (f.postcompCLM Complex.conjCLE.toContinuousLinearMap)‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = _ := by rw [norm_sobolevWeightedFourierLp_conj]; ring

end MatrixChaos
