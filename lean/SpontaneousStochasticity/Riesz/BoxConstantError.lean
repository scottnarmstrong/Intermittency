module

public import SpontaneousStochasticity.Riesz.BoxOrbit
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! # The anisotropic window error for translation-fixed vectors

The matrix entries must be summed before estimating the constant mode.
The resulting vector is the Euclidean gradient symbol applied to the
mean, which vanishes in the limit when the slow axis is perpendicular.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection TranslationSpectral Filter
open scoped ENNReal FourierTransform ComplexInnerProductSpace RealInnerProductSpace Matrix Topology

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable (U : (EuclideanSpace ℝ (Fin d)) → H ≃ₗᵢ[ℂ] H)
  (hzero : ∀ f, U 0 f = f) (hadd : ∀ x y f, U (x + y) f = U x (U y f))
  (hcont : ∀ f, Continuous fun x => U x f)

private theorem coefficientMeasure_dirac_of_fixed (f : H) (hf : ∀ x, U x f = f) :
    (unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure (E d)) =
      ENNReal.ofReal (‖f‖ ^ 2) • Measure.dirac 0 := by
  let c := ENNReal.ofReal (‖f‖ ^ 2)
  let : IsFiniteMeasure (c • Measure.dirac (0 : E d)) :=
    (Measure.dirac (0 : E d)).smul_finite ENNReal.ofReal_ne_top
  apply Measure.ext_of_charFun
  funext x
  rw [charFun_unitaryCoefficientMeasure, hf, inner_self_eq_norm_sq_to_K, charFun_apply,
      integral_smul_measure, integral_dirac, inner_zero_left, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_one,
      Complex.ofReal_pow]
  rfl

private theorem unitaryBoundedMultiplier_eq_zero_of_fixed (f : H) (hf : ∀ x, U x f = f)
    (a : E d → ℂ) (ha : Measurable a) {A : ℝ} (hA : ∀ x, ‖a x‖ ≤ A) (ha₀ : a 0 = 0) :
    unitaryBoundedMultiplier U hzero hadd hcont a ha hA f = 0 := by
  let μ : Measure (E d) := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  have hm : MemLp a 2 μ := MemLp.of_bound ha.aestronglyMeasurable A (ae_of_all _ hA)
  have hnorm := norm_sq_unitarySpectralApply U hzero hadd hcont f a hm
  rw [coefficientMeasure_dirac_of_fixed U hzero hadd hcont f hf,
    integral_smul_measure, integral_dirac, ha₀, norm_zero, zero_pow two_ne_zero, smul_zero] at hnorm
  rw [unitaryBoundedMultiplier_apply _ _ _ _ _ _ _ _ hm]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

omit [CompleteSpace H] in
private theorem rieszBoxOrbit_smul {R : ℝ} (hR : R ≠ 0) {n : E d} (hn : ‖n‖ = 1)
    (c : ℂ) (f : H) :
    rieszBoxOrbit U hcont R hR n hn (c • f) = c • rieszBoxOrbit U hcont R hR n hn f := by
  let s := rieszAnisotropicBox R hR n hn
  let χ := s.indicator (fun _ => (1 : ℂ))
  have hs : MemLp χ 2 volume := memLp_indicator_const 2 (measurableSet_rieszAnisotropicBox R hR n hn)
    _ (Or.inr (volume_rieszAnisotropicBox_ne_top R hR n hn))
  apply Lp.ext
  filter_upwards [ae_rieszWindowedOrbit U (c • f) (hcont _) χ hs,
    ae_rieszWindowedOrbit U f (hcont _) χ hs, Lp.coeFn_smul c (rieszBoxOrbit U hcont R hR n hn f)]
    with x h₁ h₂ h₃
  rw [h₃, Pi.smul_apply]
  change rieszWindowedOrbit U (c • f) (hcont _) χ hs x = c • rieszWindowedOrbit U f (hcont _) χ hs x
  rw [h₁, h₂, map_smul, smul_comm (χ x) c]

private noncomputable def axisActionCoordinate (v : E d) (i : Fin d) (w : E d) : ℂ :=
  (gradientSymbolAction w v i : ℝ)

private theorem axisActionCoordinate_eq (v : E d) (i : Fin d) (w : E d) :
    axisActionCoordinate v i w = ∑ j : Fin d, (v j : ℂ) * (euclideanGradientSymbol w i j : ℂ) := by
  simp only [axisActionCoordinate, gradientSymbolAction, WithLp.ofLp_toLp, Matrix.mulVec,
    dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, mul_comm]

private theorem measurable_axisActionCoordinate (v : E d) (i : Fin d) :
    Measurable (axisActionCoordinate v i) := by
  have h : Measurable (fun w : E d =>
      ∑ j : Fin d, (v j : ℂ) * (euclideanGradientSymbol w i j : ℂ)) :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_complexGradientSymbol_entry i j)
  exact (funext (axisActionCoordinate_eq v i)).symm ▸ h

private theorem norm_axisActionCoordinate_le (v : E d) (i : Fin d) (w : E d) :
    ‖axisActionCoordinate v i w‖ ≤ ‖v‖ :=
  (Complex.norm_real _).le.trans ((PiLp.norm_apply_le _ i).trans (norm_gradientSymbolAction_le w v))

private theorem spatialMultiplier_axisActionCoordinate (v : E d) (i : Fin d)
    (F : Lp H 2 (volume : Measure (E d))) :
    rieszSpatialMultiplier (measurable_axisActionCoordinate v i) (norm_axisActionCoordinate_le v i) F =
      ∑ j : Fin d, (v j : ℂ) • rieszSpatialGradientEntry i j F := by
  apply (Lp.fourierTransformₗᵢ (E d) H).injective
  simp only [map_sum, map_smul]
  apply Lp.ext
  filter_upwards [ae_fourier_rieszSpatialMultiplier (measurable_axisActionCoordinate v i)
      (norm_axisActionCoordinate_le v i) F,
    Lp.coeFn_finsetSum (s := Finset.univ)
      (fun j => (v j : ℂ) • 𝓕 (rieszSpatialGradientEntry i j F)),
    ae_all_iff.2 (fun j => Lp.coeFn_smul (v j : ℂ) (𝓕 (rieszSpatialGradientEntry i j F))),
    ae_all_iff.2 (fun j => ae_fourier_rieszSpatialMultiplier
      (measurable_complexGradientSymbol_entry i j) (norm_complexGradientSymbol_entry_le i j) F)]
    with w h₁ h₂ h₃ h₄
  change (𝓕 (rieszSpatialMultiplier (measurable_axisActionCoordinate v i)
      (norm_axisActionCoordinate_le v i) F) : Lp H 2 (volume : Measure (E d))) w =
      (∑ j : Fin d, (v j : ℂ) • (𝓕 (rieszSpatialGradientEntry i j F) :
        Lp H 2 (volume : Measure (E d)))) w
  rw [h₁, h₂, Finset.sum_apply, axisActionCoordinate_eq, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro j _
  rw [h₃, Pi.smul_apply, mul_smul]
  exact congrArg (fun z : H => (v j : ℂ) • z) (h₄ j).symm

/-- The constant mode has an exact normalized window formula with the
spectral mass at frequency zero. -/
theorem norm_sq_rieszBoxEntryError_sum_of_fixed_div
    (U : EuclideanSpace ℝ (Fin d) → H ≃ₗᵢ[ℂ] H)
    (hzero : ∀ f, U 0 f = f) (hadd : ∀ x y f, U (x + y) f = U x (U y f))
    (hcont : ∀ f, Continuous fun x => U x f)
    (R : ℝ) (hR₀ : R ≠ 0) (n v : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1)
    (i : Fin d) (f : H) (hf : ∀ x, U x f = f) :
    ‖∑ j : Fin d, rieszBoxEntryError U hzero hadd hcont R hR₀ n hn i j ((v j : ℂ) • f)‖ ^ 2 /
      (volume (rieszAnisotropicBox R hR₀ n hn)).toReal =
      ‖f‖ ^ 2 * ∫ w, ‖(gradientSymbolAction (anisotropicBoxFrequency R n w) v i : ℂ)‖ ^ 2 *
        rieszUnitCubeWeight d w := by
  let W := rieszBoxOrbit U hcont R hR₀ n hn
  have hW₀ : W 0 = 0 := by
    have h := rieszBoxOrbit_add U hcont R hR₀ n hn (0 : H) 0
    change W (0 + 0) = W 0 + W 0 at h
    rw [add_zero] at h
    exact left_eq_add.mp h
  have hvanish (j : Fin d) :
      rieszBoxEntryError U hzero hadd hcont R hR₀ n hn i j ((v j : ℂ) • f) =
        (v j : ℂ) • rieszSpatialGradientEntry i j (W f) := by
    have hfixed (x : E d) : U x ((v j : ℂ) • f) = (v j : ℂ) • f := by
      rw [map_smul, hf]
    rw [rieszBoxEntryError, unitaryBoundedMultiplier_eq_zero_of_fixed U hzero hadd hcont _ hfixed
      _ (measurable_complexGradientSymbol_entry i j) (norm_complexGradientSymbol_entry_le i j)
      (by rw [euclideanGradientSymbol_zero, Matrix.zero_apply, Complex.ofReal_zero]),
      rieszBoxOrbit_smul U hcont hR₀ hn]
    change _ - W 0 = _
    rw [hW₀, sub_zero, map_smul]
  have haz : unitaryBoundedMultiplier U hzero hadd hcont (fun _ => (0 : ℂ))
      measurable_const (fun _ => norm_zero.le) f = 0 :=
    unitaryBoundedMultiplier_eq_zero_of_fixed U hzero hadd hcont f hf _
      measurable_const (fun _ => norm_zero.le) rfl
  let s := rieszAnisotropicBox R hR₀ n hn
  change ‖∑ j : Fin d, rieszBoxEntryError U hzero hadd hcont R hR₀ n hn i j
    ((v j : ℂ) • f)‖ ^ 2 / (volume s).toReal = _
  simp_rw [hvanish]
  rw [← spatialMultiplier_axisActionCoordinate v i, ← sub_zero
    (rieszSpatialMultiplier (measurable_axisActionCoordinate v i) (norm_axisActionCoordinate_le v i) (W f)),
    ← hW₀, ← haz]
  change ‖_ - rieszBoxOrbit U hcont R hR₀ n hn _‖ ^ 2 / (volume s).toReal = _
  rw [show W f = rieszBoxOrbit U hcont R hR₀ n hn f from rfl, rieszBoxOrbit, rieszBoxOrbit,
    norm_sq_rieszAnisotropicBoxError_div U hzero hadd hcont,
    coefficientMeasure_dirac_of_fixed U hzero hadd hcont f hf,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  simp only [smul_zero, zero_add, sub_zero]
  rfl

/-- On a translation-fixed vector, the normalized window error tends to
zero after summing the matrix entries of the mean vector. -/
theorem tendsto_rieszBoxEntryError_sum_of_fixed
    (U : EuclideanSpace ℝ (Fin d) → H ≃ₗᵢ[ℂ] H)
    (hzero : ∀ f, U 0 f = f) (hadd : ∀ x y f, U (x + y) f = U x (U y f))
    (hcont : ∀ f, Continuous fun x => U x f)
    (n v : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) (hv : ⟪n, v⟫ = 0)
    (i : Fin d) (f : H) (hf : ∀ x, U x f = f) {ι : Type*} {l : Filter ι} (radius : ι → ℝ)
    (hradius : ∀ a, radius a ≠ 0) (hlim : Tendsto radius l atTop) :
    Tendsto (fun a =>
      ‖∑ j : Fin d, rieszBoxEntryError U hzero hadd hcont (radius a) (hradius a)
        n hn i j ((v j : ℂ) • f)‖ ^ 2 /
        (volume (rieszAnisotropicBox (radius a) (hradius a) n hn)).toReal) l (𝓝 0) := by
  have hlim := ((tendsto_integral_anisotropicBox_constant hn hv
    (integrable_rieszUnitCubeWeight d)).comp hlim).const_mul (‖f‖ ^ 2)
  rw [mul_zero] at hlim
  refine squeeze_zero' (.of_forall fun _ => div_nonneg (sq_nonneg _) ENNReal.toReal_nonneg)
    ?_ hlim
  refine .of_forall fun a => ?_
  let R := radius a
  have hR₀ : R ≠ 0 := hradius a
  rw [norm_sq_rieszBoxEntryError_sum_of_fixed_div U hzero hadd hcont R hR₀ n v hn i f hf]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hi : Integrable (fun w : E d => rieszUnitCubeWeight d w *
      ‖gradientSymbolAction (anisotropicBoxFrequency R n w) v‖ ^ 2) := by
    have hm : Measurable (fun w => gradientSymbolAction (anisotropicBoxFrequency R n w) v) := by
      simp only [gradientSymbolAction_eq]
      have hfreq : Continuous (anisotropicBoxFrequency R n) := by
        unfold anisotropicBoxFrequency
        fun_prop
      exact ((hfreq.inner continuous_const).measurable.div
        (hfreq.norm.pow 2).measurable).smul hfreq.measurable
    apply ((integrable_rieszUnitCubeWeight d).mul_const (‖v‖ ^ 2)).mono
      ((measurable_rieszUnitCubeWeight d).mul (hm.norm.pow_const 2)).aestronglyMeasurable
    refine ae_of_all _ fun w => ?_
    change ‖rieszUnitCubeWeight d w * ‖gradientSymbolAction (anisotropicBoxFrequency R n w) v‖ ^ 2‖ ≤
      ‖rieszUnitCubeWeight d w * ‖v‖ ^ 2‖
    simp only [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_gradientSymbolAction_le _ _) _) (norm_nonneg _)
  apply integral_mono_of_nonneg (ae_of_all _ fun w => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hi
  refine ae_of_all _ fun w => ?_
  dsimp only
  rw [mul_comm (rieszUnitCubeWeight d w)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ((Complex.norm_real _).le.trans (PiLp.norm_apply_le _ i)) _)
    (sq_nonneg _)

end SpontaneousStochasticity.Riesz
