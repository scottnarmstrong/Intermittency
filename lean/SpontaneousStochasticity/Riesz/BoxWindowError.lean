module

public import SpontaneousStochasticity.Riesz.AnisotropicWindow
public import SpontaneousStochasticity.Riesz.WindowErrorIdentity
import Mathlib.MeasureTheory.Integral.Prod

/-! # The window error on the source's anisotropic boxes

The determinant factors from Fourier scaling, the change in frequency
volume, and the normalization by spatial volume cancel.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory TranslationSpectral
open scoped ENNReal FourierTransform

variable {d : ℕ}

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The squared Fourier transform of the indicator of the unit cube. -/
@[expose] noncomputable def rieszUnitCubeWeight (d : ℕ) : EuclideanSpace ℝ (Fin d) → ℝ :=
  fun w => ‖𝓕 ((rieszUnitCube d).indicator (fun _ => (1 : ℂ))) w‖ ^ 2

private theorem integrable_fourierWeight_indicator {s : Set (E d)} (hs : MeasurableSet s)
    (hfin : volume s ≠ ∞) :
    Integrable (fun w => ‖𝓕 (s.indicator (fun _ => (1 : ℂ))) w‖ ^ 2) := by
  let χ := s.indicator (fun _ => (1 : ℂ))
  have h₁ : Integrable χ := memLp_one_iff_integrable.mp
    (memLp_indicator_const 1 hs _ (Or.inr hfin))
  have h₂ : MemLp χ 2 volume := memLp_indicator_const 2 hs _ (Or.inr hfin)
  have he := ae_fourier_memLp_two_of_integrable h₁ h₂
  have hm := (memLp_congr_ae he).mp (Lp.memLp (𝓕 (h₂.toLp χ)))
  exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm

theorem integrable_rieszUnitCubeWeight (d : ℕ) : Integrable (rieszUnitCubeWeight d) :=
  integrable_fourierWeight_indicator (measurableSet_rieszUnitCube d)
    (by rw [volume_rieszUnitCube]; exact ENNReal.one_ne_top)

private theorem measurable_fourierWeight_indicator {s : Set (E d)} (hs : MeasurableSet s)
    (hfin : volume s ≠ ∞) :
    Measurable (fun w => ‖𝓕 (s.indicator (fun _ => (1 : ℂ))) w‖ ^ 2) := by
  have h : Integrable (s.indicator (fun _ => (1 : ℂ))) :=
    memLp_one_iff_integrable.mp (memLp_indicator_const 1 hs _ (Or.inr hfin))
  exact ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h).norm.pow
    2).measurable

theorem measurable_rieszUnitCubeWeight (d : ℕ) : Measurable (rieszUnitCubeWeight d) :=
  measurable_fourierWeight_indicator (measurableSet_rieszUnitCube d)
    (by rw [volume_rieszUnitCube]; exact ENNReal.one_ne_top)

private theorem integrable_windowErrorIntegrand (μ : Measure (E d)) [IsFiniteMeasure μ]
    {s : Set (E d)} (hs : MeasurableSet s) (hfin : volume s ≠ ∞)
    {a b : E d → ℂ} (ha : Measurable a) (hb : Measurable b)
    {A B : ℝ} (hA : ∀ x, ‖a x‖ ≤ A) (hB : ∀ x, ‖b x‖ ≤ B) :
    Integrable (fun z : E d × E d => ‖(b z.1 - a z.2) *
      𝓕 (s.indicator (fun _ => (1 : ℂ))) (z.1 - (2 * Real.pi)⁻¹ • z.2)‖ ^ 2)
      (volume.prod μ) := by
  let W (w : E d) := ‖𝓕 (s.indicator (fun _ => (1 : ℂ))) w‖ ^ 2
  have hW := integrable_fourierWeight_indicator hs hfin
  have hWm := measurable_fourierWeight_indicator hs hfin
  let V (z : E d × E d) := W (z.1 - (2 * Real.pi)⁻¹ • z.2)
  have hc : Continuous (fun z : E d × E d => z.1 - (2 * Real.pi)⁻¹ • z.2) := by
    fun_prop
  have hV : Measurable V := hWm.comp hc.measurable
  have hVi : Integrable V (volume.prod μ) := by
    refine (integrable_prod_iff' hV.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine ae_of_all _ fun ξ => ?_
      change Integrable (fun w => W (w - (2 * Real.pi)⁻¹ • ξ)) volume
      simp only [sub_eq_add_neg]
      exact (measurePreserving_add_right volume (-((2 * Real.pi)⁻¹ • ξ)))
        |>.integrable_comp_of_integrable hW
    · have he (ξ : E d) : (∫ w, ‖V (w, ξ)‖) = ∫ w, ‖W w‖ := by
        change (∫ w, ‖W (w - (2 * Real.pi)⁻¹ • ξ)‖) = _
        simpa only [sub_eq_add_neg] using integral_add_right_eq_self (fun w => ‖W w‖)
          (-((2 * Real.pi)⁻¹ • ξ))
      simp_rw [he]
      exact integrable_const _
  refine (hVi.const_mul ((B + A) ^ 2)).mono ?_ ?_
  · simp_rw [norm_mul, mul_pow]
    have hm : Measurable (fun z : E d × E d => b z.1 - a z.2) :=
      (hb.comp measurable_fst).sub (ha.comp measurable_snd)
    exact ((hm.norm.pow_const 2).mul hV).aestronglyMeasurable
  · refine ae_of_all _ fun z => ?_
    have h : ‖b z.1 - a z.2‖ ≤ B + A :=
      (norm_sub_le _ _).trans (add_le_add (hB _) (hA _))
    have hVz : 0 ≤ V z := sq_nonneg _
    rw [norm_mul, mul_pow, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hVz)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) hVz

private theorem integral_box_frequency_change (R : ℝ) (hR : R ≠ 0) (n : E d) (hn : ‖n‖ = 1)
    (ξ : E d) (a : ℂ) (b : E d → ℂ) :
    let s := rieszAnisotropicBox R hR n hn
    (∫ w, ‖(b w - a) * 𝓕 (s.indicator (fun _ => (1 : ℂ)))
        (w - (2 * Real.pi)⁻¹ • ξ)‖ ^ 2) =
      (volume s).toReal * ∫ w,
        ‖b ((2 * Real.pi)⁻¹ • ξ + anisotropicBoxFrequency R n w) - a‖ ^ 2 *
          rieszUnitCubeWeight d w := by
  dsimp only
  let s := rieszAnisotropicBox R hR n hn
  let V := (volume s).toReal
  let A := anisotropicBoxStretch R hR n hn
  let u := (2 * Real.pi)⁻¹ • ξ
  let F (w : E d) := ‖(b w - a) * 𝓕 (s.indicator (fun _ => (1 : ℂ))) (w - u)‖ ^ 2
  have hV : 0 < V := ENNReal.toReal_pos (volume_rieszAnisotropicBox_pos R hR n hn).ne'
    (volume_rieszAnisotropicBox_ne_top R hR n hn)
  have ht : (∫ w, F (A.symm w + u)) = V * ∫ w, F w := by
    rw [integral_comp_anisotropicBoxStretch_symm R hR n hn (fun w => F (w + u))]
    change V * (∫ w, F (w + u)) = _
    rw [integral_add_right_eq_self]
  have hf (w : E d) : F (A.symm w + u) =
      V ^ 2 * (‖b (u + anisotropicBoxFrequency R n w) - a‖ ^ 2 * rieszUnitCubeWeight d w) := by
    dsimp only [F]
    rw [add_sub_cancel_right, fourier_indicator_rieszAnisotropicBox R hR n hn]
    change ‖(b (A.symm w + u) - a) *
      (V • 𝓕 ((rieszUnitCube d).indicator (fun _ => (1 : ℂ))) (A (A.symm w)))‖ ^ 2 = _
    rw [A.apply_symm_apply, norm_mul, norm_smul, Real.norm_of_nonneg hV.le,
      add_comm (A.symm w) u, anisotropicBoxStretch_symm_apply]
    unfold rieszUnitCubeWeight
    ring
  simp_rw [hf, integral_const_mul] at ht
  exact (mul_left_cancel₀ hV.ne' (by rw [← ht, pow_two, mul_assoc])).symm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The diagonal Plancherel reduction on A_R □₀, divided by its volume.
The surviving Fourier weight is the fixed unit cube's weight. -/
theorem norm_sq_rieszAnisotropicBoxError_div
    (U : EuclideanSpace ℝ (Fin d) → H ≃ₗᵢ[ℂ] H)
    (hzero : ∀ f, U 0 f = f) (hadd : ∀ x y f, U (x + y) f = U x (U y f))
    (hcont : ∀ f, Continuous fun x => U x f)
    (R : ℝ) (hR : R ≠ 0) (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1)
    (a b : EuclideanSpace ℝ (Fin d) → ℂ) (ha : Measurable a) (hb : Measurable b)
    {A B : ℝ} (hA : ∀ ξ, ‖a ξ‖ ≤ A) (hB : ∀ w, ‖b w‖ ≤ B) (f : H) :
    let s := rieszAnisotropicBox R hR n hn
    let χ := s.indicator (fun _ => (1 : ℂ))
    let h₂ : MemLp χ 2 volume := memLp_indicator_const 2 (measurableSet_rieszAnisotropicBox R hR n hn)
      _ (Or.inr (volume_rieszAnisotropicBox_ne_top R hR n hn))
    ‖rieszSpatialMultiplier hb hB (rieszWindowedOrbit U f (hcont f) χ h₂) -
      rieszWindowedOrbit U (unitaryBoundedMultiplier U hzero hadd hcont a ha hA f)
        (hcont _) χ h₂‖ ^ 2 / (volume s).toReal =
      ∫ ξ, (∫ w, ‖b ((2 * Real.pi)⁻¹ • ξ + anisotropicBoxFrequency R n w) - a ξ‖ ^ 2 *
          rieszUnitCubeWeight d w)
        ∂(unitaryCoefficientMeasure U hzero hadd f (hcont f) : Measure (EuclideanSpace ℝ (Fin d))) := by
  dsimp only
  let μ : Measure (E d) := unitaryCoefficientMeasure U hzero hadd f (hcont f)
  let s := rieszAnisotropicBox R hR n hn
  let χ := s.indicator (fun _ => (1 : ℂ))
  let V := (volume s).toReal
  have hs := measurableSet_rieszAnisotropicBox R hR n hn
  have ht := volume_rieszAnisotropicBox_ne_top R hR n hn
  have h₁ : Integrable χ := memLp_one_iff_integrable.mp (memLp_indicator_const 1 hs _ (Or.inr ht))
  have hV : V ≠ 0 := (ENNReal.toReal_pos (volume_rieszAnisotropicBox_pos R hR n hn).ne' ht).ne'
  rw [norm_sq_rieszWindowError_div U hzero hadd hcont χ h₁]
  rw [integral_integral_swap (integrable_windowErrorIntegrand μ hs ht ha hb hA hB)]
  dsimp only [χ, s]
  simp_rw [integral_box_frequency_change R hR n hn _ _ b]
  rw [integral_const_mul, mul_div_cancel_left₀ _ hV]

end SpontaneousStochasticity.Riesz
