module

public import SpontaneousStochasticity.Fractional.BesselNorm
public import SpontaneousStochasticity.Frozen.Defs.HasSobolevNormLE
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Fourier side of SS's `HasSobolevNormLE` for `L¹ ∩ L²` functions

For `f ∈ L¹ ∩ L²` the `L²`-Fourier transform of `f` agrees almost everywhere with the Fourier
integral, so `HasSobolevNormLE s f C` is the weighted `L²` bound
`∫ (1+|ξ|²)^s |𝓕 f(ξ)|² dξ ≤ C²` (`0 ≤ C`), with Mathlib's normalisation `e^{-2πi⟨x,ξ⟩}`.
-/

public section

namespace IntermittentField

open MeasureTheory TemperedDistribution FourierTransform SpontaneousStochasticity
open scoped ENNReal SchwartzMap

variable {d : ℕ}

/-- For `f ∈ L¹ ∩ L²` the `L²` Fourier transform is the Fourier integral, almost everywhere. -/
theorem sgdual_lpFourier_ae {f : EuclideanSpace ℝ (Fin d) → ℂ} (h1 : Integrable f)
    (h2 : MemLp f 2) : ((𝓕 (h2.toLp f) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
      EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 𝓕 f := by
  set u := h2.toLp f with hu
  have hfc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h1
  refine ae_eq_of_integral_contDiff_smul_eq ?_ ?_ ?_
  · exact (Lp.memLp (𝓕 u)).locallyIntegrable (by norm_num)
  · exact hfc.locallyIntegrable
  · intro g hg hc
    let gS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := (hc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hg)
    have hgS : ∀ x, gS x = (g x : ℂ) := fun _ => rfl
    have hgi : Integrable (fun x => (g x : ℂ)) := (gS.integrable (μ := volume))
    have h1' := congrArg (fun T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ) => T gS)
      (Lp.fourier_toTemperedDistribution_eq u)
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply] at h1'
    have h2' := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (EuclideanSpace ℝ (Fin d)))
      (μ := volume) (ν := volume) Real.continuous_fourierChar continuous_inner h1 hgi
    have hflip : (innerₗ (EuclideanSpace ℝ (Fin d))).flip = innerₗ (EuclideanSpace ℝ (Fin d)) :=
      LinearMap.ext fun x => LinearMap.ext fun y => real_inner_comm x y
    rw [hflip] at h2'
    have hF : ∀ x, VectorFourier.fourierIntegral 𝐞 volume (innerₗ (EuclideanSpace ℝ (Fin d)))
        (fun x => (g x : ℂ)) x = 𝓕 gS x := fun x => by
      rw [SchwartzMap.fourier_coe]; rfl
    simp only [hF] at h2'
    have e1 : ∫ x, 𝓕 gS x • u x = ∫ x, 𝓕 gS x • f x :=
      integral_congr_ae (by
        filter_upwards [h2.coeFn_toLp] with x hx
        rw [hu, hx])
    simp only [Complex.real_smul]
    simp only [hgS, smul_eq_mul] at h1' h2' ⊢
    simp only [smul_eq_mul] at e1
    have h3 : ∫ x, 𝓕 f x * (g x : ℂ) = ∫ x, f x * 𝓕 gS x := h2'
    rw [← h1', e1]
    calc ∫ x, 𝓕 gS x * f x = ∫ x, f x * 𝓕 gS x := integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
      _ = ∫ x, 𝓕 f x * (g x : ℂ) := h3.symm
      _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

/-- For `f ∈ L¹ ∩ L²`, `HasSobolevNormLE s f C` is the weighted Fourier bound
`∫ (1+|ξ|²)^s |𝓕 f|² ≤ C²` with `0 ≤ C`. -/
theorem sgdual_hasSobolevNormLE_iff (s : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h1 : Integrable f) (h2 : MemLp f 2) (C : ℝ) :
    HasSobolevNormLE s (fun y : Homogenization.Vec d => f (WithLp.toLp 2 y)) C ↔
      0 ≤ C ∧ ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
        ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((f x : ℝ) : ℂ)) ξ‖ₑ ^ 2 ≤ ENNReal.ofReal C ^ 2 := by
  have hc : MemLp (fun x : EuclideanSpace ℝ (Fin d) => ((f x : ℝ) : ℂ)) 2 := h2.ofReal
  set u := hc.toLp _ with hu
  have hfu : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), (u x) = ((f x : ℝ) : ℂ) :=
    hc.coeFn_toLp
  have hF : (fun ξ => ‖(𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ξ‖ₑ) =ᵐ[volume]
      fun ξ => ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((f x : ℝ) : ℂ)) ξ‖ₑ := by
    filter_upwards [sgdual_lpFourier_ae h1.ofReal hc] with ξ hξ using congrArg (‖·‖ₑ) hξ
  have hI : (∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖(𝓕 u : Lp ℂ 2 (volume :
      Measure (EuclideanSpace ℝ (Fin d)))) ξ‖ₑ ^ (2 : ℕ)) = ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) *
        ‖𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((f x : ℝ) : ℂ)) ξ‖ₑ ^ 2 :=
    lintegral_congr_ae (by filter_upwards [hF] with ξ hξ using by rw [hξ])
  constructor
  · rintro ⟨w, v, hw, hv, hC⟩
    have hwu : w = u := Lp.ext (by filter_upwards [hw, hfu] with x h h'; rw [h', ← h])
    have hC0 : 0 ≤ C := (norm_nonneg v).trans hC
    refine ⟨hC0, ?_⟩
    rw [← hI]
    exact (Fractional.exists_besselPotential_eq_lp_norm_le_iff s u hC0).mp ⟨v, hwu ▸ hv, hC⟩
  · rintro ⟨hC0, hle⟩
    obtain ⟨v, hv, hvC⟩ := (Fractional.exists_besselPotential_eq_lp_norm_le_iff s u hC0).mpr (hI ▸ hle)
    exact ⟨u, v, hfu, hv, hvC⟩

/-- Plancherel for `f ∈ L¹ ∩ L²`: `∫ |𝓕 f|² = ∫ |f|²` in `ℝ≥0∞`. -/
theorem sgdual_lintegral_fourier_sq {f : EuclideanSpace ℝ (Fin d) → ℂ} (h1 : Integrable f)
    (h2 : MemLp f 2) : ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  set u := h2.toLp f
  have e1 : ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ^ 2 = ∫⁻ ξ, ‖(𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ
      (Fin d)))) ξ‖ₑ ^ 2 :=
    lintegral_congr_ae (by filter_upwards [sgdual_lpFourier_ae h1 h2] with ξ hξ using by rw [hξ])
  have e2 : ∫⁻ x, ‖f x‖ₑ ^ 2 = ∫⁻ x, ‖(u : EuclideanSpace ℝ (Fin d) → ℂ) x‖ₑ ^ 2 :=
    lintegral_congr_ae (by filter_upwards [h2.coeFn_toLp] with x hx using by rw [hx])
  rw [e1, e2, Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _),
    Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _), ← Lp.enorm_def,
    ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]

end IntermittentField
