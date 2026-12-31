module

public import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Fourier.LpSpace

/-!
# Fourier transform of a dilated Schwartz function

`𝓕 (φ(c ·)) (ξ) = c^{-d} 𝓕 φ (ξ / c)` for `c > 0`; used to dilate the Bessel carrier.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform SchwartzMap
open scoped SchwartzMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The Schwartz function `x ↦ φ (c x)`. -/
@[expose] noncomputable def ivsobDil (c : ℝ) (hc : c ≠ 0) : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) : E ≃L[ℝ] E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem ivsobDil_apply (c : ℝ) (hc : c ≠ 0) (φ : 𝓢(E, ℂ)) (x : E) : ivsobDil c hc φ x = φ (c • x) := rfl

theorem fourier_ivsobDil (c : ℝ) (hc : c ≠ 0) (φ : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (ivsobDil c hc φ) ξ = ((|c| ^ Module.finrank ℝ E)⁻¹ : ℝ) • 𝓕 φ (c⁻¹ • ξ) := by
  have h1 (ψ : 𝓢(E, ℂ)) (ξ : E) : 𝓕 ψ ξ = ∫ v, 𝐞 (-inner ℝ v ξ) • ψ v := by
    rw [fourier_coe, Real.fourier_eq]
  have h2 := Measure.integral_comp_smul (volume : Measure E)
    (fun w : E ↦ 𝐞 (-inner ℝ w (c⁻¹ • ξ)) • φ w) c
  rw [h1, h1]
  simp only [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ hc,
    one_mul, abs_inv, abs_pow, ivsobDil_apply] at h2 ⊢
  rw [← h2]

local notation "L²" => Lp (α := E) ℂ 2 volume

/-- The dilate of an `L²` function is in `L²`. -/
theorem ivsob_exists_dilate (u : L²) {c : ℝ} (hc : c ≠ 0) :
    ∃ w : L², (w : E → ℂ) =ᵐ[volume] fun x ↦ u (c • x) := by
  have h := (Lp.memLp u).smul_measure (c := ENNReal.ofReal (|(c ^ Module.finrank ℝ E)⁻¹|)) (by simp)
  rw [← Measure.map_addHaar_smul (volume : Measure E) hc] at h
  exact ⟨((h.comp_of_map (aemeasurable_id.const_smul c))).toLp _, MemLp.coeFn_toLp _⟩

/-- Fourier transform of a dilated `L²` function. -/
theorem ivsob_fourier_dilate (u w h : L²) {c : ℝ} (hc : c ≠ 0)
    (hw : (w : E → ℂ) =ᵐ[volume] fun x ↦ u (c • x))
    (hh : (h : E → ℂ) =ᵐ[volume] fun ξ ↦ ((|c| ^ Module.finrank ℝ E)⁻¹ : ℝ) • (𝓕 u : L²) (c⁻¹ • ξ)) :
    (𝓕 w : L²) = h := by
  refine (LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (E := E) (F := ℂ)
    (p := 2) (μ := volume))) (a₁ := 𝓕 w) (a₂ := h) ?_
  ext φ
  set n := Module.finrank ℝ E
  have hk : (|c| ^ n : ℝ) ≠ 0 := pow_ne_zero _ (abs_ne_zero.2 hc)
  show (Lp.toTemperedDistribution (𝓕 w : L²) : 𝓢'(E, ℂ)) φ = (Lp.toTemperedDistribution h : 𝓢'(E, ℂ)) φ
  rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
  -- `∫ 𝓕φ x • w x = ∫ 𝓕ψ y • u y` for `ψ = φ(c ·)`
  have h1 : ∫ x, (𝓕 φ) x • w x = ∫ y, (𝓕 (ivsobDil c hc φ)) y • u y := by
    have := Measure.integral_comp_smul (volume : Measure E)
      (fun y : E ↦ (𝓕 φ) (c⁻¹ • y) • u y) c
    simp only [inv_smul_smul₀ hc, abs_inv, abs_pow] at this
    have e : ∫ x, (𝓕 φ) x • w x = ∫ x, (𝓕 φ) x • u (c • x) :=
      integral_congr_ae (hw.mono fun x hx ↦ by simp only [hx])
    rw [e, this]
    simp only [fourier_ivsobDil, smul_assoc]
    rw [integral_smul]
  have h2 : ∫ y, (ivsobDil c hc φ) y • (𝓕 u : L²) y = ∫ x, φ x • h x := by
    have := Measure.integral_comp_smul (volume : Measure E)
      (fun x : E ↦ φ x • (𝓕 u : L²) (c⁻¹ • x)) c
    simp only [inv_smul_smul₀ hc, abs_inv, abs_pow] at this
    have e : ∫ x, φ x • h x = ∫ x, (|c| ^ n)⁻¹ • (φ x • (𝓕 u : L²) (c⁻¹ • x)) :=
      integral_congr_ae (hh.mono fun x hx ↦ by simp only [hx, smul_comm (φ x)])
    rw [e, integral_smul, ← this]
    rfl
  rw [h1, ← h2, ← Lp.toTemperedDistribution_apply, ← Lp.toTemperedDistribution_apply,
    ← TemperedDistribution.fourier_apply, Lp.fourier_toTemperedDistribution_eq]

end IntermittentField
