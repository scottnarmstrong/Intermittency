module

public import Mathlib.Analysis.Distribution.Sobolev
import SpontaneousStochasticity.Fractional.Translation
import SpontaneousStochasticity.Fractional.BesselNorm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The Plancherel bound for translations of a Bessel-potential function

Step 1 of 06:91–95 on a finite-dimensional inner product space `E`: if `u ∈ L²(E)` has
`besselPotential s u = v` with `‖v‖ ≤ C` and `0 < s ≤ 1`, then
`∫ |u (x + h) - u x|² ≤ 4 (2π)² ‖h‖^{2s} C²`
(Plancherel, `fourier_translate_ae`, and `|e^{iθ} - 1| ≤ min 2 |θ| ≤ 2 |θ|^s`).
-/

public section

open MeasureTheory FourierTransform TemperedDistribution SpontaneousStochasticity
open scoped ENNReal FourierTransform SchwartzMap

namespace LagrangianIntermittency

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma lrinc_phase_sub_one_sq_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (h ξ : E) :
    ‖Fractional.translationPhase h ξ - 1‖ ^ 2 ≤
      4 * (2 * Real.pi) ^ 2 * ‖h‖ ^ (2 * s) * (1 + ‖ξ‖ ^ 2) ^ s := by
  set t : ℝ := 2 * Real.pi * (‖h‖ * ‖ξ‖) with ht
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have ht0 : 0 ≤ t := by positivity
  have hm1 : ‖Fractional.translationPhase h ξ - 1‖ ≤ t := by
    unfold Fractional.translationPhase
    rw [Real.fourierChar_apply, mul_comm (((2 * Real.pi * inner ℝ h ξ : ℝ) : ℂ))]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, ht, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm h ξ)) (by positivity)
  have hm2 : ‖Fractional.translationPhase h ξ - 1‖ ≤ 2 := by
    calc _ ≤ ‖Fractional.translationPhase h ξ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Fractional.norm_translationPhase]; norm_num
  have h4 : ‖Fractional.translationPhase h ξ - 1‖ ^ 2 ≤ 4 * t ^ (2 * s) := by
    rcases le_total t 1 with h1 | h1
    · have : t ^ (2 : ℝ) ≤ t ^ (2 * s) :=
        Real.rpow_le_rpow_of_exponent_ge' ht0 h1 (by linarith) (by linarith)
      have h2 : ‖Fractional.translationPhase h ξ - 1‖ ^ 2 ≤ t ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hm1 2
      rw [Real.rpow_two] at this
      have := Real.rpow_nonneg ht0 (2 * s)
      linarith
    · have : 1 ≤ t ^ (2 * s) := Real.one_le_rpow h1 (by linarith)
      nlinarith [norm_nonneg (Fractional.translationPhase h ξ - 1)]
  have h5 : t ^ (2 * s) ≤ (2 * Real.pi) ^ 2 * ‖h‖ ^ (2 * s) * (1 + ‖ξ‖ ^ 2) ^ s := by
    have e1 : t ^ (2 * s) = (2 * Real.pi) ^ (2 * s) * ‖h‖ ^ (2 * s) * ‖ξ‖ ^ (2 * s) := by
      rw [ht, Real.mul_rpow (x := 2 * Real.pi) (y := ‖h‖ * ‖ξ‖) (by positivity) (by positivity),
        Real.mul_rpow (x := ‖h‖) (y := ‖ξ‖) (by positivity) (by positivity), mul_assoc]
    have e2 : ‖ξ‖ ^ (2 * s) ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
      rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hs0.le
    have e3 : (2 * Real.pi) ^ (2 * s) ≤ (2 * Real.pi) ^ 2 := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hπ (by linarith)
    rw [e1]
    have := Real.rpow_nonneg (norm_nonneg h) (2 * s)
    have := Real.rpow_nonneg (norm_nonneg ξ) (2 * s)
    calc _ ≤ (2 * Real.pi) ^ 2 * ‖h‖ ^ (2 * s) * ‖ξ‖ ^ (2 * s) := by gcongr
      _ ≤ _ := by gcongr
  nlinarith

/-- **Plancherel bound for translations** (06:93): `∫ ‖u (x + h) - u x‖² ≤ 4 (2π)² ‖h‖^{2s} C²`
when `u ∈ L²` has Bessel potential of order `s ∈ (0,1]` of norm at most `C`. -/
theorem lrinc_translate_lintegral_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (u : Lp ℂ 2 (volume : Measure E))
    {C : ℝ} (hC : ∃ v : Lp ℂ 2 (volume : Measure E), besselPotential E ℂ s (u : 𝓢'(E, ℂ)) = v ∧ ‖v‖ ≤ C)
    (h : E) :
    ∫⁻ x, ‖u (x + h) - u x‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * (2 * Real.pi) ^ 2 * ‖h‖ ^ (2 * s)) * ENNReal.ofReal C ^ 2 := by
  have hC0 : 0 ≤ C := by obtain ⟨v, -, hv⟩ := hC; exact (norm_nonneg _).trans hv
  have hB := (Fractional.exists_besselPotential_eq_lp_norm_le_iff s u hC0).mp hC
  set T := Lp.compMeasurePreserving (fun x : E => x + h) (measurePreserving_add_right volume h) u
  have hD : ∀ᵐ x : E, (T - u) x = u (x + h) - u x := by
    filter_upwards [Lp.coeFn_sub T u, Lp.coeFn_compMeasurePreserving u
      (measurePreserving_add_right volume h)] with x h1 h2
    rw [h1, Pi.sub_apply, h2]; rfl
  have hF : ∀ᵐ ξ : E, ((𝓕 (T - u) : Lp ℂ 2 (volume : Measure E)) ξ) =
      (Fractional.translationPhase h ξ - 1) * (𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ := by
    filter_upwards [Fractional.fourier_translate_ae h u,
      Lp.coeFn_sub (𝓕 T : Lp ℂ 2 (volume : Measure E)) (𝓕 u)] with ξ h1 h2
    have h1' : (𝓕 T : Lp ℂ 2 (volume : Measure E)) ξ =
        Fractional.translationPhase h ξ * (𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ := h1
    have hl : (𝓕 (T - u) : Lp ℂ 2 (volume : Measure E)) = 𝓕 T - 𝓕 u := map_sub _ _ _
    rw [hl, h2, Pi.sub_apply, h1', sub_mul, one_mul]
  have hnorm : ∫⁻ x, ‖(T - u) x‖ₑ ^ 2 = ∫⁻ ξ, ‖(𝓕 (T - u) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2 := by
    rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _),
      Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _),
      ← Lp.enorm_def, ← Lp.enorm_def]
    congr 1
    rw [← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
  calc ∫⁻ x, ‖u (x + h) - u x‖ₑ ^ 2 = ∫⁻ x, ‖(T - u) x‖ₑ ^ 2 :=
        lintegral_congr_ae (hD.mono fun x hx => by simp only [hx])
    _ = ∫⁻ ξ, ‖(𝓕 (T - u) : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2 := hnorm
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (4 * (2 * Real.pi) ^ 2 * ‖h‖ ^ (2 * s)) *
          (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s) * ‖(𝓕 u : Lp ℂ 2 (volume : Measure E)) ξ‖ₑ ^ 2) := by
        refine lintegral_mono_ae (hF.mono fun ξ hξ => ?_)
        rw [hξ, enorm_mul, mul_pow, ← mul_assoc, mul_comm (ENNReal.ofReal _) (ENNReal.ofReal _)]
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [lrinc_phase_sub_one_sq_le hs0 hs1 h ξ]
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right hB _
end LagrangianIntermittency
