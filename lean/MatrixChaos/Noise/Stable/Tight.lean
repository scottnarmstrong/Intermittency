module

public import MatrixChaos.Frozen.Defs.noiseRho
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Tightness forces the rescaled characteristic functions to tend to one

`sections/10-pf-noise.tex:56–57` (Step 5): if `(M_t(f))_t` were tight, then `ρ_t⁻¹ tr M_t(f) → 0` in
probability as `ρ_t → ∞`, so `E[e^{iρ_t⁻¹ tr M_t(f)}] → 1`. -/

public section

open MeasureTheory Matrix Filter Topology
open scoped NNReal ENNReal

namespace MatrixChaos.Noise

variable {d : ℕ}

/-- `ρ_t → ∞` for `γ ≥ d`. -/
theorem stable_tendsto_noiseRho {γ : ℝ} (hγ : (d : ℝ) ≤ γ) :
    Tendsto (noiseRho d γ) atTop atTop := by
  have h1 : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.2 tendsto_id
  by_cases h : γ = d
  · have : noiseRho d γ = fun t : ℝ≥0 => Real.sqrt t := by
      funext t
      simp [noiseRho, h]
    rw [this]
    exact Real.tendsto_sqrt_atTop.comp h1
  · have hlt : 0 < γ - d := sub_pos.2 (lt_of_le_of_ne hγ (Ne.symm h))
    have : noiseRho d γ = fun t : ℝ≥0 => Real.exp ((γ - d) * t / 2) := by
      funext t
      simp [noiseRho, h]
    rw [this]
    exact Real.tendsto_exp_atTop.comp ((h1.const_mul_atTop hlt).atTop_div_const two_pos)

/-- If the laws of `Y t` are tight and `c t → ∞`, then `E[exp(i ℓ(Y t) / c t)] → 1` for every
continuous `ℓ`. -/
theorem stable_tendsto_integral_exp_one_of_tight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ} (hY : ∀ t, Measurable (Y t))
    (htight : IsTightMeasureSet (Set.range fun t => P.map (Y t)))
    {ℓ : Matrix (Fin d) (Fin d) ℝ → ℝ} (hℓ : Continuous ℓ) {c : ℝ≥0 → ℝ}
    (hc : Tendsto c atTop atTop) :
    Tendsto (fun t => ∫ ω, Complex.exp (((c t)⁻¹ * ℓ (Y t ω) : ℝ) * Complex.I) ∂P) atTop
      (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨K, hK, hKt⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight
    (ENNReal.ofReal (ε / 4)) (by positivity)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hℓ.continuousOn
  filter_upwards [hc.eventually_ge_atTop (max R 0 / (ε / 4)), hc.eventually_gt_atTop 0] with t ht ht0
  set F : Ω → ℂ := fun ω => Complex.exp (((c t)⁻¹ * ℓ (Y t ω) : ℝ) * Complex.I) with hF
  have hFm : Measurable F :=
    Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (measurable_const.mul (hℓ.measurable.comp (hY t)))).mul_const _)
  have hFint : Integrable F P :=
    Integrable.of_bound hFm.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      exact (Complex.norm_exp_ofReal_mul_I _).le)
  have hKm : MeasurableSet (Y t ⁻¹' Kᶜ) := (hY t) hK.isClosed.isOpen_compl.measurableSet
  have hbad : P.real (Y t ⁻¹' Kᶜ) ≤ ε / 4 := by
    have := hKt (P.map (Y t)) ⟨t, rfl⟩
    rw [Measure.map_apply (hY t) hK.isClosed.isOpen_compl.measurableSet] at this
    exact (ENNReal.toReal_le_of_le_ofReal hε4.le this)
  have hbound : ∀ ω, ‖F ω - 1‖ ≤ ε / 4 + 2 * (Y t ⁻¹' Kᶜ).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hω : Y t ω ∈ K
    · have hω' : ω ∉ Y t ⁻¹' Kᶜ := fun h => h hω
      rw [Set.indicator_of_notMem hω', mul_zero, add_zero]
      have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := (c t)⁻¹ * ℓ (Y t ω))
      rw [mul_comm Complex.I] at this
      refine this.trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos ht0, ← div_eq_inv_mul,
        div_le_iff₀ ht0]
      have := hR _ hω
      rw [Real.norm_eq_abs] at this
      calc |ℓ (Y t ω)| ≤ max R 0 := this.trans (le_max_left _ _)
        _ ≤ ε / 4 * c t := by rwa [div_le_iff₀ hε4, mul_comm] at ht
    · have hω' : ω ∈ Y t ⁻¹' Kᶜ := hω
      rw [Set.indicator_of_mem hω', mul_one]
      have h1 : ‖F ω‖ = 1 := Complex.norm_exp_ofReal_mul_I _
      calc ‖F ω - 1‖ ≤ ‖F ω‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [h1]; norm_num
        _ ≤ _ := by linarith
  have hg : Integrable (fun ω => ε / 4 + 2 * (Y t ⁻¹' Kᶜ).indicator (fun _ => (1 : ℝ)) ω) P :=
    (integrable_const _).add (((integrable_const (1 : ℝ)).indicator hKm).const_mul _)
  have h2 := norm_integral_le_of_norm_le hg (ae_of_all _ hbound)
  have e1 : ∫ ω, (F ω - 1) ∂P = ∫ ω, F ω ∂P - 1 := by
    rw [integral_sub hFint (integrable_const _)]
    simp
  have e2 : ∫ ω, (ε / 4 + 2 * (Y t ⁻¹' Kᶜ).indicator (fun _ => (1 : ℝ)) ω) ∂P =
      ε / 4 + 2 * P.real (Y t ⁻¹' Kᶜ) := by
    rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hKm).const_mul _),
      integral_const_mul, integral_indicator_const _ hKm]
    simp
  rw [e1, e2] at h2
  rw [dist_eq_norm]
  linarith

/-- If `V ≥ 0` and `E[exp(-V/2)] = 1`, then `V = 0` almost surely. -/
theorem stable_ae_eq_zero_of_integral_exp_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V : Ω → ℝ} (hV : ∀ ω, 0 ≤ V ω)
    (h : ∫ ω, ((Real.exp (-V ω / 2) : ℝ) : ℂ) ∂P = 1) : ∀ᵐ ω ∂P, V ω = 0 := by
  rw [integral_complex_ofReal] at h
  have h1 : ∫ ω, Real.exp (-V ω / 2) ∂P = 1 := by exact_mod_cast h
  have hint : Integrable (fun ω => Real.exp (-V ω / 2)) P := by
    by_contra hn
    rw [integral_undef hn] at h1
    exact zero_ne_one h1
  have hle : ∀ ω, Real.exp (-V ω / 2) ≤ 1 := fun ω =>
    Real.exp_le_one_iff.2 (by linarith [hV ω])
  have h2 : ∫ ω, (1 - Real.exp (-V ω / 2)) ∂P = 0 := by
    rw [integral_sub (integrable_const _) hint, h1]
    simp
  have h3 := (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.2 (hle ω))
    ((integrable_const _).sub hint)).1 h2
  filter_upwards [h3] with ω hω
  have : Real.exp (-V ω / 2) = 1 := by
    have : 1 - Real.exp (-V ω / 2) = 0 := hω
    linarith
  have := Real.exp_eq_one_iff _ |>.1 this
  linarith

end MatrixChaos.Noise
