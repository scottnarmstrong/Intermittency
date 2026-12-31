module

public import IntermittentField.Signed.Mollify.Conv
import IntermittentField.Signed.Mollify.Symbol
import SpontaneousStochasticity.Endpoint.FourierConvolution
import SpontaneousStochasticity.Fractional.BesselNorm

/-!
# `S_ε` is a contraction on `H^s` and converges strongly to the identity

`sections/07-inviscid.tex:225`: "`S_ε` converges strongly to the identity on these spaces", for every
mollifier `ρ` of `sections/01-statements.tex:199-202` and `ε ↓ 0`. On the Fourier side `S_ε` is the multiplier
`𝓕ρ(ε ·)`, with `|𝓕ρ_ε| ≤ 1` and `𝓕ρ_ε → 1` pointwise (`Symbol.lean`); strong convergence is dominated
convergence. The carrier is SS's `HasSobolevNormLE` (Bessel potentials), for every order `s`.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform TemperedDistribution SpontaneousStochasticity Filter Topology
open scoped Convolution ENNReal

variable {d : ℕ}

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
local notation "smulℂ" => ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- The representatives of `S_ε f` in terms of those of `f`. -/
private theorem sgmol_rep {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hsupp : tsupport ρ ⊆ Metric.ball 0 1)
    {ε : ℝ} (hε : 0 < ε) {s : ℝ} {f : E → ℝ} (u v : L²)
    (hu : (u : E → ℂ) =ᵐ[volume] fun x ↦ (f x : ℂ))
    (huv : besselPotential E ℂ s (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v) :
    ∃ u' v' : L², (u' : E → ℂ) =ᵐ[volume] (fun x ↦ (sgmolS ρ ε f x : ℂ)) ∧
      besselPotential E ℂ s (Lp.toTemperedDistribution u') = Lp.toTemperedDistribution v' ∧
      ((𝓕 v' : L²) : E → ℂ) =ᵐ[volume] (fun ξ ↦ 𝓕 (fun x ↦ (sgmolRho ρ ε x : ℂ)) ξ * (𝓕 v : L²) ξ) := by
  obtain ⟨u', v', h1, h2, -, h4⟩ := sgmol_exists_conv (sgmolRho_contDiff hρ ε)
    (sgmolRho_hasCompactSupport hsupp hε) s u v huv
  refine ⟨u', v', h1.trans (.of_forall fun x ↦ ?_), h2, h4⟩
  rw [convolution_congr smulℂ Filter.EventuallyEq.rfl hu, convolution_def]
  show _ = ((sgmolS ρ ε f x : ℝ) : ℂ)
  rw [sgmolS_apply_eq_convolution, convolution_def, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp [Complex.real_smul]

/-- **`S_ε` does not increase the `H^s` norm** (07:225): `‖S_ε f‖_{H^s} ≤ ‖f‖_{H^s}`, for every order `s`. -/
theorem sgmol_norm_le {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hnn : ∀ x, 0 ≤ ρ x)
    (hint : ∫ x, ρ x = 1) (hsupp : tsupport ρ ⊆ Metric.ball 0 1) (s : ℝ) {f : E → ℝ} {C : ℝ}
    (hf : HasSobolevNormLE s (fun y : Homogenization.Vec d ↦ f (WithLp.toLp 2 y)) C) {ε : ℝ}
    (hε : 0 < ε) :
    HasSobolevNormLE s (fun y : Homogenization.Vec d ↦ sgmolS ρ ε f (WithLp.toLp 2 y)) C := by
  obtain ⟨u, v, hu, huv, hvC⟩ := hf
  obtain ⟨u', v', hu', hu'v', hv'⟩ := sgmol_rep hρ hsupp hε u v (f := f) hu huv
  refine ⟨u', v', hu', hu'v', le_trans ?_ hvC⟩
  rw [← Lp.norm_fourier_eq v', ← Lp.norm_fourier_eq v, ← one_mul ‖𝓕 v‖]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hv'] with ξ h
  rw [h, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have := sgmol_norm_fourier_le_one (κ := sgmolRho ρ ε) (fun x ↦ sgmolRho_nonneg hnn hε x)
    (integral_sgmolRho hint hε) ξ
  simpa using this

/-- Dominated convergence for a family of Fourier multipliers `m ε → 1` on `L²`. -/
private theorem sgmol_symbol_tendsto (v : L²) (m : ℝ → E → ℂ)
    (hmeas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Measurable (m ε))
    (hb : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ ξ, ‖m ε ξ - 1‖ ≤ 2)
    (hlim : ∀ ξ, Tendsto (fun ε ↦ m ε ξ) (𝓝[>] (0 : ℝ)) (𝓝 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w : L², ((𝓕 w : L²) : E → ℂ) =ᵐ[volume]
      (fun ξ ↦ m ε ξ * (𝓕 v : L²) ξ) → ‖w - v‖ ≤ δ := by
  let F (ε : ℝ) (ξ : E) : ℝ≥0∞ := ‖m ε ξ - 1‖ₑ ^ 2 * ‖(𝓕 v : L²) ξ‖ₑ ^ 2
  have hFv : ∫⁻ ξ, ‖(𝓕 v : L²) ξ‖ₑ ^ 2 ≠ ∞ := by
    rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _), ← Lp.enorm_def]
    finiteness
  have hT : Tendsto (fun ε ↦ ∫⁻ ξ, F ε ξ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have H := tendsto_lintegral_filter_of_dominated_convergence (μ := (volume : Measure E))
      (l := 𝓝[>] (0 : ℝ)) (F := F) (f := fun _ ↦ 0) (fun ξ ↦ 4 * ‖(𝓕 v : L²) ξ‖ₑ ^ 2)
      (hmeas.mono fun ε hε ↦ ((hε.sub measurable_const).enorm.pow_const _).mul
        ((Lp.stronglyMeasurable _).measurable.enorm.pow_const _))
      (hb.mono fun ε hε ↦ .of_forall fun ξ ↦ by
        have h2 : ‖m ε ξ - 1‖ₑ ≤ 2 := by
          rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]
          exact ENNReal.ofReal_le_ofReal (hε ξ)
        calc F ε ξ ≤ 2 ^ 2 * ‖(𝓕 v : L²) ξ‖ₑ ^ 2 := mul_le_mul' (pow_le_pow_left' h2 2) le_rfl
          _ = _ := by norm_num)
      (by rw [lintegral_const_mul' _ _ (by norm_num)]; exact ENNReal.mul_ne_top (by norm_num) hFv)
      (.of_forall fun ξ ↦ by
        have h := (hlim ξ).sub (tendsto_const_nhds (x := (1 : ℂ)))
        rw [sub_self] at h
        have hn : Tendsto (fun ε ↦ ‖m ε ξ - 1‖ₑ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using h.enorm
        have hb' : ‖(𝓕 v : L²) ξ‖ₑ ^ 2 ≠ ∞ := by finiteness
        have := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.pow (n := 2) hn) (Or.inr hb')
        simpa only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] using this)
    simpa using H
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hT) (ENNReal.ofReal δ ^ 2)
    (ENNReal.pow_pos (ENNReal.ofReal_pos.2 hδ) 2)] with ε hε w hw
  have hF : ((𝓕 (w - v) : L²) : E → ℂ) =ᵐ[volume] fun ξ ↦ (m ε ξ - 1) * (𝓕 v : L²) ξ := by
    rw [show (𝓕 (w - v) : L²) = 𝓕 w - 𝓕 v from (Lp.fourierTransformₗᵢ E ℂ).map_sub _ _]
    filter_upwards [Lp.coeFn_sub (𝓕 w : L²) (𝓕 v), hw] with ξ h1 h2
    rw [h1, Pi.sub_apply, h2, sub_mul, one_mul]
  have he : ∫⁻ ξ, ‖(𝓕 (w - v) : L²) ξ‖ₑ ^ 2 = ∫⁻ ξ, F ε ξ :=
    lintegral_congr_ae (by filter_upwards [hF] with ξ h; rw [h, enorm_mul, mul_pow])
  have hE : ‖w - v‖ₑ ^ 2 = ∫⁻ ξ, F ε ξ := by
    rw [← he, Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _), ← Lp.enorm_def,
      ← enorm_norm (𝓕 (w - v) : L²), Lp.norm_fourier_eq, enorm_norm]
  have h2 : ‖w - v‖ₑ ≤ ENNReal.ofReal δ := (ENNReal.pow_le_pow_left_iff (by norm_num)).1 (hE ▸ hε)
  rw [← ofReal_norm] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hδ.le).1 h2

/-- **`S_ε → id` strongly on `H^s`** (07:225), for every mollifier `ρ` of the statement and `ε ↓ 0`:
`‖S_ε f - f‖_{H^s} ≤ δ` for all small `ε`, for every `δ > 0` and every order `s`. -/
theorem sgmol_tendsto {ρ : E → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (hnn : ∀ x, 0 ≤ ρ x)
    (hint : ∫ x, ρ x = 1) (hsupp : tsupport ρ ⊆ Metric.ball 0 1) (s : ℝ) {f : E → ℝ} {C : ℝ}
    (hf : HasSobolevNormLE s (fun y : Homogenization.Vec d ↦ f (WithLp.toLp 2 y)) C) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), HasSobolevNormLE s
      (fun y : Homogenization.Vec d ↦ sgmolS ρ ε f (WithLp.toLp 2 y) - f (WithLp.toLp 2 y)) δ := by
  obtain ⟨u, v, hu, huv, -⟩ := hf
  have hcont {ε : ℝ} (hε : 0 < ε) : Continuous (𝓕 (fun x : E ↦ (sgmolRho ρ ε x : ℂ))) := by
    rw [show (𝓕 (fun x : E ↦ (sgmolRho ρ ε x : ℂ))) = _ from rfl]
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      (((sgmolRho_contDiff hρ ε).continuous.integrable_of_hasCompactSupport
        (sgmolRho_hasCompactSupport hsupp hε)).ofReal)
  have hbd {ε : ℝ} (hε : 0 < ε) (ξ : E) :
      ‖𝓕 (fun x : E ↦ (sgmolRho ρ ε x : ℂ)) ξ - 1‖ ≤ 2 * Real.pi * ε * ‖ξ‖ :=
    sgmol_norm_fourier_sub_one_le ((sgmolRho_contDiff hρ ε).continuous.integrable_of_hasCompactSupport
      (sgmolRho_hasCompactSupport hsupp hε)) (fun x ↦ sgmolRho_nonneg hnn hε x)
      (integral_sgmolRho hint hε) (fun x hx ↦ by
        by_contra h
        have := tsupport_sgmolRho_subset hsupp hε (subset_tsupport _ (Function.mem_support.2 h))
        rw [mem_ball_zero_iff] at this
        linarith) ξ
  have hev := sgmol_symbol_tendsto v (fun ε ξ ↦ 𝓕 (fun x : E ↦ (sgmolRho ρ ε x : ℂ)) ξ)
    (by filter_upwards [self_mem_nhdsWithin] with ε hε using (hcont hε).measurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with ε hε ξ
      have h1 := sgmol_norm_fourier_le_one (κ := sgmolRho ρ ε) (fun x ↦ sgmolRho_nonneg hnn hε x)
        (integral_sgmolRho hint hε) ξ
      calc _ ≤ ‖𝓕 (fun x : E ↦ (sgmolRho ρ ε x : ℂ)) ξ‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith)
    (fun ξ ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (g := fun ε : ℝ ↦ 2 * Real.pi * ε * ‖ξ‖) (.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · exact (eventually_mem_nhdsWithin).mono fun ε hε ↦ hbd hε ξ
      · have : Tendsto (fun ε : ℝ ↦ 2 * Real.pi * ε * ‖ξ‖) (𝓝 0) (𝓝 (2 * Real.pi * 0 * ‖ξ‖)) :=
          ((continuous_const.mul continuous_id).mul continuous_const).tendsto 0
        rw [mul_zero, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds) hδ
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε hpos
  obtain ⟨u', v', hu', hu'v', hv'⟩ := sgmol_rep hρ hsupp hpos u v (f := f) hu huv
  refine ⟨u' - u, v' - v, ?_, ?_, hε v' hv'⟩
  · filter_upwards [Lp.coeFn_sub u' u, hu', hu] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
    simp
  · let T := Lp.toTemperedDistributionCLM ℂ (volume : Measure (EuclideanSpace ℝ (Fin d))) 2
    have h₁ : besselPotential E ℂ s (T u') = T v' := hu'v'
    have h₂ : besselPotential E ℂ s (T u) = T v := huv
    change besselPotential E ℂ s (T (u' - u)) = T (v' - v)
    simp only [map_sub, h₁, h₂]

end IntermittentField
