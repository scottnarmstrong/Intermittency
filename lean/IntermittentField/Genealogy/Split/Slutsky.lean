module

public import IntermittentField.Limits.Convergence.CompactSupport
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Convergence in law is stable under `L²`-small perturbations

`06-genealogy.tex:83`: if `Y N` is within `L²` distance `o(1)` of `X N` and the laws of `X N` converge weakly,
then the laws of `Y N` converge to the same limit, provided the second moments of `Y N` are bounded (so that
`Y N` is tight and the limit can be tested on `C_c^∞` functions, which are Lipschitz). The two families live
on the same probability space `(Θ, ρ N)`, but the space varies with `N` through the measure only. -/

public section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction ContDiff

namespace IntermittentField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Θ : Type*} [MeasurableSpace Θ]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- For a Lipschitz function `f` and `δ > 0`, `|f x - f y| ≤ L δ + (L / δ) ‖x - y‖²`. -/
private theorem gnsplit_lip_le {f : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, |f x - f y| ≤ L * ‖x - y‖)
    {δ : ℝ} (hδ : 0 < δ) (x y : E) : |f x - f y| ≤ L * δ + (L / δ) * ‖x - y‖ ^ 2 := by
  refine (hf x y).trans ?_
  have : ‖x - y‖ ≤ δ + ‖x - y‖ ^ 2 / δ := by
    rw [← sub_nonneg]
    have : δ + ‖x - y‖ ^ 2 / δ - ‖x - y‖ = (δ - ‖x - y‖) ^ 2 / δ + ‖x - y‖ := by field_simp; ring
    rw [this]; positivity
  calc L * ‖x - y‖ ≤ L * (δ + ‖x - y‖ ^ 2 / δ) := by gcongr
    _ = _ := by ring

/-- **Slutsky for `L²`-close families.** If `∫ ‖X N - Y N‖² dρ N → 0`, the second moments of `Y N` are
bounded and `X N` converges in law to `ν`, then `Y N` converges in law to `ν`. -/
theorem gnsplit_tendsto_of_L2_close (ρ : ℕ → Measure Θ) [∀ N, IsProbabilityMeasure (ρ N)]
    (X Y : ℕ → Θ → E) (hX : ∀ N, AEMeasurable (X N) (ρ N)) (hY : ∀ N, AEMeasurable (Y N) (ρ N))
    (ν : Measure E) [IsProbabilityMeasure ν]
    (hclose : Tendsto (fun N ↦ ∫⁻ θ, ENNReal.ofReal (‖X N θ - Y N θ‖ ^ 2) ∂ρ N) atTop (𝓝 0))
    (hmom : ∃ C : ℝ, ∀ᶠ N in atTop, ∫⁻ θ, ENNReal.ofReal (‖Y N θ‖ ^ 2) ∂ρ N ≤ ENNReal.ofReal C)
    (hweak : ∀ g : E →ᵇ ℝ, Tendsto (fun N ↦ ∫ θ, g (X N θ) ∂ρ N) atTop (𝓝 (∫ x, g x ∂ν)))
    (g : E →ᵇ ℝ) : Tendsto (fun N ↦ ∫ θ, g (Y N θ) ∂ρ N) atTop (𝓝 (∫ x, g x ∂ν)) := by
  have : ∀ N, IsProbabilityMeasure ((ρ N).map (Y N)) := fun N ↦
    (Measure.isProbabilityMeasure_map_iff (hY N)).2 inferInstance
  have key := cvlaw_of_compactSupport (fun N ↦ (ρ N).map (Y N)) ν
    (by
      obtain ⟨C, hC⟩ := hmom
      refine ⟨C, hC.mono fun N hN ↦ ?_⟩
      rw [lintegral_map' (by fun_prop : AEMeasurable (fun x : E ↦ ENNReal.ofReal (‖x‖ ^ 2)) _)
        (hY N)]
      exact hN) ?_ g
  · simpa only [integral_map (hY _) g.continuous.aestronglyMeasurable] using key
  intro f hf hsupp
  have hfc : Continuous f := hf.continuous
  obtain ⟨L, hLip⟩ : ∃ L : ℝ≥0, LipschitzWith L f := hf.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  obtain ⟨Cb, hCb⟩ := hfc.bounded_above_of_compact_support hsupp
  let fb : E →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hfc Cb hCb
  have hmap : ∀ N, ∫ x, f x ∂(ρ N).map (Y N) = ∫ θ, f (Y N θ) ∂ρ N := fun N ↦
    integral_map (hY N) hfc.aestronglyMeasurable
  simp only [hmap]
  have hfb := hweak fb
  have hdiff : Tendsto (fun N ↦ ∫ θ, f (Y N θ) ∂ρ N - ∫ θ, f (X N θ) ∂ρ N) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set δ : ℝ := ε / (4 * (L + 1)) with hδ
    have hL1 : (0 : ℝ) < L + 1 := by positivity
    have hδ0 : 0 < δ := by positivity
    set η : ℝ := ε * δ / (4 * (L + 1)) with hη
    have hη0 : 0 < η := by positivity
    filter_upwards [(ENNReal.tendsto_nhds_zero.1 hclose) (ENNReal.ofReal η) (by positivity)] with N hN
    have hw : Integrable (fun θ ↦ ‖X N θ - Y N θ‖ ^ 2) (ρ N) := by
      refine ⟨((hX N).sub (hY N)).norm.pow_const 2 |>.aestronglyMeasurable, ?_⟩
      refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hN ENNReal.ofReal_lt_top)
      refine le_of_eq (lintegral_congr fun θ ↦ ?_)
      rw [Real.enorm_eq_ofReal (by positivity)]
    have hwi : ∫ θ, ‖X N θ - Y N θ‖ ^ 2 ∂ρ N ≤ η := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun θ ↦ by positivity)
        hw.1]
      exact ENNReal.toReal_le_of_le_ofReal hη0.le hN
    have hint : ∀ Z : Θ → E, AEMeasurable Z (ρ N) → Integrable (fun θ ↦ f (Z θ)) (ρ N) := fun Z hZ ↦
      Integrable.of_bound (hfc.comp_aestronglyMeasurable hZ.aestronglyMeasurable) Cb
        (Eventually.of_forall fun θ ↦ hCb _)
    have hLip' : ∀ x y, |f x - f y| ≤ (L : ℝ) * ‖x - y‖ := fun x y ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using hLip.dist_le_mul x y
    have hbound : ∫ θ, |f (Y N θ) - f (X N θ)| ∂ρ N ≤
        ∫ θ, ((L : ℝ) * δ + ((L : ℝ) / δ) * ‖X N θ - Y N θ‖ ^ 2) ∂ρ N := by
      refine integral_mono ((hint _ (hY N)).sub (hint _ (hX N))).abs
        ((integrable_const _).add (hw.const_mul _)) fun θ ↦ ?_
      have := gnsplit_lip_le (L := L) L.2 hLip' hδ0 (Y N θ) (X N θ)
      simpa [norm_sub_rev] using this
    rw [integral_add (integrable_const _) (hw.const_mul _), integral_const_mul] at hbound
    have h2 := (abs_integral_le_integral_abs (μ := ρ N) (f := fun θ ↦ f (Y N θ) - f (X N θ)))
    rw [integral_sub (hint _ (hY N)) (hint _ (hX N))] at h2
    rw [dist_zero_right, Real.norm_eq_abs]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hbound
    rw [integral_const_mul] at hbound
    have h3 : (L : ℝ) / δ * ∫ θ, ‖X N θ - Y N θ‖ ^ 2 ∂ρ N ≤ (L : ℝ) / δ * η :=
      mul_le_mul_of_nonneg_left hwi (by positivity)
    have h4 : (L : ℝ) * δ ≤ ε / 4 := by
      rw [hδ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h5 : (L : ℝ) / δ * η ≤ ε / 4 := by
      rw [hη, div_mul_eq_mul_div, div_le_iff₀ hδ0]
      field_simp
      nlinarith
    linarith

  have := hfb.add hdiff
  simp only [add_zero] at this
  convert this.congr' (Eventually.of_forall fun N ↦ ?_) using 2
  · simp [fb]
  · simp [fb]

end IntermittentField
