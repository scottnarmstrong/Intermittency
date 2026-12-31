module

public import MatrixChaos.Comparisons.CompSkew.Gauss
import Mathlib.MeasureTheory.Integral.Prod

/-! # The Gaussian convolution of a weighted-integrable continuous function

`sections/11-pf-comparisons.tex:46`: for `f` continuous with `∫ e^{-|y|²/(4σ²)} |f| < ∞` the
function `u(x) = ∫ k_σ(x - y) f(y) dy` (`= 𝖯_τ f`, `τ = σ²`) is continuous, and
`∫ ζ u = ∫ (𝖯_τ ζ) f` for `ζ ∈ C_c` (Fubini).
-/

public section

open MeasureTheory Filter Topology

namespace MatrixChaos

variable {d : ℕ}

/-- The Gaussian weight `e^{-|y|²/(4σ²)}`. -/
@[expose] noncomputable def gaussWeight (σ : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖y‖ ^ 2 / (4 * σ ^ 2))

/-- The convolution `u(x) = ∫ k_σ(x - y) f(y) dy`. -/
@[expose] noncomputable def gaussConv (σ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, gaussKernel σ (x - y) * f y

theorem continuous_gaussWeight (σ : ℝ) : Continuous (gaussWeight (d := d) σ) := by
  unfold gaussWeight
  fun_prop

/-- Domination of the kernel by the weight, uniformly for `|x| ≤ R`. -/
theorem gaussKernel_le {σ : ℝ} (hσ : 0 < σ) {R : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ R) (y : EuclideanSpace ℝ (Fin d)) :
    gaussKernel σ (x - y) ≤
      (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (R ^ 2 / (2 * σ ^ 2)) * gaussWeight σ y := by
  unfold gaussKernel gaussWeight
  rw [mul_assoc _ (Real.exp _) (Real.exp _), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg (by positivity) _)
  have h1 : ‖y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
    have h2 : ‖y‖ ≤ ‖x - y‖ + ‖x‖ := by
      calc ‖y‖ = ‖x - (x - y)‖ := by simp
        _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
        _ = _ := add_comm _ _
    nlinarith [sq_nonneg (‖x - y‖ - ‖x‖), mul_self_le_mul_self (norm_nonneg y) h2]
  have h3 : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
  have hs : 0 < σ ^ 2 := by positivity
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg σ, mul_pos hs hs, norm_nonneg (x - y)]

section Fixed

variable {σ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}

theorem continuous_gaussConv (hσ : 0 < σ) (hf : Continuous f)
    (hI : Integrable fun y => gaussWeight σ y * f y) : Continuous (gaussConv σ f) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  set C := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp ((‖x₀‖ + 1) ^ 2 / (2 * σ ^ 2))
  refine continuousAt_of_dominated (bound := fun y => C * ‖gaussWeight σ y * f y‖) ?_ ?_
    (hI.norm.const_mul C) (ae_of_all _ fun y => ?_)
  · exact Eventually.of_forall fun x => (((continuous_gaussKernel σ).comp
      (continuous_const.sub continuous_id)).mul hf).aestronglyMeasurable
  · have hn : ∀ᶠ x in 𝓝 x₀, ‖x‖ ≤ ‖x₀‖ + 1 := by
      filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
      rw [mem_ball_iff_norm] at hx
      linarith [norm_le_norm_add_norm_sub' x x₀ |>.trans_eq' rfl, norm_sub_norm_le x x₀]
    filter_upwards [hn] with x hx
    refine ae_of_all _ fun y => ?_
    rw [norm_mul, Real.norm_of_nonneg (gaussKernel_nonneg _ _), norm_mul,
      Real.norm_of_nonneg (show 0 ≤ gaussWeight σ y from Real.exp_nonneg _)]
    calc gaussKernel σ (x - y) * ‖f y‖ ≤ (C * gaussWeight σ y) * ‖f y‖ :=
          mul_le_mul_of_nonneg_right (gaussKernel_le hσ hx y) (norm_nonneg _)
      _ = _ := by ring
  · exact (((continuous_gaussKernel σ).comp (continuous_id.sub continuous_const)).mul
      continuous_const).continuousAt

/-- **Fubini**: `∫ ζ u = ∫ (𝖯_τ ζ) f` for `ζ ∈ C_c`. -/
theorem integral_mul_gaussConv (hσ : 0 < σ) (hf : Continuous f)
    (hI : Integrable fun y => gaussWeight σ y * f y) {ζ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hζ : Continuous ζ) (hc : HasCompactSupport ζ) :
    ∫ x, ζ x * gaussConv σ f x = ∫ y, gaussSmooth ζ σ y * f y := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  have hz : ∀ x, R < ‖x‖ → ζ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => by simpa using (not_le.2 hx) (by simpa using hR h)
  set C := (2 * Real.pi * σ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (R ^ 2 / (2 * σ ^ 2))
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      ζ p.1 * (gaussKernel σ (p.1 - p.2) * f p.2)) (volume.prod volume) := by
    refine Integrable.mono' ((hζ.integrable_of_hasCompactSupport hc).norm.mul_prod
      (hI.norm.const_mul C)) ?_ (ae_of_all _ fun p => ?_)
    · exact (hζ.comp continuous_fst).mul (((continuous_gaussKernel σ).comp
        (continuous_fst.sub continuous_snd)).mul (hf.comp continuous_snd)) |>.aestronglyMeasurable
    · by_cases h : R < ‖p.1‖
      · simp [hz _ h]
      · rw [norm_mul, norm_mul, Real.norm_of_nonneg (gaussKernel_nonneg _ _)]
        calc ‖ζ p.1‖ * (gaussKernel σ (p.1 - p.2) * ‖f p.2‖)
            ≤ ‖ζ p.1‖ * ((C * gaussWeight σ p.2) * ‖f p.2‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                (gaussKernel_le hσ (not_lt.1 h) _) (norm_nonneg _)) (norm_nonneg _)
          _ = _ := by
              rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ gaussWeight σ p.2 from Real.exp_nonneg _)]
              ring
  calc ∫ x, ζ x * gaussConv σ f x
      = ∫ x, ∫ y, ζ x * (gaussKernel σ (x - y) * f y) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        beta_reduce
        rw [gaussConv, integral_const_mul]
    _ = ∫ y, ∫ x, ζ x * (gaussKernel σ (x - y) * f y) := integral_integral_swap hint
    _ = _ := by
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        beta_reduce
        rw [gaussSmooth_eq_integral hσ hζ, ← integral_mul_const]
        exact integral_congr_ae (ae_of_all _ fun x => by ring)

end Fixed

end MatrixChaos
