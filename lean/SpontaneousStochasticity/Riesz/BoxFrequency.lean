module

public import SpontaneousStochasticity.Riesz.MatrixMultiplier
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The anisotropic box at zero frequency

The direction perpendicular to the constant field is rescaled by `R`.
The other directions are rescaled by `R²`. The inverse frequency map then
makes the Euclidean gradient component of the constant field vanish in
the limit against any integrable Fourier weight.
-/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection Filter
open scoped RealInnerProductSpace Topology Matrix

variable {d : ℕ}

/-- Apply the Euclidean matrix symbol to a Euclidean vector. -/
@[expose] noncomputable def gradientSymbolAction (ξ v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (euclideanGradientSymbol ξ *ᵥ v.ofLp)

theorem gradientSymbolAction_eq (ξ v : EuclideanSpace ℝ (Fin d)) :
    gradientSymbolAction ξ v = (⟪ξ, v⟫ / ‖ξ‖ ^ 2) • ξ := by
  ext i
  simp only [gradientSymbolAction, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, euclideanGradientSymbol,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm (v _) (ξ _)]
  rw [Finset.sum_div, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem norm_gradientSymbolAction (ξ v : EuclideanSpace ℝ (Fin d)) :
    ‖gradientSymbolAction ξ v‖ = |⟪ξ, v⟫| / ‖ξ‖ := by
  by_cases h : ξ = 0
  · simp [h, gradientSymbolAction_eq]
  · have hn := norm_pos_iff.mpr h
    rw [gradientSymbolAction_eq, norm_smul, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖ξ‖)]
    field_simp

theorem norm_gradientSymbolAction_le (ξ v : EuclideanSpace ℝ (Fin d)) : ‖gradientSymbolAction ξ v‖ ≤ ‖v‖ := by
  rcases eq_or_ne ξ 0 with rfl | h
  · simp [gradientSymbolAction_eq]
  · rw [norm_gradientSymbolAction, div_le_iff₀ (norm_pos_iff.mpr h), mul_comm]
    exact abs_real_inner_le_norm ξ v

/-- Inverse frequency map of the anisotropic box, for a unit vector `n`. -/
@[expose] noncomputable def anisotropicBoxFrequency (R : ℝ) (n w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  R⁻¹ • (⟪w, n⟫ • n) + (R ^ 2)⁻¹ • (w - ⟪w, n⟫ • n)

private theorem inner_anisotropicBoxFrequency_direction (R : ℝ) (n w : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) :
    ⟪anisotropicBoxFrequency R n w, n⟫ = R⁻¹ * ⟪w, n⟫ := by
  simp [anisotropicBoxFrequency, inner_add_left, inner_sub_left, real_inner_smul_left,
    hn]

private theorem inner_anisotropicBoxFrequency_perp (R : ℝ) (n w v : EuclideanSpace ℝ (Fin d)) (hv : ⟪n, v⟫ = 0) :
    ⟪anisotropicBoxFrequency R n w, v⟫ = (R ^ 2)⁻¹ * ⟪w, v⟫ := by
  simp [anisotropicBoxFrequency, inner_add_left, inner_sub_left, real_inner_smul_left, hv]

/-- The constant-mode bound for the anisotropic box in the transference argument. -/
theorem norm_gradientSymbolAction_anisotropicBoxFrequency_le {R : ℝ} (hR : 0 < R)
    {n w v : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hv : ⟪n, v⟫ = 0) (hw : ⟪w, n⟫ ≠ 0) :
    ‖gradientSymbolAction (anisotropicBoxFrequency R n w) v‖ ≤
      ‖w‖ * ‖v‖ / (R * |⟪w, n⟫|) := by
  have hb : R⁻¹ * |⟪w, n⟫| ≤ ‖anisotropicBoxFrequency R n w‖ := by
    have hc := abs_real_inner_le_norm (anisotropicBoxFrequency R n w) n
    rwa [inner_anisotropicBoxFrequency_direction R n w hn, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hR.le), hn, mul_one] at hc
  have hbpos : 0 < R⁻¹ * |⟪w, n⟫| := mul_pos (inv_pos.mpr hR) (abs_pos.mpr hw)
  rw [norm_gradientSymbolAction, inner_anisotropicBoxFrequency_perp R n w v hv, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg R))]
  calc
    _ ≤ (R ^ 2)⁻¹ * (‖w‖ * ‖v‖) / (R⁻¹ * |⟪w, n⟫|) := by
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm w v) (by positivity)) hbpos hb
    _ = _ := by
      field_simp [hR.ne', (abs_pos.mpr hw).ne']

private theorem ae_inner_ne_zero (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1) :
    ∀ᵐ w : EuclideanSpace ℝ (Fin d) ∂volume, ⟪w, n⟫ ≠ 0 := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ n
  have hproper : L.toLinearMap.ker ≠ ⊤ := by
    intro ht
    have hn' : n ∈ L.toLinearMap.ker := by rw [ht]; exact Submodule.mem_top
    have hz : ⟪n, n⟫ = 0 := LinearMap.mem_ker.mp hn'
    simp [hn] at hz
  rw [ae_iff]
  have hker : {w : EuclideanSpace ℝ (Fin d) | ¬⟪w, n⟫ ≠ 0} = (L.toLinearMap.ker : Set (EuclideanSpace ℝ (Fin d))) := by
    ext w
    simp only [Set.mem_ofPred_eq, not_not, SetLike.mem_coe, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, L, innerSL_apply_apply, real_inner_comm]
  rw [hker]
  exact Measure.addHaar_submodule volume _ hproper

private theorem tendsto_norm_gradientSymbolAction_anisotropicBoxFrequency
    {n w v : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hv : ⟪n, v⟫ = 0) (hw : ⟪w, n⟫ ≠ 0) :
    Tendsto (fun R : ℝ => ‖gradientSymbolAction (anisotropicBoxFrequency R n w) v‖)
      atTop (𝓝 0) := by
  apply squeeze_zero' (.of_forall fun _ => norm_nonneg _)
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact norm_gradientSymbolAction_anisotropicBoxFrequency_le hR hn hv hw
  · have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul
      (‖w‖ * ‖v‖ / |⟪w, n⟫|)
    simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_zero] using h

/-- The squared error of the constant mode tends to zero when averaged against
an integrable squared Fourier weight of the box. -/
theorem tendsto_integral_anisotropicBox_constant
    {n v : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1) (hv : ⟪n, v⟫ = 0)
    {weight : EuclideanSpace ℝ (Fin d) → ℝ} (hweight : Integrable weight volume) :
    Tendsto (fun R : ℝ => ∫ w, weight w *
        ‖gradientSymbolAction (anisotropicBoxFrequency R n w) v‖ ^ 2 ∂volume) atTop (𝓝 0) := by
  rw [← integral_zero (α := EuclideanSpace ℝ (Fin d)) (μ := volume) (G := ℝ)]
  apply tendsto_integral_filter_of_dominated_convergence (fun w => |weight w| * ‖v‖ ^ 2)
  · apply Eventually.of_forall
    intro R
    apply hweight.aestronglyMeasurable.mul
    have hfreq : Continuous (anisotropicBoxFrequency R n) := by
      unfold anisotropicBoxFrequency
      fun_prop
    have hs : AEStronglyMeasurable (fun w => |⟪anisotropicBoxFrequency R n w, v⟫|) volume :=
      (continuous_abs.comp (hfreq.inner continuous_const)).aestronglyMeasurable
    have hden : AEStronglyMeasurable (fun w => ‖anisotropicBoxFrequency R n w‖) volume :=
      hfreq.norm.aestronglyMeasurable
    simp only [norm_gradientSymbolAction]
    exact (hs.div₀ hden).pow 2
  · exact Eventually.of_forall fun R => ae_of_all _ fun w => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
      gcongr
      exact norm_gradientSymbolAction_le _ _
  · exact hweight.abs.mul_const _
  · filter_upwards [ae_inner_ne_zero n hn] with w hw
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      ((tendsto_norm_gradientSymbolAction_anisotropicBoxFrequency hn hv hw).pow 2).const_mul (weight w)

end SpontaneousStochasticity.Riesz
