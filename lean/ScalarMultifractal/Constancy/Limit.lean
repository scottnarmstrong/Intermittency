module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Topology.Order.Compact

/-! # Limits of bounded trilinear forms along an ultrafilter (Lemma 10.4)

Source: `sections/10-typical.tex:84-90`. A sequence of trilinear forms which is bounded uniformly has
a limit along any ultrafilter, by compactness of the bounded intervals. The limit is a bounded
trilinear form, and the convergence holds along convergent arguments. -/

public section

open Filter Topology

namespace ScalarMultifractal.Constancy

variable {Y T : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- A form bounded by the sum of the squares is bounded by the product. -/
private theorem abs_le_mul_of_abs_le_sq {Γ : Y →ₗ[ℝ] Y →ₗ[ℝ] T →ₗ[ℝ] ℝ} {C : ℝ}
    (h : ∀ y y' t, |Γ y y' t| ≤ C * (‖y‖ ^ 2 + ‖y'‖ ^ 2) * ‖t‖) (y y' : Y) (t : T) :
    |Γ y y' t| ≤ 2 * C * ‖t‖ * ‖y‖ * ‖y'‖ := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rcases eq_or_ne y' 0 with rfl | hy'
  · simp
  have hn := norm_pos_iff.2 hy
  have hn' := norm_pos_iff.2 hy'
  have h₁ := h (‖y‖⁻¹ • y) (‖y'‖⁻¹ • y') t
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ hn.ne', inv_mul_cancel₀ hn'.ne', abs_mul, abs_inv, abs_norm] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hn.le hn'.le)
  have he : ‖y‖ * ‖y'‖ * (‖y'‖⁻¹ * (‖y‖⁻¹ * |Γ y y' t|)) = |Γ y y' t| := by field_simp
  rw [he] at h₂
  exact h₂.trans (le_of_eq (by ring))

/-- **Limits of trilinear forms.** A family of trilinear forms, bounded uniformly along an ultrafilter,
converges along it to a bounded form, also along convergent arguments. -/
theorem exists_trilinear_limit {ι : Type*} (U : Ultrafilter ι) (Γ : ι → Y →ₗ[ℝ] Y →ₗ[ℝ] T →ₗ[ℝ] ℝ) {C : ℝ}
    (hΓ : ∀ᶠ k in U, ∀ y y' t, |Γ k y y' t| ≤ C * (‖y‖ ^ 2 + ‖y'‖ ^ 2) * ‖t‖) :
    ∃ G : Y →L[ℝ] Y →L[ℝ] T →L[ℝ] ℝ, ∀ {ψ ψ' : Y} {u u' : ι → Y}, Tendsto u U (𝓝 ψ) →
      Tendsto u' U (𝓝 ψ') → ∀ t, Tendsto (fun k ↦ Γ k (u k) (u' k) t) U (𝓝 (G ψ ψ' t)) := by
  have hb := hΓ.mono fun k hk ↦ abs_le_mul_of_abs_le_sq hk
  have hlim (y y' : Y) (t : T) : ∃ l, Tendsto (fun k ↦ Γ k y y' t) U (𝓝 l) := by
    obtain ⟨l, -, hl⟩ := (isCompact_Icc (a := -(2 * C * ‖t‖ * ‖y‖ * ‖y'‖)) (b := 2 * C * ‖t‖ * ‖y‖ * ‖y'‖)
      ).ultrafilter_le_nhds (U.map fun k ↦ Γ k y y' t)
      (le_principal_iff.2 (hb.mono fun k hk ↦ abs_le.1 (hk y y' t)))
    exact ⟨l, hl⟩
  choose F hF using hlim
  have hFb (y y' : Y) (t : T) : |F y y' t| ≤ 2 * C * ‖t‖ * ‖y‖ * ‖y'‖ :=
    le_of_tendsto (hF y y' t).abs (hb.mono fun k hk ↦ hk y y' t)
  let L (y y' : Y) : T →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := F y y'
      map_add' := fun s t ↦ tendsto_nhds_unique (hF y y' (s + t)) <| by
        simpa only [map_add] using (hF y y' s).add (hF y y' t)
      map_smul' := fun c t ↦ tendsto_nhds_unique (hF y y' (c • t)) <| by
        simpa only [map_smul] using! (hF y y' t).const_smul c } (2 * C * ‖y‖ * ‖y'‖) fun t ↦
      (hFb y y' t).trans (le_of_eq (by ring))
  let G₀ : Y →ₗ[ℝ] Y →ₗ[ℝ] T →L[ℝ] ℝ := LinearMap.mk₂ ℝ L
    (fun x y z ↦ ContinuousLinearMap.ext fun t ↦ tendsto_nhds_unique (hF (x + y) z t) <| by
      simpa only [map_add, LinearMap.add_apply] using! (hF x z t).add (hF y z t))
    (fun c x z ↦ ContinuousLinearMap.ext fun t ↦ tendsto_nhds_unique (hF (c • x) z t) <| by
      simpa only [map_smul, LinearMap.smul_apply] using! (hF x z t).const_smul c)
    (fun x y z ↦ ContinuousLinearMap.ext fun t ↦ tendsto_nhds_unique (hF x (y + z) t) <| by
      simpa only [map_add, LinearMap.add_apply] using! (hF x y t).add (hF x z t))
    (fun c x z ↦ ContinuousLinearMap.ext fun t ↦ tendsto_nhds_unique (hF x (c • z) t) <| by
      simpa only [map_smul, LinearMap.smul_apply] using! (hF x z t).const_smul c)
  have hG₀ (y y' : Y) : ‖G₀ y y'‖ ≤ 2 * |C| * ‖y‖ * ‖y'‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun t ↦ (hFb y y' t).trans <| by
      have := le_abs_self C
      calc 2 * C * ‖t‖ * ‖y‖ * ‖y'‖ ≤ 2 * |C| * ‖t‖ * ‖y‖ * ‖y'‖ := by gcongr
        _ = _ := by ring
  refine ⟨G₀.mkContinuous₂ _ hG₀, fun {ψ ψ' u u'} hu hu' t ↦ ?_⟩
  change Tendsto _ _ (𝓝 (F ψ ψ' t))
  have h₁ : Tendsto (fun k ↦ 2 * C * ‖t‖ * ‖u k - ψ‖ * ‖u' k‖ + 2 * C * ‖t‖ * ‖ψ‖ * ‖u' k - ψ'‖) U (𝓝 0) := by
    have h := (((tendsto_iff_norm_sub_tendsto_zero.1 hu).const_mul (2 * C * ‖t‖)).mul hu'.norm).add
      ((tendsto_iff_norm_sub_tendsto_zero.1 hu').const_mul (2 * C * ‖t‖ * ‖ψ‖))
    simpa using h
  have h₂ : Tendsto (fun k ↦ Γ k (u k) (u' k) t - Γ k ψ ψ' t) U (𝓝 0) := by
    refine squeeze_zero_norm' (hb.mono fun k hk ↦ ?_) h₁
    have he : Γ k (u k) (u' k) t - Γ k ψ ψ' t = Γ k (u k - ψ) (u' k) t + Γ k ψ (u' k - ψ') t := by
      simp only [map_sub, LinearMap.sub_apply]
      ring
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add (hk _ _ t) (hk _ _ t))
  simpa using h₂.add (hF ψ ψ' t)

end ScalarMultifractal.Constancy
