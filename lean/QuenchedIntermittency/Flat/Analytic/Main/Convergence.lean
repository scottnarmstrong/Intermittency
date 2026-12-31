module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Sequences

/-! # Convergence under a common compactness bound

In Proposition 9.2, Step 5, strong convergence of the operators and compactness
of their combined images of the unit ball give stability of the equations.
-/

public section

open Filter Topology

namespace QuenchedIntermittency.Flat

/-- Solutions of the inhomogeneous equations converge when the operators converge
strongly, are uniformly bounded, and send the unit ball into one compact set.
The limit operator must have no nonzero fixed point. -/
theorem qiflatC_tendsto_of_collective_compactness
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℕ → E →L[ℝ] E} {T₀ : E →L[ℝ] E} {K : Set E} {B : ℝ}
    (hK : IsCompact K) (hTK : ∀ k z, ‖z‖ ≤ 1 → T k z ∈ K)
    (hB : ∀ k, ‖T k‖ ≤ B)
    (hT : ∀ z, Tendsto (fun k ↦ T k z) atTop (𝓝 (T₀ z)))
    (hfixed : ∀ z, T₀ z = z → z = 0)
    {w u : ℕ → E} {w₀ u₀ : E} (hu : Tendsto u atTop (𝓝 u₀))
    (hw : ∀ k, w k - T k (w k) = u k) (hw₀ : w₀ - T₀ w₀ = u₀) :
    Tendsto w atTop (𝓝 w₀) := by
  let v k := w k - w₀
  let r k := (u k - u₀) + (T k w₀ - T₀ w₀)
  have hr : Tendsto r atTop (𝓝 0) := by
    have h : Tendsto r atTop (𝓝 ((u₀ - u₀) + (T₀ w₀ - T₀ w₀))) :=
      (hu.sub tendsto_const_nhds).add ((hT w₀).sub tendsto_const_nhds)
    simpa only [sub_self, zero_add] using h
  have hv (k : ℕ) : v k - T k (v k) = r k := by
    dsimp only [v, r]
    rw [map_sub, ← hw k, ← hw₀]
    abel
  by_contra hlim
  have hbad : ∃ (ε : ℝ) (_ : 0 < ε), ∃ᶠ k in atTop, ε ≤ dist (w k) w₀ := by
    simpa only [Metric.tendsto_nhds, not_forall, not_lt, not_eventually] using hlim
  obtain ⟨ε, hε, hfreq⟩ := hbad
  obtain ⟨φ, hφ, hlarge⟩ := extraction_of_frequently_atTop hfreq
  let y (k : ℕ) := ‖v (φ k)‖⁻¹ • v (φ k)
  have hφpos (k : ℕ) : 0 < ‖v (φ k)‖ := by
    exact hε.trans_le (by simpa only [dist_eq_norm] using hlarge k)
  have hy (k : ℕ) : ‖y k‖ = 1 := by
    dsimp only [y]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (hφpos k).ne']
  have he (k : ℕ) : y k - T (φ k) (y k) = ‖v (φ k)‖⁻¹ • r (φ k) := by
    simp only [y, map_smul, ← smul_sub, hv]
  have herror : Tendsto (fun k ↦ y k - T (φ k) (y k)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simp only [sub_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (g := fun k ↦ ε⁻¹ * ‖r (φ k)‖) ?_ ?_
    · intro k
      rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (inv_anti₀ hε (by simpa only [dist_eq_norm] using hlarge k)) (norm_nonneg _)
    · simpa only [norm_zero, mul_zero, Function.comp_apply] using ((hr.comp hφ.tendsto_atTop).norm.const_mul ε⁻¹)
  obtain ⟨z, _, ψ, hψ, hz⟩ := hK.tendsto_subseq
    (x := fun k ↦ T (φ k) (y k)) fun k ↦ hTK _ _ (hy k).le
  have hyz : Tendsto (fun k ↦ y (ψ k)) atTop (𝓝 z) := by
    have H := (herror.comp hψ.tendsto_atTop).add hz
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using H
  have hdiff : Tendsto (fun k ↦ T (φ (ψ k)) (y (ψ k) - z)) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.2
    simp only [sub_zero]
    refine squeeze_zero (fun k ↦ norm_nonneg _) (g := fun k ↦ B * ‖y (ψ k) - z‖) ?_ ?_
    · intro k
      exact ((T _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
    · simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.1 hyz).const_mul B
  have hz' : Tendsto (fun k ↦ T (φ (ψ k)) (y (ψ k))) atTop (𝓝 (T₀ z)) := by
    have H := hdiff.add ((hT z).comp (hφ.tendsto_atTop.comp hψ.tendsto_atTop))
    simpa only [Function.comp_apply, map_sub, sub_add_cancel, zero_add] using H
  have hz0 := hfixed z (tendsto_nhds_unique hz' hz)
  have hnorm : Tendsto (fun k ↦ ‖y (ψ k)‖) atTop (𝓝 ‖z‖) := hyz.norm
  simp only [hy, hz0, norm_zero] at hnorm
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hnorm)

end QuenchedIntermittency.Flat
