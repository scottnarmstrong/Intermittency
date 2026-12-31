module

public import IntermittentField.Second.Green.Weyl
public import IntermittentField.Second.Green.C1

/-! # `C¹` regularity from a splitting of the gradient

`sections/10-second.tex:69`. If `w` has weak gradient `G`, and `G + F` is componentwise weakly harmonic for a
continuous field `F`, then `G` is continuous, so `w` is `C¹`. In `d ≥ 2` the field `F` is the Newtonian field
of `-Δw` (`Interior`); in `d = 1` it is the primitive of `-Δw` (`OneDim`).
-/

public section

open MeasureTheory Homogenization Metric
  Algsuperdiff.Section4.Provider.ExcessDecay.Schauder
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- If `G + F` is componentwise weakly harmonic in `U` and `F` is continuous, then `w` agrees a.e. on
every ball with `closedBall x₀ (r + 2δ) ⊆ U` with a `C¹` function whose gradient is `G` a.e. -/
theorem sgint_c1_of_field {U : Set (Vec d)} (hU : IsOpen U) {w : Vec d → ℝ} {G F : Fin d → Vec d → ℝ}
    (hw : IntegrableOn w U) (hG : ∀ k, IntegrableOn (G k) U) (hFi : ∀ k, IntegrableOn (F k) U)
    (hFc : ∀ k, ContinuousOn (F k) U)
    (hGrad : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U → ∀ k,
      ∫ x in U, w x * euclideanCoordDeriv k φ x = -∫ x in U, G k x * φ x)
    (hharm : ∀ k (ψ : Vec d → ℝ), ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x in U, (G k x + F k x) * euclideanCoordLaplacian ψ x = 0)
    {x₀ : Vec d} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hK : closedBall x₀ (r + 2 * δ) ⊆ U) :
    ∃ h : Vec d → ℝ, ContDiffOn ℝ 1 h (ball x₀ r) ∧
      (∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ ball x₀ r → h x = w x) ∧
      ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ ball x₀ r → ∀ k, euclideanCoordDeriv k h x = G k x := by
  have hQm : MeasurableSet U := hU.measurableSet
  -- Weyl: smooth representatives of the components of `G + F`
  have hinner : ∀ p ∈ closedBall x₀ (r + δ), p ∈ innerRegion U δ := fun p hp y hy =>
    hK (by
      rw [mem_closedBall] at hp hy ⊢
      linarith [dist_triangle y p x₀])
  have hweyl : ∀ k, ∃ v : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) v ∧
      ∀ᵐ p ∂(volume : Measure (Vec d)), p ∈ innerRegion U δ → v p = G k p + F k p := fun k =>
    sgweyl hU (u := fun x => G k x + F k x)
      (((integrable_indicator_iff hQm).2 ((hG k).add (hFi k))).locallyIntegrable)
      (fun ψ hψ hc hQψ => hharm k ψ hψ hc hQψ) hδ
  choose v hvs hvae using hweyl
  -- the continuous representative of `G`
  let g : Fin d → Vec d → ℝ := fun k x => v k x - F k x
  set V := ball x₀ (r + δ) with hV
  have hVQ : V ⊆ U := fun x hx => hK (by
    rw [mem_closedBall]; rw [hV, mem_ball] at hx; linarith)
  have hVin : ∀ x ∈ V, x ∈ innerRegion U δ := fun x hx => hinner x (ball_subset_closedBall hx)
  have hgae : ∀ k, ∀ᵐ x ∂(volume : Measure (Vec d)), x ∈ V → G k x = g k x := fun k => by
    filter_upwards [hvae k] with x hx hxV
    simp only [g, hx (hVin x hxV)]; ring
  have hgc : ∀ k, ContinuousOn (g k) V := fun k =>
    (hvs k).continuous.continuousOn.sub ((hFc k).mono hVQ)
  have hweak : ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ V → ∀ k,
      ∫ x in V, w x * euclideanCoordDeriv k φ x = -∫ x in V, g k x * φ x := by
    intro φ hφ hc hφV k
    have h1 := hGrad φ hφ hc (hφV.trans hVQ) k
    have hz : ∀ x, x ∉ V → φ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hφV h))
    have hz' : ∀ x, x ∉ V → euclideanCoordDeriv k φ x = 0 := fun x hx =>
      by simp only [euclideanCoordDeriv, fderiv_of_notMem_tsupport ℝ (fun h => hx (hφV h)), zero_apply]
    have e1 : ∫ x in U, w x * euclideanCoordDeriv k φ x = ∫ x in V, w x * euclideanCoordDeriv k φ x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQm hVQ fun x hx => by
        rw [hz' x hx.2, mul_zero]
    have e2 : ∫ x in U, G k x * φ x = ∫ x in V, G k x * φ x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hQm hVQ fun x hx => by
        rw [hz x hx.2, mul_zero]
    have e3 : ∫ x in V, G k x * φ x = ∫ x in V, g k x * φ x := by
      refine setIntegral_congr_ae isOpen_ball.measurableSet ?_
      filter_upwards [hgae k] with x hx hxV using by rw [hx hxV]
    rw [e1, e2, e3] at h1
    exact h1
  have hwV : LocallyIntegrable (V.indicator w) volume :=
    (((integrable_indicator_iff isOpen_ball.measurableSet).2 (hw.mono_set hVQ))).locallyIntegrable
  obtain ⟨h, hh1, hhae, hhd⟩ := sgc1_rep isOpen_ball hwV hgc hweak (x₀ := x₀) (r := r) (δ := δ / 2) hr
    (by positivity) (closedBall_subset_ball (by linarith))
  refine ⟨h, hh1, hhae, ?_⟩
  filter_upwards [(Filter.eventually_all.2 hgae)] with x hx hxb k
  rw [hhd x hxb k, hx k (ball_subset_ball (by linarith) hxb)]

end IntermittentField
