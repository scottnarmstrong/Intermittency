module

public import SpontaneousStochasticity.Radial.HarmonicMean

/-! # Uniform convergence of the mollification of a continuous function

`sections/10-second.tex:69` (Lemma 13.2(i)): the weak gradient of `ũ` is continuous, and `ũ` is `C¹`, because
the mollified functions have gradients converging uniformly. This file proves the uniform convergence on a
ball of `K_n ⋆ (𝟙_S g) → g` for `g` continuous on a closed ball `S` around it, for the bump sequence
`weylBump` of the Weyl chain.
-/

public section

open MeasureTheory Metric Homogenization Algsuperdiff.Section4.Provider.ExcessDecay.Schauder Topology Filter
open scoped Convolution

namespace IntermittentField

variable {d : ℕ}

/-- `K_n ⋆ (𝟙_S g) → g` uniformly on `ball x₀ r`, if `g` is continuous on `S = closedBall x₀ (r + δ)`. -/
theorem sgmol_uniform {x₀ : Vec d} {r δ : ℝ} (hδ : 0 < δ) {g : Vec d → ℝ}
    (hg : ContinuousOn g (closedBall x₀ (r + δ))) :
    TendstoUniformlyOn (fun (n : ℕ) (x : Vec d) =>
      (((weylBump (d := d) hδ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        (closedBall x₀ (r + δ)).indicator g) x) g atTop (ball x₀ r) := by
  set S := closedBall x₀ (r + δ) with hS
  have hSc : IsCompact S := isCompact_closedBall _ _
  have hgi : IntegrableOn g S := hg.integrableOn_compact hSc
  have hĝ : Integrable (S.indicator g) := (integrable_indicator_iff measurableSet_closedBall).2 hgi
  obtain ⟨C, hC⟩ : ∃ C, ∀ x ∈ S, ‖g x‖ ≤ C := by
    obtain ⟨C, hC⟩ := hSc.exists_bound_of_continuousOn hg
    exact ⟨C, hC⟩
  have hĝb : ∀ x, ‖S.indicator g x‖ ≤ |C| := fun x => by
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]; exact (hC x hx).trans (le_abs_self C)
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact abs_nonneg C
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, hηg⟩ := Metric.uniformContinuousOn_iff.1 (hSc.uniformContinuousOn_of_continuous hg) (ε / 2)
    (by positivity)
  have hr : ∀ᶠ n : ℕ in atTop, (weylBump (d := d) hδ n).rOut < η :=
    (tendsto_weylBump_rOut hδ).eventually (gt_mem_nhds hη)
  filter_upwards [hr] with n hn x hx
  set K := (weylBump (d := d) hδ n).normed volume with hK
  have hKnn : ∀ t, 0 ≤ K t := fun t => (weylBump (d := d) hδ n).nonneg_normed t
  have hKint : ∫ t, K t = 1 := (weylBump (d := d) hδ n).integral_normed
  have hKsupp : ∀ t, K t ≠ 0 → ‖t‖ ≤ (weylBump (d := d) hδ n).rOut := fun t ht => by
    have := tsupport_weylBump_normed_subset hδ n (subset_tsupport _ ht)
    simpa using this
  have hKc : Continuous K := (weylBump (d := d) hδ n).continuous_normed
  have hKi : Integrable K := (weylBump (d := d) hδ n).integrable_normed
  have hx' : x ∈ S := ball_subset_closedBall (ball_subset_ball (by linarith) hx)
  rw [dist_comm, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have e1 : g x = ∫ t, K t * g x := by rw [integral_mul_const, hKint, one_mul]
  have hi1 : Integrable (fun t => K t * S.indicator g (x - t)) := by
    refine hKi.mul_bdd ?_ (Filter.Eventually.of_forall fun t => hĝb (x - t))
    exact hĝ.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_left_of_right_invariant volume x)
  have hi2 : Integrable (fun t => K t * g x) := hKi.mul_const _
  rw [e1, dist_eq_norm, ← integral_sub hi1 hi2]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hKi.mul_const (ε / 2)) (Filter.Eventually.of_forall fun t => ?_)) ?_
  · rw [← mul_sub, norm_mul, Real.norm_of_nonneg (hKnn t)]
    by_cases ht : K t = 0
    · simp [ht]
    · refine mul_le_mul_of_nonneg_left ?_ (hKnn t)
      have htn := (hKsupp t ht).trans_lt hn
      have hxt : x - t ∈ S := by
        have : dist (x - t) x₀ ≤ ‖t‖ + dist x x₀ := by
          rw [dist_eq_norm, dist_eq_norm, show x - t - x₀ = (x - x₀) - t by abel]
          exact (norm_sub_le _ _).trans (by linarith [norm_nonneg t])
        have h2 : ‖t‖ ≤ δ := (hKsupp t ht).trans (weylBump_rOut_le hδ n)
        have h3 : dist x x₀ < r := mem_ball.1 hx
        exact mem_closedBall.2 (by linarith)
      rw [Set.indicator_of_mem hxt, ← dist_eq_norm]
      exact (hηg _ hxt _ hx' (by rwa [dist_eq_norm, sub_sub_cancel_left, norm_neg])).le
  · rw [integral_mul_const, hKint, one_mul]; linarith

end IntermittentField
