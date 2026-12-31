module

public import QuenchedIntermittency.Frozen.Defs.IsRealAnalytic
import QuenchedIntermittency.Flat.Analytic.Real.Bound
import QuenchedIntermittency.Flat.Banach.Closed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-! # A real-analytic map is continuous

Source: `07:69–71` (the continuity needed in Lemma 9.4). The definition has no radius, only pointwise absolute
summability of the homogeneous terms on a neighbourhood; Baire's theorem on the Banach space `SkewC2 d`
(`qianalytic_geom_bound`) upgrades it to a geometric bound on a centred ball, so the series converges
uniformly there (Weierstrass M-test). -/

public section

open Filter Topology Metric

namespace QuenchedIntermittency

variable {d : ℕ}

/-- A real-analytic map `𝓑 → E` is continuous. -/
theorem qianalytic_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : SkewC2 d → E} (hf : IsRealAnalytic f) : Continuous f := by
  refine continuous_iff_continuousAt.2 fun b₀ ↦ ?_
  obtain ⟨U, hU, P, hP⟩ := hf b₀
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 hU
  have hmem : ∀ y : SkewC2 d, ‖y‖ < ε₀ → b₀ + y ∈ U := fun y hy ↦
    hball (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hy)
  have hbd : ∃ ρ > 0, ∃ m : ℝ, ∀ (k : ℕ) (w : SkewC2 d), ‖w‖ < ρ →
      ‖P k (fun _ ↦ w)‖ ≤ m * (1 / 2) ^ k := by
    refine @qianalytic_geom_bound (SkewC2 d) E _ _ _ _ _ P ε₀ hε₀ fun y hy ↦ ?_
    have h := (hP _ (hmem y hy)).1
    rwa [add_sub_cancel_left] at h
  obtain ⟨ρ, hρ, m, hm⟩ := hbd
  have hcont : ∀ k, Continuous fun y : SkewC2 d ↦ P k (fun _ ↦ y) := fun k ↦
    (P k).cont.comp (continuous_pi fun _ ↦ continuous_id)
  have hon : ContinuousOn (fun y : SkewC2 d ↦ ∑' k, P k (fun _ ↦ y)) (ball 0 (min ρ ε₀)) :=
    continuousOn_tsum (fun k ↦ (hcont k).continuousOn) (summable_geometric_two.mul_left m)
      fun k y hy ↦ hm k y (by simpa using lt_of_lt_of_le (by simpa using hy) (min_le_left _ _))
  have hat : ContinuousAt (fun y : SkewC2 d ↦ ∑' k, P k (fun _ ↦ y)) 0 :=
    hon.continuousAt (ball_mem_nhds _ (lt_min hρ hε₀))
  have hat' : ContinuousAt (fun b : SkewC2 d ↦ ∑' k, P k (fun _ ↦ b - b₀)) b₀ :=
    ContinuousAt.comp (g := fun y : SkewC2 d ↦ ∑' k, P k (fun _ ↦ y)) (by simpa using hat)
      (continuous_id.sub continuous_const).continuousAt
  refine hat'.congr ?_
  filter_upwards [ball_mem_nhds b₀ (lt_min hρ hε₀)] with b hb
  have hb' : ‖b - b₀‖ < ε₀ := by
    simpa [dist_eq_norm] using lt_of_lt_of_le (mem_ball.1 hb) (min_le_right _ _)
  have := (hP b (hball (by simpa [dist_eq_norm] using hb'))).2
  exact this.tsum_eq

end QuenchedIntermittency
