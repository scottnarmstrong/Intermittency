module

public import IntermittentField.Inviscid.Measure.Slab
public import IntermittentField.Inviscid.Measure.Test
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# The approximants `φ_δ f_δ` of Step 5 (Theorem 3.1(d), 07:281)

For `f` continuous on `D̄` and `δ ∈ (0, 1/4)` there is `g = φ_δ f_δ ∈ C_c^∞(D)` with
`|f - g| ≤ δ + (2B + 1) 1_{N_δ(∂D)}` on `D`, `B = sup_{D̄} |f|`.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff

namespace IntermittentField

variable {d : ℕ}

/-- A point of `D` at sup-distance `≥ 1/2 - δ` from the origin lies in `N_δ(∂D)`. -/
private theorem ivmex_mem_thickening {δ : ℝ} (hδ : δ < 1 / 4) {x : Fin d → ℝ} (hx : x ∈ ball (0 : Fin d → ℝ) (1 / 2))
    (hxδ : 1 / 2 - δ < ‖x‖) : x ∈ thickening δ (frontier (ball (0 : Fin d → ℝ) (1 / 2))) := by
  have hn : 0 < ‖x‖ := by linarith
  rw [mem_thickening_iff]
  refine ⟨((1 / 2 : ℝ) / ‖x‖) • x, ?_, ?_⟩
  · rw [frontier_ball _ (by norm_num), mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    field_simp
  · rw [dist_eq_norm, show x - ((1 / 2 : ℝ) / ‖x‖) • x = (1 - (1 / 2 : ℝ) / ‖x‖) • x by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    rw [mem_ball, dist_zero_right] at hx
    have : |1 - (1 / 2 : ℝ) / ‖x‖| * ‖x‖ = 1 / 2 - ‖x‖ := by
      rw [abs_of_nonpos, neg_mul, sub_mul, div_mul_cancel₀ _ hn.ne', one_mul, neg_sub]
      rw [sub_nonpos, one_le_div hn]; linarith
    rw [this]; linarith

/-- A function continuous on `D̄` is the restriction of a continuous function (Tietze). -/
theorem ivmex_extend {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f (closedBall (0 : Fin d → ℝ) (1 / 2))) :
    ∃ F : (Fin d → ℝ) → ℝ, Continuous F ∧ ∀ x ∈ closedBall (0 : Fin d → ℝ) (1 / 2), F x = f x := by
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq (isClosed_closedBall (x := (0 : Fin d → ℝ)) (ε := 1 / 2))
    (⟨fun x ↦ f x, hf.domRestrict⟩ : C(closedBall (0 : Fin d → ℝ) (1 / 2), ℝ))
  exact ⟨F, F.continuous, fun x hx ↦ congrArg (fun g : C(closedBall (0 : Fin d → ℝ) (1 / 2), ℝ) ↦ g ⟨x, hx⟩) hF⟩

/-- **Step 5 approximants**: `F` continuous is within `δ + (2B+1) 1_{N_δ(∂D)}` of `g = φ_δ F_δ ∈ C_c^∞(D)`
on `D`, where `|F| ≤ B` on `D̄`. -/
theorem ivmex_approx {F : (Fin d → ℝ) → ℝ} (hFc : Continuous F) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x ∈ closedBall (0 : Fin d → ℝ) (1 / 2), |F x| ≤ B) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∃ g : (Fin d → ℝ) → ℝ, ivmeasA_IsTest g ∧
        ∀ x ∈ ball (0 : Fin d → ℝ) (1 / 2), |F x - g x| ≤
          δ + (2 * B + 1) * (thickening δ (frontier (ball (0 : Fin d → ℝ) (1 / 2)))).indicator 1 x := by
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : Fin d → ℝ) (1 / 2)).exists_bound_of_continuousOn hFc.continuousOn
  set B := max B₀ 0 with hBdef
  have hB : ∀ x ∈ closedBall (0 : Fin d → ℝ) (1 / 2), |F x| ≤ B := fun x hx ↦
    (hB₀ x hx).trans (le_max_left _ _)
  refine ⟨B, le_max_right _ _, hB, fun δ hδ hδ4 ↦ ?_⟩
  have huc : UniformContinuousOn F (closedBall (0 : Fin d → ℝ) 1) :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hFc.continuousOn
  obtain ⟨ε, hε, hεF⟩ := Metric.uniformContinuousOn_iff.1 huc δ hδ
  obtain ⟨Fδ, hFδ, hFδd⟩ := hFc.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
    (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2))
  have hclose : ∀ a ∈ closedBall (0 : Fin d → ℝ) (1 / 2), dist (Fδ a) (F a) ≤ δ := fun a ha ↦ by
    refine hFδd a δ fun x hx ↦ ?_
    rw [mem_ball, lt_min_iff] at hx
    have hx1 : x ∈ closedBall (0 : Fin d → ℝ) 1 := by
      rw [mem_closedBall, dist_zero_right] at ha ⊢
      have := dist_le_pi_dist x a
      have h2 : ‖x‖ ≤ ‖a‖ + dist x a := by
        have := norm_le_norm_add_norm_sub' x a
        rwa [← dist_eq_norm] at this
      linarith [hx.2]
    exact (hεF x hx1 a (closedBall_subset_closedBall (by norm_num) ha) hx.1).le
  obtain ⟨φ, ⟨hφ1, hφ2, hφ3⟩, hφ01, hφ⟩ := ivmeasA_cutoff (d := d) hδ hδ4
  refine ⟨fun x ↦ φ x * Fδ x, ⟨hφ1.mul hFδ, hφ2.mul_right, (tsupport_mul_subset_left).trans hφ3⟩, fun x hx ↦ ?_⟩
  have hxK : x ∈ closedBall (0 : Fin d → ℝ) (1 / 2) := ball_subset_closedBall hx
  have hind : 0 ≤ (thickening δ (frontier (ball (0 : Fin d → ℝ) (1 / 2)))).indicator (1 : (Fin d → ℝ) → ℝ) x :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hB0 : 0 ≤ B := le_max_right _ _
  by_cases hxn : ‖x‖ ≤ 1 / 2 - δ
  · have h1 : φ x = 1 := hφ x (by rwa [mem_closedBall, dist_zero_right])
    have := hclose x hxK
    rw [Real.dist_eq] at this
    show |F x - φ x * Fδ x| ≤ _
    rw [h1, one_mul, abs_sub_comm]
    have : 0 ≤ (2 * B + 1) * (thickening δ (frontier (ball (0 : Fin d → ℝ) (1 / 2)))).indicator 1 x :=
      mul_nonneg (by linarith) hind
    linarith
  · have hxN := ivmex_mem_thickening hδ4 hx (not_le.1 hxn)
    have hone : (thickening δ (frontier (ball (0 : Fin d → ℝ) (1 / 2)))).indicator (1 : (Fin d → ℝ) → ℝ) x = 1 := by
      rw [Set.indicator_of_mem hxN]; rfl
    rw [hone]
    have h2 := hclose x hxK
    rw [Real.dist_eq] at h2
    have h3 := hB x hxK
    have h4 : |Fδ x| ≤ B + δ := by
      have := abs_sub_abs_le_abs_sub (Fδ x) (F x)
      linarith [(abs_le.1 h2).1, (abs_le.1 h2).2, abs_nonneg (Fδ x)]
    show |F x - φ x * Fδ x| ≤ _
    have h5 : |φ x * Fδ x| ≤ B + δ := by
      rw [abs_mul, abs_of_nonneg (hφ01 x).1]
      nlinarith [(hφ01 x).2, abs_nonneg (Fδ x)]
    calc |F x - φ x * Fδ x| ≤ |F x| + |φ x * Fδ x| := abs_sub _ _
      _ ≤ δ + (2 * B + 1) * 1 := by linarith

end IntermittentField
