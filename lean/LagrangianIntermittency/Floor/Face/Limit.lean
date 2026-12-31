module

public import LagrangianIntermittency.Floor.Face.Core

/-! # The cube integral of a weak derivative (`sections/06-floor.tex:29-33`)

Letting `δ → 0` in `liface_weak_bound`: `φ_δ → 1_{closedBall y r}` boundedly, so `∫_V g φ_δ → ∫_{□} g`.
This gives `|∫_{y + □} ∂ᵢu| ≤ K(0) (2r)^{d-1}` when `|u(x) - u(x + 2r eᵢ)| ≤ K(0)` near the lower face. -/

public section

open MeasureTheory Set Metric Homogenization Filter Topology

namespace LagrangianIntermittency

variable {d : ℕ} {y : Vec d} {r : ℝ} {i : Fin d}

/-- A sequence `δ_j ↓ 0` and `δ₀ > 0` with `closedBall y (r + δ₀) ⊆ V` and `δ_j ≤ δ₀`. -/
theorem liface_exists_seq {V : Set (Vec d)} (hV : IsOpen V) (hr : 0 < r)
    (hQ : closedBall y r ⊆ V) : ∃ δ0 : ℝ, 0 < δ0 ∧ closedBall y (r + δ0) ⊆ V ∧
      ∃ δj : ℕ → ℝ, (∀ j, 0 < δj j) ∧ (∀ j, δj j ≤ δ0) ∧ Tendsto δj atTop (𝓝 0) := by
  obtain ⟨δ0, hδ0, hsub0⟩ := (isCompact_closedBall y r).exists_cthickening_subset_open hV hQ
  refine ⟨δ0, hδ0, (closedBall_subset_closedBall (by linarith : r + δ0 ≤ δ0 + r)).trans
    (by rw [← cthickening_closedBall hδ0.le hr.le y]; exact hsub0), fun j ↦ δ0 * (1 / ((j : ℝ) + 1)),
    fun j ↦ by positivity, fun j ↦ ?_, ?_⟩
  · have : 1 / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    simpa using mul_le_mul_of_nonneg_left this hδ0.le
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ0

/-- The open cube `ball y r` and the closed cube `closedBall y r` agree a.e. -/
theorem liface_ball_ae_eq_closedBall [Nonempty (Fin d)] (y : Vec d) (r : ℝ) :
    ball y r =ᵐ[volume] closedBall y r :=
  ae_eq_of_subset_of_measure_ge ball_subset_closedBall
    (Measure.addHaar_closedBall_eq_addHaar_ball volume y r).le measurableSet_ball.nullMeasurableSet
    (isCompact_closedBall y r).measure_lt_top.ne

/-- **The test integrals converge to the cube integral.** If `δ_j → 0` with `δ_j > 0`, then
`∫_V g φ_{δ_j} → ∫_{ball y r} g` for `g` integrable on `V ⊇ closedBall y r`. -/
theorem liface_tendsto_cube [Nonempty (Fin d)] {V : Set (Vec d)} {g : Vec d → ℝ}
    (hg : IntegrableOn g V) (hr : 0 < r) (hQ : closedBall y r ⊆ V) {δj : ℕ → ℝ}
    (hδpos : ∀ j, 0 < δj j) (hδlim : Tendsto δj atTop (𝓝 0)) :
    Tendsto (fun j ↦ ∫ x in V, g x * lifaceTest y r (δj j) x) atTop
      (𝓝 (∫ x in ball y r, g x)) := by
  have hD := tendsto_integral_of_dominated_convergence (μ := volume.restrict V)
    (F := fun j x ↦ g x * lifaceTest y r (δj j) x) (f := (closedBall y r).indicator g)
    (fun x ↦ ‖g x‖)
    (fun j ↦ hg.aestronglyMeasurable.mul
      (lifaceTest_contDiff.continuous.aestronglyMeasurable))
    hg.norm
    (fun j ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [norm_mul]
      refine mul_le_of_le_one_right (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (lifaceTest_nonneg hr.le (hδpos j) x)]
      exact lifaceTest_le_one hr.le (hδpos j) x)
    (Filter.Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ closedBall y r
      · simp only [indicator_of_mem hx]
        exact tendsto_const_nhds.congr fun j ↦
          by rw [lifaceTest_of_mem hr.le (hδpos j) hx, mul_one]
      · rw [indicator_of_notMem hx]
        have hε : 0 < dist x y - r := by
          rw [mem_closedBall, not_le] at hx; linarith
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hδlim.eventually (gt_mem_nhds hε)] with j hj
        rw [lifaceTest_of_notMem hr.le (hδpos j) (fun h ↦ by
          rw [mem_closedBall] at h; linarith), mul_zero])
  have heq : ∫ x in V, (closedBall y r).indicator g x = ∫ x in ball y r, g x := by
    rw [integral_indicator measurableSet_closedBall,
      Measure.restrict_restrict measurableSet_closedBall, inter_eq_left.2 hQ]
    exact setIntegral_congr_set (liface_ball_ae_eq_closedBall y r).symm
  rwa [heq] at hD

/-- **The cube integral of a weak derivative.** Let `g` be the weak `i`-th derivative of `u` on an
open set `V` containing the closed cube `closedBall y r`, with `g` and `u` integrable on `V`. If
`|u(x) - u(x + (2r + δ) eᵢ)| ≤ K(δ)` for a.e. `x` of the lower slab of `closedBall y (r + δ)`, for
small `δ > 0`, with `K` continuous, then `|∫_{ball y r} g| ≤ K(0) (2r)^{d-1}`. -/
theorem liface_abs_integral_le {V : Set (Vec d)} (hV : IsOpen V) {u g : Vec d → ℝ}
    (hw : HasWeakPartialDerivOn V i u g) (hg : IntegrableOn g V) (hu : IntegrableOn u V)
    (hr : 0 < r) (hQ : closedBall y r ⊆ V) {K : ℝ → ℝ} (hK : Continuous K)
    (hK0 : ∀ δ, 0 < δ → 0 ≤ K δ)
    (hb : ∀ δ, 0 < δ → closedBall y (r + δ) ⊆ V → ∀ᵐ x ∂volume,
      x ∈ closedBall y (r + δ) → x i ≤ y i - r →
        |u x - u (x + (2 * r + δ) • basisVec i)| ≤ K δ) :
    |∫ x in ball y r, g x| ≤ K 0 * (2 * r) ^ (d - 1) := by
  have : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨δ0, hδ0, hδ0V, δj, hδpos, hδle, hδlim⟩ := liface_exists_seq hV hr hQ
  have hsub : ∀ j, closedBall y (r + δj j) ⊆ V := fun j ↦
    (closedBall_subset_closedBall (by linarith [hδle j])).trans hδ0V
  have hlim := liface_tendsto_cube hg hr hQ hδpos hδlim
  have hbound : ∀ j, |∫ x in V, g x * lifaceTest y r (δj j) x| ≤
      K (δj j) * (2 * r + 2 * δj j) ^ (d - 1) := fun j ↦
    liface_weak_bound hw hu hr.le (hδpos j) (hsub j) (hK0 _ (hδpos j))
      (hb _ (hδpos j) (hsub j))
  refine le_of_tendsto_of_tendsto' hlim.abs ?_ hbound
  have h2 : Continuous fun δ : ℝ ↦ (2 * r + 2 * δ) ^ (d - 1) := by fun_prop
  simpa using ((hK.tendsto 0).comp hδlim).mul ((h2.tendsto 0).comp hδlim)

end LagrangianIntermittency
