module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Portmanteau step of the share of the intense cells (`04-similarity.tex:121-123`)

If probability measures `ρ N` on `[0, ∞)` converge weakly to `ρ₀`, which has no atoms, then
`ρ N (s, ∞) → ρ₀ (s, ∞)` and `∫ x 1_{x ≤ s} dρ N → ∫ x 1_{x ≤ s} dρ₀`: the function
`x ↦ x 1_{x ≤ s}` equals `min (max x 0) s - s 1_{x > s}` on `[0, ∞)`, a bounded continuous function
minus an indicator continuous off the point `s`. -/

public section

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

namespace LagrangianIntermittency.Share

/-- `x ↦ min (max x 0) s` as a bounded continuous function (`0 ≤ s`). -/
private noncomputable def clip (s : ℝ) (hs : 0 ≤ s) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ min (max x 0) s) (by fun_prop) s
    fun x ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [le_min (le_max_right x 0) hs], min_le_right _ _⟩

private theorem integral_ite_le (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hpos : ∀ᵐ x ∂ρ, 0 ≤ x)
    {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, (if x ≤ s then x else 0) ∂ρ = ∫ x, clip s hs x ∂ρ - s * ρ.real (Ioi s) := by
  have h1 : Integrable (fun x ↦ s * (Ioi s).indicator 1 x) ρ :=
    ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi).const_mul s
  rw [← integral_indicator_one measurableSet_Ioi, ← integral_const_mul,
    ← integral_sub ((clip s hs).integrable ρ) h1]
  refine integral_congr_ae (hpos.mono fun x hx ↦ ?_)
  by_cases h : x ≤ s
  · simp [clip, h, hx, not_lt.2 h]
  · have h' := (not_le.1 h).le
    simp [clip, h, hx, not_le.1 h, min_eq_right h']

theorem integral_ite_one (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (s : ℝ) :
    ∫ x, (if s < x then (1 : ℝ) else 0) ∂ρ = ρ.real (Ioi s) := by
  rw [← integral_indicator_one measurableSet_Ioi]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [indicator])

theorem integral_ite_lt_add_le (ρ : Measure ℝ) (hρ : Integrable (fun x : ℝ ↦ x) ρ) (s : ℝ) :
    ∫ x, (if s < x then x else 0) ∂ρ + ∫ x, (if x ≤ s then x else 0) ∂ρ = ∫ x, x ∂ρ := by
  have h1 : ∫ x, (if s < x then x else 0) ∂ρ = ∫ x in Ioi s, x ∂ρ := by
    rw [← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [indicator])
  have h2 : ∫ x, (if x ≤ s then x else 0) ∂ρ = ∫ x in (Ioi s)ᶜ, x ∂ρ := by
    rw [← integral_indicator measurableSet_Ioi.compl]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp [indicator])
  rw [h1, h2, integral_add_compl measurableSet_Ioi hρ]

/-- Convergence of `ρ N (s, ∞)` and of `∫ x 1_{x ≤ s}` (see the module docstring). -/
theorem tendsto_share_limits {ρ : ℕ → Measure ℝ} {ρ₀ : Measure ℝ} [∀ N, IsProbabilityMeasure (ρ N)]
    [IsProbabilityMeasure ρ₀]
    (hρ : ∀ g : ℝ →ᵇ ℝ, Tendsto (fun N ↦ ∫ x, g x ∂ρ N) atTop (𝓝 (∫ x, g x ∂ρ₀)))
    (hpos : ∀ N, ∀ᵐ x ∂ρ N, 0 ≤ x) (hpos₀ : ∀ᵐ x ∂ρ₀, 0 ≤ x) (hatom : ∀ t, ρ₀ {t} = 0) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun N ↦ (ρ N).real (Ioi s)) atTop (𝓝 (ρ₀.real (Ioi s))) ∧
      Tendsto (fun N ↦ ∫ x, (if x ≤ s then x else 0) ∂ρ N) atTop
        (𝓝 (∫ x, (if x ≤ s then x else 0) ∂ρ₀)) := by
  let μ : ℕ → ProbabilityMeasure ℝ := fun N ↦ ⟨ρ N, inferInstance⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨ρ₀, inferInstance⟩
  have hw : Tendsto μ atTop (𝓝 μ₀) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hρ
  have h1 : Tendsto (fun N ↦ (ρ N).real (Ioi s)) atTop (𝓝 (ρ₀.real (Ioi s))) := by
    have := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hw
      (E := Ioi s) (by rw [frontier_Ioi]; exact hatom s)
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp this
  refine ⟨h1, ?_⟩
  simp_rw [integral_ite_le _ (hpos _) hs, integral_ite_le ρ₀ hpos₀ hs]
  exact (hρ (clip s hs)).sub (h1.const_mul s)

end LagrangianIntermittency.Share
