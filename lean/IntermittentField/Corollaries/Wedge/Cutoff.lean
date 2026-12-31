module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! # Continuous mapping on an open set of full limit measure

If `∫ f dν_N → ∫ f dν` for every bounded continuous `f`, then the same holds for a bounded measurable `u`
which is continuous on an open set `U` of full `ν`-measure (`06:135`: `log sin θ` on `{Ae₁ ≠ 0, Ae₂ ≠ 0}`).
The proof truncates `u` by cutoffs `φ_k ↑ 1` on `U` with `φ_k u` continuous. -/

public section

open MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

namespace IntermittentField.Corollaries.Wedge

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]

/-- Truncation estimate: `|∫ u - ∫ φ u| ≤ C ∫ (1 - φ)` for `0 ≤ φ ≤ 1`, `|u| ≤ C`. -/
private theorem abs_integral_sub_cutoff_le {ρ : Measure Z} [IsFiniteMeasure ρ] {u : Z → ℝ}
    (hu : Measurable u) {C : ℝ} (hC : ∀ z, |u z| ≤ C) (φ : Z →ᵇ ℝ)
    (hφ : ∀ z, 0 ≤ φ z ∧ φ z ≤ 1) :
    |∫ z, u z ∂ρ - ∫ z, φ z * u z ∂ρ| ≤ C * ∫ z, (1 - φ z) ∂ρ := by
  have hi : Integrable u ρ := Integrable.of_bound hu.aestronglyMeasurable C
    (ae_of_all _ fun z ↦ by simpa using hC z)
  have hφm : Measurable φ := φ.continuous.measurable
  have hi2 : Integrable (fun z ↦ φ z * u z) ρ := Integrable.of_bound (hφm.mul hu).aestronglyMeasurable C
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ z).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hφ z).2).trans (hC z))
  have hi3 : Integrable (fun z ↦ C * (1 - φ z)) ρ := Integrable.of_bound
    (measurable_const.mul (measurable_const.sub hφm)).aestronglyMeasurable (|C|)
    (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.2 (hφ z).2)]
      exact mul_le_of_le_one_right (abs_nonneg _) (by linarith [(hφ z).1]))
  rw [← integral_sub hi hi2, ← integral_const_mul]
  refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le hi3 (ae_of_all _ fun z ↦ ?_))
  rw [Real.norm_eq_abs, show u z - φ z * u z = (1 - φ z) * u z by ring, abs_mul,
    abs_of_nonneg (sub_nonneg.2 (hφ z).2), mul_comm]
  exact mul_le_mul_of_nonneg_right (hC z) (sub_nonneg.2 (hφ z).2)

/-- Continuous mapping: `u` bounded measurable, `φ_k` bounded continuous cutoffs in `[0, 1]` with `φ_k u`
continuous and `φ_k → 1` on an open set `U` of full `ν`-measure. -/
theorem tendsto_integral_of_cutoff {νs : ℕ → Measure Z} {ν : Measure Z} [∀ N, IsFiniteMeasure (νs N)]
    [IsFiniteMeasure ν]
    (hν : ∀ f : Z →ᵇ ℝ, Tendsto (fun N ↦ ∫ z, f z ∂νs N) atTop (𝓝 (∫ z, f z ∂ν)))
    {u : Z → ℝ} (hu : Measurable u) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z, |u z| ≤ C)
    (φ : ℕ → Z →ᵇ ℝ) (hφ : ∀ k z, 0 ≤ φ k z ∧ φ k z ≤ 1)
    (hφu : ∀ k, Continuous fun z ↦ φ k z * u z) {U : Set Z} (hUν : ∀ᵐ z ∂ν, z ∈ U)
    (hlim : ∀ z ∈ U, Tendsto (fun k ↦ φ k z) atTop (𝓝 1)) :
    Tendsto (fun N ↦ ∫ z, u z ∂νs N) atTop (𝓝 (∫ z, u z ∂ν)) := by
  -- the mass of `1 - φ_k` under `ν` tends to zero
  have hb : Tendsto (fun k ↦ ∫ z, (1 - φ k z) ∂ν) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := ν) (F := fun k z ↦ 1 - φ k z)
      (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ 1)
      (fun k ↦ (measurable_const.sub (φ k).continuous.measurable).aestronglyMeasurable)
      (integrable_const _)
      (fun k ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hφ k z).2)]
        linarith [(hφ k z).1])
      (hUν.mono fun z hz ↦ by simpa using (hlim z hz).const_sub 1)
    simpa using this
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (4 * (C + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨k, hk⟩ := (hb.eventually (gt_mem_nhds hδ0)).exists
  let ψ : Z →ᵇ ℝ := BoundedContinuousFunction.const Z 1 - φ k
  let χ : Z →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ φ k z * u z) (hφu k) C
    fun z ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ k z).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hφ k z).2).trans (hC z)
  have hψ : ∀ z, ψ z = 1 - φ k z := fun z ↦ by simp [ψ]
  have h1 := (hν ψ).eventually (gt_mem_nhds (a := ∫ z, ψ z ∂ν + δ) (by linarith))
  have h2 := Metric.tendsto_nhds.1 (hν χ) δ hδ0
  filter_upwards [h1, h2] with N hN1 hN2
  simp only [hψ] at hN1
  have hχ : ∀ z, χ z = φ k z * u z := fun _ ↦ rfl
  simp only [hχ, Real.dist_eq] at hN2
  have e1 := abs_integral_sub_cutoff_le (ρ := νs N) hu hC (φ k) (hφ k)
  have e2 := abs_integral_sub_cutoff_le (ρ := ν) hu hC (φ k) (hφ k)
  have hψν : ∫ z, ψ z ∂ν = ∫ z, (1 - φ k z) ∂ν := by simp only [hψ]
  rw [Real.dist_eq]
  have e3 : C * ∫ z, (1 - φ k z) ∂νs N ≤ C * (2 * δ) := by
    refine mul_le_mul_of_nonneg_left ?_ hC0
    linarith
  have e4 : C * ∫ z, (1 - φ k z) ∂ν ≤ C * δ := mul_le_mul_of_nonneg_left hk.le hC0
  have : (3 * C + 1) * δ < ε := by
    rw [hδ, ← sub_pos]
    have : ε - (3 * C + 1) * (ε / (4 * (C + 1))) = ε * (C + 3) / (4 * (C + 1)) := by
      field_simp; ring
    rw [this]; positivity
  have t1 := abs_sub_le (∫ z, u z ∂νs N) (∫ z, φ k z * u z ∂νs N) (∫ z, u z ∂ν)
  have t2 := abs_sub_le (∫ z, φ k z * u z ∂νs N) (∫ z, φ k z * u z ∂ν) (∫ z, u z ∂ν)
  rw [abs_sub_comm (∫ z, φ k z * u z ∂ν)] at t2
  linarith

end IntermittentField.Corollaries.Wedge
