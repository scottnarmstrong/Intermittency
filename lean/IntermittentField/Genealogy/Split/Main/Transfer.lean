module

public import IntermittentField.Genealogy.Split.Basic
public import IntermittentField.Genealogy.Split.Density

/-! # Transfer of the `L²` convergence from `U^♯` to `U` (`06:94-96`)

`u ↦ ∫ f (gnsplitB … u ω) dP` is measurable (the cell of `u + r_i` takes countably many values), and the
density comparison `gnsplit_integral_compare` with `ε_♯ → 0` carries the convergence of `∫ F_N dU^♯` to `0` over to any
sequence of laws `μ N` of density at most `K` times uniform. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped BoundedContinuousFunction

namespace IntermittentField

variable {d : ℕ}

/-- `u ↦ ∫ f (gnsplitB M s n r u ω) dP` is measurable. -/
theorem gnsplit_measurable_inner [NeZero d] (M : ABKModel d) (s : ℤ) {k : ℕ} (n : Fin k → ℤ) (r : Fin k → Vec d)
    (f : (Fin k → Mat d) →ᵇ ℝ) : Measurable fun u ↦ ∫ ω, f (gnsplitB M s n r u ω) ∂M.P.toMeasure :=
  (measurable_of_countable (fun z : Fin k → Fin d → ℤ ↦ ∫ ω, f (fun i ↦ cubeMatrix M.nu_pos s 0
    (cube (latticePt (n i) (z i)) (n i)) ω) ∂M.P.toMeasure)).comp
    (measurable_pi_iff.2 fun i ↦ (gndesc_measurable_cellOf (n i)).comp (measurable_id.add_const _))

/-- The density comparison, along a sequence, with `ε_♯ → 0`. -/
theorem gnsplit_transfer {K : ℝ} (hK : 0 ≤ K) {lp h s : ℕ → ℤ} (hh : ∀ N, 1 ≤ h N)
    (hhR : Tendsto (fun N ↦ (h N : ℝ)) atTop atTop) (hs : ∀ N, lp N + h N ≤ s N - 2)
    (μ : ℕ → Measure (Vec d)) (hdens : ∀ N, μ N ≤ ENNReal.ofReal (K * (3 : ℝ) ^ (-((d : ℤ) * (s N - 2)))) •
      volume.restrict (cube (0 : Vec d) (s N - 2))) (F : ℕ → Vec d → ℝ) (hF : ∀ N, Measurable (F N)) {C : ℝ}
    (hF0 : ∀ N u, 0 ≤ F N u) (hFC : ∀ N u, F N u ≤ C)
    (hU : Tendsto (fun N ↦ ∫ u, F N u ∂gnsplitU d (lp N) (h N) (s N)) atTop (𝓝 0)) :
    Tendsto (fun N ↦ ∫ u, F N u ∂μ N) atTop (𝓝 0) := by
  have hε := gnsplitEps_tendsto (d := d) hhR
  have hup : Tendsto (fun N ↦ K * (1 - gnsplitEps d (h N)) * ∫ u, F N u ∂gnsplitU d (lp N) (h N) (s N) +
      K * gnsplitEps d (h N) * C) atTop (𝓝 (K * (1 - 0) * 0 + K * 0 * C)) :=
    ((tendsto_const_nhds.mul (tendsto_const_nhds.sub hε)).mul hU).add ((tendsto_const_nhds.mul hε).mul tendsto_const_nhds)
  rw [mul_zero, mul_zero, zero_mul, add_zero] at hup
  exact squeeze_zero (fun N ↦ integral_nonneg (hF0 N)) (fun N ↦
    gnsplit_integral_compare hK (hh N) (hs N) (hdens N) (hF N) (hF0 N) (hFC N)) hup

/-- Two integrals of functions bounded by `B` against probability measures differ by at most `2 B`. -/
theorem gnsplit_integral_sub_sq_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (P : Measure α)
    (ρ : Measure β) [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] (g : α → ℝ) (f : β → ℝ) {B : ℝ}
    (hg : ∀ x, |g x| ≤ B) (hf : ∀ x, |f x| ≤ B) : (∫ x, g x ∂P - ∫ x, f x ∂ρ) ^ 2 ≤ (2 * B) ^ 2 := by
  have h1 : |∫ x, g x ∂P| ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (f := g) (C := B) (Eventually.of_forall hg)
  have h2 : |∫ x, f x ∂ρ| ≤ B := by
    simpa using norm_integral_le_of_norm_le_const (μ := ρ) (f := f) (C := B) (Eventually.of_forall hf)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2

end IntermittentField
