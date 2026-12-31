module

public import MatrixChaos.Common.Ito.Sum.Estimate
public import MatrixChaos.Frozen.Defs.stochSum
public import MatrixChaos.Frozen.Defs.TendstoInL2
import MatrixChaos.Common.Euler.L2.Limit
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import MatrixChaos.Composition.Double.Coupling3.Riemann

/-! # Fixed-time convergence of stochastic Riemann sums

A coarse sum is compared directly to any uniform subdivision. Uniform continuity
of the second-moment increment on the compact time interval controls all subdivisions
at once.
-/

public section
open MeasureTheory ProbabilityTheory Filter Matrix Finset
open scoped NNReal ENNReal Topology

namespace MatrixChaos
variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {Λ : ℝ≥0} {C₀ : ℝ}
  {B Z : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
  {Sig : ℝ → Fin d → Fin d → Fin d → Fin d → ℝ}

open EulerL2






/-- A grid time with index at most the step count lies within the interval. -/
theorem itoSum_grid_le {t : ℝ≥0} {N k : ℕ} (hk : k ≤ N) : (k : ℝ≥0) * t / N ≤ t := by
  by_cases hN : N = 0
  · simp [hN]
  · exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))).2
      (by rw [mul_comm t]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))


/-- A grid time with index at most the step count lies within the interval. -/
theorem itoSum_grid_length (t : ℝ≥0) (N k : ℕ) :
    (((k + 1 : ℕ) : ℝ≥0) * t / N : ℝ≥0).toReal - ((k : ℝ≥0) * t / N : ℝ≥0).toReal = (t : ℝ) / N := by
  push_cast
  rw [add_one_mul, add_div, add_sub_cancel_left]



section Driver
variable (hB : IsEulerDriver P Λ C₀ B Sig)
  (hBa : ∀ t ≤ Λ, Measurable[𝓕 t] (B t))
  (hind : ∀ s t : ℝ≥0, s ≤ t → t ≤ Λ →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
  (hZa : ∀ t ≤ Λ, Measurable[𝓕 t] (Z t))
  {t : ℝ≥0} (ht : t ≤ Λ)






end Driver
end MatrixChaos
