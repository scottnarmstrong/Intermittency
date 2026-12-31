module

public import MatrixChaos.Composition.Double.CrossDriver.Kernel
public import MatrixChaos.Composition.Double.Limit.Kernel
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The crossover intensity as an `ℝ≥0`-indexed function (`sections/07-pf-composition.tex:75`)

Elementary facts on `g_γ(v) = γ / (1 + ρ e^{2γv})` used in the proof of `tendsto_integral_compE_tree_cross`:
continuity, `0 ≤ g_γ ≤ γ`, the identity `∫₀ᵘ g_γ = crossClock γ ρ u`, and a uniform bound on the kernels
`nvKer`. -/

public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {γ ρ : ℝ}

theorem continuous_crossIntensity (hρ : 0 ≤ ρ) :
    Continuous fun v : ℝ≥0 => γ / (1 + ρ * Real.exp (2 * γ * v)) :=
  continuous_const.div (by fun_prop) fun v => by positivity

theorem crossIntensity_bounds (hγ : 0 < γ) (hρ : 0 ≤ ρ) (v : ℝ≥0) :
    0 ≤ γ / (1 + ρ * Real.exp (2 * γ * v)) ∧ γ / (1 + ρ * Real.exp (2 * γ * v)) ≤ γ :=
  ⟨by positivity, div_le_self hγ.le (by linarith [mul_nonneg hρ (Real.exp_pos (2 * γ * v)).le])⟩

theorem crossClock_nonneg (hγ : 0 < γ) (hρ : 0 ≤ ρ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ crossClock γ ρ u :=
  intervalIntegral.integral_nonneg hu fun r _ => by positivity

theorem integral_crossIntensity {u : ℝ} (hu : 0 ≤ u) :
    ∫ r in (0 : ℝ)..((u.toNNReal : ℝ≥0) : ℝ),
      γ / (1 + ρ * Real.exp (2 * γ * ((r.toNNReal : ℝ≥0) : ℝ))) = crossClock γ ρ u := by
  rw [Real.coe_toNNReal _ hu]
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [Set.uIcc_of_le hu] at hr
  simp only [Real.coe_toNNReal _ hr.1]

theorem IsIsotropicDivFreeCov.exists_abs_nvKer_le
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hQ : IsIsotropicDivFreeCov Q) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ k l k' l' z, |nvKer Q k l k' l' z| ≤ C₀ := by
  choose C hC using fun k l k' l' => hQ.bound_nvKer k l k' l'
  obtain ⟨K, hK⟩ := (Set.finite_range fun p : Fin d × Fin d × Fin d × Fin d =>
    C p.1 p.2.1 p.2.2.1 p.2.2.2).bddAbove
  exact ⟨max K 0, le_max_right _ _, fun k l k' l' z =>
    ((hC k l k' l' z).trans (hK ⟨(k, l, k', l'), rfl⟩)).trans (le_max_left _ _)⟩

end MatrixChaos
