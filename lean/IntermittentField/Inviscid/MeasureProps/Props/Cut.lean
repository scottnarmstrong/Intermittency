module

public import IntermittentField.Inviscid.Measure.Slab
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import IntermittentField.Inviscid.Uniqueness.Approximation

/-!
# Continuous cutoffs of sup-balls and of their frontiers

For `Q = B(c, r)`: `ivprop_phi Q n = min 1 (n dist(·, Qᶜ)) ↑ 1_Q`, and `ivprop_psi B m = max 0 (1 - m dist(·, B))`
decreases to `1_B` for a closed nonempty `B` (we use `B = ∂Q`). Differences `φ_m - φ_n` (`m ≥ n`) and `ψ_m` are
supported in `N_δ(∂Q)` (`ivmeasA_nbhd`) once `1/n ≤ δ` resp. `1/m ≤ δ`.
`ivprop_tendsto_integral_indicator` is dominated convergence for vector measures.
-/

public section

open MeasureTheory Filter Topology Metric Set

namespace IntermittentField

variable {d : ℕ}

/-- The inner cutoff `min 1 (n dist(x, Qᶜ))` of an open set `Q`. -/
@[expose] noncomputable def ivprop_phi (Q : Set (Fin d → ℝ)) (n : ℕ) (x : Fin d → ℝ) : ℝ :=
  min 1 (n * infDist x Qᶜ)

/-- The cutoff `max 0 (1 - m dist(x, B))` of a set `B`. -/
@[expose] noncomputable def ivprop_psi (B : Set (Fin d → ℝ)) (m : ℕ) (x : Fin d → ℝ) : ℝ :=
  max 0 (1 - m * infDist x B)

theorem ivprop_continuous_phi (Q : Set (Fin d → ℝ)) (n : ℕ) : Continuous (ivprop_phi Q n) :=
  continuous_const.min (continuous_const.mul (continuous_infDist_pt _))

theorem ivprop_continuous_psi (B : Set (Fin d → ℝ)) (m : ℕ) : Continuous (ivprop_psi B m) :=
  continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_infDist_pt _)))

theorem ivprop_phi_nonneg (Q : Set (Fin d → ℝ)) (n : ℕ) (x : Fin d → ℝ) : 0 ≤ ivprop_phi Q n x :=
  le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) infDist_nonneg)

theorem ivprop_phi_le_one (Q : Set (Fin d → ℝ)) (n : ℕ) (x : Fin d → ℝ) : ivprop_phi Q n x ≤ 1 :=
  min_le_left _ _


theorem ivprop_phi_mono (Q : Set (Fin d → ℝ)) {n m : ℕ} (h : n ≤ m) (x : Fin d → ℝ) :
    ivprop_phi Q n x ≤ ivprop_phi Q m x :=
  min_le_min le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) infDist_nonneg)

theorem ivprop_psi_nonneg (B : Set (Fin d → ℝ)) (m : ℕ) (x : Fin d → ℝ) : 0 ≤ ivprop_psi B m x :=
  le_max_left _ _

theorem ivprop_psi_le_one (B : Set (Fin d → ℝ)) (m : ℕ) (x : Fin d → ℝ) : ivprop_psi B m x ≤ 1 :=
  max_le zero_le_one (by nlinarith [Nat.cast_nonneg (α := ℝ) m, infDist_nonneg (x := x) (s := B)])

/-- `φ_n ↑ 1_Q` for an open `Q` with nonempty complement. -/
theorem ivprop_tendsto_phi {Q : Set (Fin d → ℝ)} (hQ : IsOpen Q) (hne : Qᶜ.Nonempty) (x : Fin d → ℝ) :
    Tendsto (fun n ↦ ivprop_phi Q n x) atTop (𝓝 (Q.indicator (fun _ ↦ (1 : ℝ)) x)) := by
  by_cases hx : x ∈ Q
  · rw [indicator_of_mem hx]
    have hpos : 0 < infDist x Qᶜ := (hQ.isClosed_compl.notMem_iff_infDist_pos hne).1 (by simpa using hx)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / infDist x Qᶜ)
    filter_upwards [eventually_ge_atTop N] with n hn
    have : 1 ≤ (n : ℝ) * infDist x Qᶜ := by
      rw [div_le_iff₀ hpos] at hN
      nlinarith [(Nat.cast_le (α := ℝ)).2 hn]
    simp [ivprop_phi, this]
  · rw [indicator_of_notMem hx]
    have : infDist x Qᶜ = 0 := infDist_zero_of_mem (by simpa using hx)
    simp [ivprop_phi, this]

/-- `ψ_m → 1_B` for a closed nonempty `B`. -/
theorem ivprop_tendsto_psi {B : Set (Fin d → ℝ)} (hB : IsClosed B) (hne : B.Nonempty) (x : Fin d → ℝ) :
    Tendsto (fun m ↦ ivprop_psi B m x) atTop (𝓝 (B.indicator (fun _ ↦ (1 : ℝ)) x)) := by
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    have : infDist x B = 0 := infDist_zero_of_mem hx
    simp [ivprop_psi, this]
  · rw [indicator_of_notMem hx]
    have hpos : 0 < infDist x B := (hB.notMem_iff_infDist_pos hne).1 hx
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / infDist x B)
    filter_upwards [eventually_ge_atTop N] with m hm
    have : 1 ≤ (m : ℝ) * infDist x B := by
      rw [div_le_iff₀ hpos] at hN
      nlinarith [(Nat.cast_le (α := ℝ)).2 hm]
    simp [ivprop_psi, this]

/-- `ψ_m` is supported in `N_δ(B)` once `1/m ≤ δ`. -/
theorem ivprop_psi_le_indicator {B : Set (Fin d → ℝ)} (hne : B.Nonempty) {δ : ℝ} {m : ℕ} (hm : 0 < m)
    (hδ : 1 / (m : ℝ) ≤ δ) (x : Fin d → ℝ) :
    ivprop_psi B m x ≤ (thickening δ B).indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ thickening δ B
  · rw [indicator_of_mem hx]
    exact max_le zero_le_one (by nlinarith [Nat.cast_nonneg (α := ℝ) m, infDist_nonneg (x := x) (s := B)])
  · rw [indicator_of_notMem hx]
    have : δ ≤ infDist x B := by
      by_contra h
      exact hx ((mem_thickening_iff_infDist_lt hne).2 (not_le.1 h))
    have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have : 1 ≤ (m : ℝ) * infDist x B := by
      rw [div_le_iff₀ hm'] at hδ
      nlinarith
    exact max_le le_rfl (by linarith)

/-- **Dominated convergence for vector measures** for continuous `[-1, 1]`-valued integrands
converging pointwise to an indicator. -/
theorem ivprop_tendsto_integral_indicator {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ν : VectorMeasure X F}
    {G : ℕ → X → ℝ} (hG : ∀ n, Continuous (G n)) (hb : ∀ n x, |G n x| ≤ 1) {E : Set X}
    (hE : MeasurableSet E) (hlim : ∀ x, Tendsto (fun n ↦ G n x) atTop (𝓝 (E.indicator (fun _ ↦ (1 : ℝ)) x))) :
    Tendsto (fun n ↦ ∫ᵛ x, G n x ∂•ν) atTop (𝓝 (ν E)) := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  have := ivuniq_isFiniteMeasure_variation ν
  have h := VectorMeasure.tendsto_integral_of_dominated_convergence (B := ContinuousLinearMap.lsmul ℝ ℝ)
    (μ := ν) (fun _ ↦ (1 : ℝ)) (fun n ↦ (hG n).aestronglyMeasurable) (integrable_const _)
    (fun n ↦ Eventually.of_forall fun x ↦ by simpa using hb n x) (Eventually.of_forall hlim)
  have e : ∫ᵛ x, E.indicator (fun _ : X ↦ (1 : ℝ)) x ∂•ν = ν E := by
    rw [VectorMeasure.integral_indicator_const _ hE]
    simp
  rwa [e] at h

end IntermittentField
