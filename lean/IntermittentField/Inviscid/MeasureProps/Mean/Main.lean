module

public import IntermittentField.Inviscid.MeasureProps.Mean.Lim
import IntermittentField.Inviscid.Limit.Dict

/-! # The mean of the energy measure (Theorem 3.1(d), (e.A.mean))

`ivpropA_mean_of_frontier`: if the means at positive viscosity of `e_a·Mg^ν(D̄)e_a` lie within `ε` of `1`
(ABK Theorem B (1.15) at `L = m = 0` with `E 𝓔(0) ≤ ε`) and `μ(∂D) = 0` almost surely, then
`E μ(D) = (1 + δ) I` with `|δ| ≤ ε` (07:270–285). -/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- Almost surely `μ(D) = μ(D̄)`, when `μ(∂D) = 0` almost surely. -/
theorem ivpropA_cube_eq_univ (M : ABKModel d) {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)}
    (hμ : IsEnergyMeasure M 0 μ) (hfront : ∀ᵐ ω ∂M.P.toMeasure, μ ω (frontier (cube 0 0)) = 0) :
    ∀ᵐ ω ∂M.P.toMeasure, μ ω (cube 0 0) = μ ω Set.univ := by
  have ho : IsOpen (cube (0 : Vec d) 0) := (cube_isDomain 0 0).1
  have hd : Disjoint (cube (0 : Vec d) 0) (frontier (cube 0 0)) := by
    simpa only [ho.interior_eq] using disjoint_interior_frontier (s := cube (0 : Vec d) 0)
  filter_upwards [hfront] with ω hω
  rw [hμ.1 ω Set.univ MeasurableSet.univ, Set.univ_inter, closure_eq_interior_union_frontier,
    ho.interior_eq, VectorMeasure.of_union hd ho.measurableSet isClosed_frontier.measurableSet, hω,
    add_zero]

variable [NeZero d] in
/-- **(e.A.mean)** for an energy measure, given the Theorem B bound at positive viscosity. -/
theorem ivpropA_mean_of_frontier (M : ABKModel d) (hrot : IsRotationInvariant M)
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ)
    (hfront : ∀ᵐ ω ∂M.P.toMeasure, μ ω (frontier (cube 0 0)) = 0) {ε : ℝ}
    (hint : ∀ (ν : {v : ℝ // 0 < v}) (a b : Fin d),
      Integrable (fun ω ↦ ivpropA_diss ν ω a b) M.P.toMeasure)
    (hB : ∀ (ν : {v : ℝ // 0 < v}) (a : Fin d),
      |(ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0) *
        ∫ ω, ivpropA_diss ν ω a a ∂M.P.toMeasure - 1| ≤ ε) :
    ∃ δ : ℝ, |δ| ≤ ε ∧ ∀ a b : Fin d,
      Integrable (fun ω ↦ μ ω (cube 0 0) a b) M.P.toMeasure ∧
      ∫ ω, μ ω (cube 0 0) a b ∂M.P.toMeasure = (1 + δ) * (1 : Mat d) a b := by
  have := ivlim_neBot
  set F : Filter {v : ℝ // 0 < v} := comap Subtype.val (𝓝[>] 0) with hF
  have hcu := ivpropA_cube_eq_univ M hμ hfront
  choose c hc using fun ν ↦ ivpropA_integral_diss_scalar M hrot ν (hint ν)
  set κ : {v : ℝ // 0 < v} → ℝ := fun ν ↦ ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 * c ν
    with hκ
  have hlimij (i j : Fin d) : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ κ ν * (1 : Mat d) i j) F
      (𝓝 (∫ ω, μ ω Set.univ i j ∂M.P.toMeasure)) :=
    (ivpropA_tendsto_mean M hμ hint i j).2.congr fun ν ↦ by rw [hc ν i j, hκ]; ring
  set i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ with hi0
  set g : ℝ := ∫ ω, μ ω Set.univ i0 i0 ∂M.P.toMeasure with hg
  have hbt : Tendsto κ F (𝓝 g) := by simpa using hlimij i0 i0
  refine ⟨g - 1, ?_, fun i j ↦ ?_⟩
  · refine le_of_tendsto' ((hbt.sub_const 1).abs) fun ν ↦ ?_
    have := hB ν i0
    rwa [hc ν i0 i0, Matrix.one_apply_eq, mul_one] at this
  · refine ⟨((ivpropA_tendsto_mean M hμ hint i j).1).congr (hcu.mono fun ω h ↦ by simp only [h]), ?_⟩
    rw [integral_congr_ae (f := fun ω ↦ μ ω (cube 0 0) i j) (g := fun ω ↦ μ ω Set.univ i j)
      (hcu.mono fun ω h ↦ by simp only [h])]
    by_cases hij : i = j
    · subst hij
      have h1 := hlimij i i
      simp only [Matrix.one_apply_eq, mul_one] at h1
      rw [tendsto_nhds_unique h1 hbt]
      simp
    · have h2 : Tendsto (fun ν : {v : ℝ // 0 < v} ↦ κ ν * (1 : Mat d) i j) F (𝓝 0) := by
        simp only [Matrix.one_apply_ne hij, mul_zero]
        exact tendsto_const_nhds
      rw [tendsto_nhds_unique (hlimij i j) h2]
      simp [Matrix.one_apply_ne hij]

end IntermittentField
