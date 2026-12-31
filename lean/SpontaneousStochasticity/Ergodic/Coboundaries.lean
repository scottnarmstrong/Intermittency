module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Dynamics.Ergodic.Action.Basic
import Mathlib.Dynamics.Ergodic.Function
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! # Density of constants and bounded lattice coboundaries -/

public section

namespace SpontaneousStochasticity.Ergodic

open Filter MeasureTheory
open scoped InnerProductSpace Topology

variable {Γ Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {τ : Γ → Ω → Ω}

private theorem ae_const_of_invariant_real
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ z, (τ z) ⁻¹' s =ᵐ[μ] s) →
      EventuallyEmptyOrUniv s (ae μ))
    {g : Ω → ℝ} (hg : Measurable g) (hinv : ∀ z, g ∘ τ z =ᵐ[μ] g) :
    ∃ c : ℝ, g =ᵐ[μ] fun _ => c := by
  refine exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  have hpre : ∀ z, (τ z) ⁻¹' (g ⁻¹' U) =ᵐ[μ] g ⁻¹' U := fun z =>
    (hinv z).mono fun ω hω => by
      change (g (τ z ω) ∈ U) = (g ω ∈ U)
      rw [show g (τ z ω) = g ω from hω]
  exact eventuallyEmptyOrUniv_iff.mp (herg (g ⁻¹' U) (hg hU) hpre)

/-- In (L^2), the constants and coboundaries of bounded functions have
dense linear span for an ergodic family of measure-preserving maps. -/
theorem eq_top_of_closed_contains_coboundaries [IsFiniteMeasure μ]
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (herg : ∀ s : Set Ω, MeasurableSet s → (∀ z, (τ z) ⁻¹' s =ᵐ[μ] s) →
      EventuallyEmptyOrUniv s (ae μ))
    (K : Submodule ℝ (Lp ℝ 2 μ)) (hK : IsClosed (K : Set (Lp ℝ 2 μ)))
    (hconst : ∀ c : ℝ, (memLp_const c : MemLp (fun _ : Ω => c) 2 μ).toLp _ ∈ K)
    (hbounded : ∀ z (g : Lp ℝ 2 μ), (∃ C : ℝ, ∀ᵐ ω ∂μ, ‖g ω‖ ≤ C) →
      g - Lp.compMeasurePreserving (τ z) (hτ z) g ∈ K) :
    K = ⊤ := by
  have hfull (z : Γ) (g : Lp ℝ 2 μ) :
      g - Lp.compMeasurePreserving (τ z) (hτ z) g ∈ K := by
    let T := Lp.compMeasurePreservingₗᵢ ℝ (τ z) (hτ z) (E := ℝ) (p := 2)
    have hcont : Continuous fun f : Lp ℝ 2 μ => f - T f :=
      continuous_id.sub T.continuous
    have hc : IsClosed {f : Lp ℝ 2 μ | f - T f ∈ K} := hK.preimage hcont
    have hsub : closure (Lp.simpleFunc ℝ 2 μ : Set (Lp ℝ 2 μ)) ⊆
        {f : Lp ℝ 2 μ | f - T f ∈ K} := hc.closure_subset_iff.mpr ?_
    · exact hsub (Lp.simpleFunc.dense (E := ℝ) (μ := μ) (p := 2) (by norm_num) g)
    intro f hf
    let f₀ : Lp.simpleFunc ℝ 2 μ := ⟨f, hf⟩
    change f - Lp.compMeasurePreserving (τ z) (hτ z) f ∈ K
    apply hbounded
    let F := Lp.simpleFunc.toSimpleFunc f₀
    let t := insert (0 : ℝ) F.range
    refine ⟨t.sup' (Finset.insert_nonempty _ _) (fun x => ‖x‖), ?_⟩
    filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun f₀] with ω hω
    rw [← hω]
    exact Finset.le_sup' _ (Finset.mem_insert_of_mem (F.mem_range_self ω))
  have hz : Kᗮ = ⊥ := by
    refine le_antisymm ?_ bot_le
    intro v hv
    have hfix (z : Γ) : Lp.compMeasurePreserving (τ z) (hτ z) v = v := by
      let w := Lp.compMeasurePreserving (τ z) (hτ z) v
      have horth : ⟪v - w, v⟫_ℝ = 0 := hv _ (hfull z v)
      have hi : ⟪v, w⟫_ℝ = ‖v‖ ^ 2 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm v w] at horth
        linarith only [horth]
      have hnorm : ‖w‖ = ‖v‖ := Lp.norm_compMeasurePreserving v (hτ z)
      have hn : ‖v - w‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hnorm, hi]
        ring
      exact (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith only [hn]))).symm
    obtain ⟨c, hc⟩ := ae_const_of_invariant_real herg (Lp.stronglyMeasurable v).measurable fun z => by
      simpa only [hfix z] using (Lp.coeFn_compMeasurePreserving v (hτ z)).symm
    have hvc : v = (memLp_const c : MemLp (fun _ : Ω => c) 2 μ).toLp _ :=
      Lp.ext (hc.trans (MemLp.coeFn_toLp _).symm)
    have hself : ⟪v, v⟫_ℝ = 0 := hv v (hvc ▸ hconst c)
    simpa only [inner_self_eq_zero.mp hself] using (⊥ : Submodule ℝ (Lp ℝ 2 μ)).zero_mem
  rw [← hK.submodule_topologicalClosure_eq, ← Submodule.orthogonal_orthogonal_eq_closure,
    hz, Submodule.bot_orthogonal_eq_top]

end SpontaneousStochasticity.Ergodic
