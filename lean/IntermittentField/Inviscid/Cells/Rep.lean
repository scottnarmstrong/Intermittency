module

public import IntermittentField.Inviscid.Limit.Scale
import IntermittentField.Inviscid.Bridge.Continuity
import IntermittentField.Inviscid.Scaling.Average

/-!
# A continuous representative of the solution at every scale

At scale `0` the affine Dirichlet solution has a continuous representative on the closed cube with boundary values
`ℓ_ξ` (`ivbridge_continuous_solution`); at scale `m` use (e.inv.scaling) (`ivlim_sol_scale`): `3^m v(3^{-m} x)`. Extended
by `ℓ_ξ` outside `□_m` the representative is continuous on `ℝ^d`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 SpontaneousStochasticity
open scoped Pointwise

namespace IntermittentField

variable {d : ℕ} [NeZero d]

theorem ivcells_rep (hd : 2 ≤ d) (M : ABKModel d) (hγ : 0 < M.gamma ∧ M.gamma ≤ 1 / 32)
    {ω : ℤ → ShellField d} (hω : ω ∈ ivbridge_regEvent M)
    (hT : ∀ k : ℤ, Shell.dilate M.gamma k ω ∈ ivbridge_regEvent M) (m : ℤ) (ν : {v : ℝ // 0 < v})
    (ξ : Vec d) :
    ∃ v : Vec d → ℝ, Continuous v ∧ (∀ x ∉ cube (0 : Vec d) m, v x = vecDot ξ x) ∧
      v =ᵐ[volume.restrict (cube 0 m)] ivlim_sol m ξ ω ν := by
  classical
  obtain ⟨v0, hc, ha, hb⟩ := ivbridge_continuous_solution hd M hγ (hT m) (ivscale_viscosity M.gamma m ν) ξ
  have hr : (0 : ℝ) < (3 : ℝ) ^ (-m) := zpow_pos (by norm_num) _
  have h3 : (3 : ℝ) ^ m * (3 : ℝ) ^ (-m) = 1 := by
    rw [← zpow_add₀ (by norm_num : (3 : ℝ) ≠ 0), add_neg_cancel, zpow_zero]
  have hvd : Continuous fun x : Vec d ↦ vecDot ξ x := by unfold vecDot; fun_prop
  have hcl : (fun x : Vec d ↦ (3 : ℝ) ^ (-m) • x) '' closure (cube (0 : Vec d) m) =
      closure (cube (0 : Vec d) 0) := by
    rw [← ivlim_cube_smul m, closure_smul₀' hr.ne']
    rfl
  have hfr : ∀ x ∈ frontier (cube (0 : Vec d) m), (3 : ℝ) ^ (-m) • x ∈ frontier (cube (0 : Vec d) 0) := by
    intro x hx
    have := (Homeomorph.smulOfNeZero ((3 : ℝ) ^ (-m)) hr.ne').image_frontier (cube (0 : Vec d) m)
    rw [show (Homeomorph.smulOfNeZero ((3 : ℝ) ^ (-m)) hr.ne') '' cube (0 : Vec d) m = cube 0 0 from
      ivlim_cube_smul m] at this
    rw [← this]
    exact ⟨x, hx, rfl⟩
  have hv0 : ContinuousOn (fun x : Vec d ↦ (3 : ℝ) ^ m * v0 ((3 : ℝ) ^ (-m) • x))
      (closure (cube (0 : Vec d) m)) :=
    continuousOn_const.mul (hc.comp (continuous_const_smul _).continuousOn fun x hx ↦ hcl ▸ ⟨x, hx, rfl⟩)
  refine ⟨fun x ↦ if x ∈ cube (0 : Vec d) m then (3 : ℝ) ^ m * v0 ((3 : ℝ) ^ (-m) • x) else vecDot ξ x,
    ?_, fun x hx ↦ by simp [hx], ?_⟩
  · refine continuous_if (p := fun x ↦ x ∈ cube (0 : Vec d) m) (fun x hx ↦ ?_) hv0 hvd.continuousOn
    show (3 : ℝ) ^ m * v0 ((3 : ℝ) ^ (-m) • x) = vecDot ξ x
    rw [hb _ (hfr x hx), vecDot_smul_right, ← mul_assoc, h3, one_mul]
  · have hq := ivscale_quasiMeasurePreserving (d := d) hr (cube 0 m)
    rw [ivlim_cube_smul] at hq
    filter_upwards [hq.ae ha, ivlim_sol_scale M hγ.1 hω m ν ξ, ae_restrict_mem (cube_isDomain (0 : Vec d) m).1.measurableSet]
      with x h1 h2 h4
    simp only [h4, ite_true]
    rw [h2]
    exact congrArg ((3 : ℝ) ^ m * ·) h1

end IntermittentField
