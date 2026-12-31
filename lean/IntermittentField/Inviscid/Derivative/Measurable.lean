module

public import IntermittentField.Inviscid.Derivative.HasDeriv
import IntermittentField.Inviscid.Bridge.Measurability

/-! # Joint measurability of `u^t - ℓ_e` and `u̇^t` in `(t, ω)` (07:73)

`ivbridge_measurable_solution` gives joint measurability of the profile; `u̇^t` is the limit of its
difference quotients along `t + 1/(n+1)`, hence jointly measurable as well. -/

public section

open MeasureTheory AnomalousScaling Homogenization DivergenceFormProcess.Form Filter
open scoped Topology
open Algsuperdiff.Frozen.Assumptions

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- `(t, ω) ↦ u^t - ℓ_e ∈ H¹₀(D)` is jointly measurable on `(0, ∞) × shells`. -/
theorem ivderiv_measurable_w (e : Vec d) :
    StronglyMeasurable fun p : {v : ℝ // 0 < v} × (ℤ → ShellField d) ↦ ivderiv_w e p.2 p.1.1 := by
  simpa only [ivderiv_w_eq] using ivbridge_measurable_solution (d := d) 0 e

/-- `(t, ω) ↦ u̇^t ∈ H¹₀(D)` is jointly measurable on `(0, ∞) × shells` (07:73). -/
theorem ivderiv_measurable (e : Vec d) :
    StronglyMeasurable fun p : {v : ℝ // 0 < v} × (ℤ → ShellField d) ↦ ivderiv_dot e p.2 p.1.1 := by
  let W := ivderiv_measurable_w (d := d) e
  let sh (n : ℕ) (p : {v : ℝ // 0 < v} × (ℤ → ShellField d)) :
      {v : ℝ // 0 < v} × (ℤ → ShellField d) :=
    (⟨p.1.1 + ((n : ℝ) + 1)⁻¹, add_pos p.1.2 (by positivity)⟩, p.2)
  have hsh (n : ℕ) : Measurable (sh n) :=
    (Measurable.subtype_mk (measurable_subtype_coe.comp measurable_fst |>.add_const _)).prodMk
      measurable_snd
  refine stronglyMeasurable_of_tendsto atTop (f := fun (n : ℕ) p ↦
    ((n : ℝ) + 1) • (ivderiv_w e (sh n p).2 (sh n p).1.1 - ivderiv_w e p.2 p.1.1))
    (fun n ↦ by exact ((W.comp_measurable (hsh n)).sub W).const_smul ((n : ℝ) + 1)) ?_
  refine tendsto_pi_nhds.2 fun p ↦ ?_
  have h := (ivderiv_hasDerivAt e p.2 p.1.2).tendsto_slope_zero_right
  have hn : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ),
      Eventually.of_forall fun n ↦ by simp only [Set.mem_Ioi]; positivity⟩
  simpa [sh, Function.comp_def, inv_inv] using h.comp hn

end IntermittentField
