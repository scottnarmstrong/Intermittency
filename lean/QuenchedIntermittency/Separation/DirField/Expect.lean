module

public import QuenchedIntermittency.Separation.DirField.Field
import QuenchedIntermittency.Separation.Direction.Continuity
import QuenchedIntermittency.Separation.Direction.Moments
import AnomalousScaling.Fresh.Cov.CubeMoments
import AnomalousScaling.Prelim.CountGeo.Paths

/-! # Expectations against `X_{r₀}/‖X_{r₀}‖` are the solution map of the field (`08-separation.tex:46-50`)

For the covariance field `f(x) = E[g_0(x) X_{r₀}]/‖X_{r₀}‖` of `Field.lean`, `qidir_expect` gives, at every
point `y` of every cube `□_l`, `E[Ψ^g_{□_l}(y)_{im} X_{r₀}]/‖X_{r₀}‖ = Ψ^f_{□_l}(y)_{im}`, with the
expectation under the law of the whole shell sequence. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Section3 AnomalousScaling AnomalousScaling.Fresh

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

/-- **`∇w[ξ] = E[Ψ_{□_L} ξ X]/‖X‖`** (`08-separation.tex:50`): for the field `f` of `X_{r₀}/‖X_{r₀}‖`,
`E[Ψ^g_{□_l}(y)_{im} · ‖X_{r₀}‖⁻¹ X_{r₀}(g_0)] = Ψ^f_{□_l}(y)_{im}` for every `y ∈ □_l`. -/
theorem qidirB_expect_field (Mg : ABKModel d) {γ c : ℝ} (hM : IsShellModel Mg γ c) (r₀ : ℤ)
    (f : ShellField d)
    (hf : ∀ x i m, f x i m = ∫ j, j x i m * ((qidirB_norm Mg r₀)⁻¹ * qidirB_X (d := d) r₀ j)
      ∂(ShellField.zeroShellLaw Mg.P).toMeasure) (l : ℤ) (i m : Fin d) :
    ∀ y ∈ cube (0 : Vec d) l,
      (∫ ω : ℤ → ShellField d, oneShellMatrix (cube_isDomain (0 : Vec d) l) (ω 0) y i m *
        ((qidirB_norm Mg r₀)⁻¹ * qidirB_X (d := d) r₀ (ω 0)) ∂Mg.P.toMeasure) =
        oneShellMatrix (cube_isDomain (0 : Vec d) l) f y i m := by
  obtain ⟨B1, -, hB1b⟩ := qidir_exists_psi_sq.{0} d
  have hU := cube_isDomain (0 : Vec d) r₀
  have h0U : (0 : Vec d) ∈ cube (0 : Vec d) r₀ := by
    rw [mem_cube_iff_norm_sub_lt, sub_zero, norm_zero]
    positivity
  have hXm : Measurable (qidirB_X (d := d) r₀) := measurable_oneShellMatrix hU h0U 0 0
  have hmp : MeasurePreserving (fun ω : ℤ → ShellField d ↦ ω 0) Mg.P.toMeasure
      (ShellField.zeroShellLaw Mg.P).toMeasure := ⟨measurable_pi_apply 0, rfl⟩
  have hZm : Measurable fun ω : ℤ → ShellField d ↦
      (qidirB_norm Mg r₀)⁻¹ * qidirB_X (d := d) r₀ (ω 0) :=
    (hXm.comp (measurable_pi_apply 0)).const_mul _
  have hZ : MemLp (fun ω : ℤ → ShellField d ↦ (qidirB_norm Mg r₀)⁻¹ * qidirB_X (d := d) r₀ (ω 0)) 2
      Mg.P.toMeasure :=
    (hB1b Mg γ c hM (g := fun ω ↦ ω) measurable_id (by simp) r₀ 0 h0U 0 0).1.const_mul _
  refine qidir_expect Mg γ c hM (g := fun ω ↦ ω) measurable_id (by simp) l hZm hZ f
    (fun x k m ↦ ?_) i m
  rw [hf, ← hmp.map_eq, integral_map hmp.aemeasurable]
  exact ((ShellField.measurable_eval_entry x k m).mul (hXm.const_mul _)).aestronglyMeasurable

end QuenchedIntermittency.Separation
