module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.unitShell
import Mathlib.Probability.Independence.Basic

/-! # The law of the unit shells

`sections/01-statements.tex:408-410` ("the unit shells `J^{[k]}` are independent and have the law of
`j₀`"). The unit shell `unitShell γ m k ω` is packaged as the shell field `srlawShell γ m k ω`; it
is the triadic rescaling of `ω (m - k)`. Marginal scaling gives it the law of the zero shell
(`srlaw_map`), and the independence of the shells gives that two of them have the product law
(`srlaw_indep`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The unit shell `J^{[k]} = 3^{−γ(m−k)} j_{m−k}(3^{m−k} ·)` as a shell field. -/
@[expose] def srlawShell (γ : ℝ) (m : ℤ) (k : ℕ) (ω : ℤ → ShellField d) : ShellField d :=
  ShellField.triadicScale γ (k - m) (ω (m - k))

/-- The values of `srlawShell` are `unitShell`. -/
theorem srlawShell_apply (γ : ℝ) (m : ℤ) (k : ℕ) (ω : ℤ → ShellField d) (x : Vec d) :
    srlawShell γ m k ω x = unitShell γ m k ω x := by
  rw [srlawShell, ShellField.triadicScale_apply, unitShell, ← zpow_neg, neg_sub]
  change (3 : ℝ) ^ (γ * (((k : ℤ) - m : ℤ) : ℝ)) • _ = _
  congr 2
  push_cast
  ring

/-- `srlawShell γ m k` is a measurable function of the shell sequence. -/
theorem measurable_srlawShell (γ : ℝ) (m : ℤ) (k : ℕ) :
    Measurable (srlawShell (d := d) γ m k) :=
  (ShellField.measurable_triadicScale γ (k - m)).comp (measurable_pi_apply (m - k))

/-- Under a shell model whose zero shell has law `μ₀`, every unit shell has law `μ₀`
(marginal scaling). -/
theorem srlaw_map (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (μ₀ : Measure (ShellField d)) (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (m : ℤ)
    (k : ℕ) : M.P.toMeasure.map (srlawShell γ m k) = μ₀ := by
  have h : M.P.toMeasure.map (fun ω ↦ ω (m - k)) =
      μ₀.map (ShellField.triadicScale γ (m - k)) := by
    rw [← hlaw, ← hM.1]
    have h := congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling (m - k))
    rw [ProbabilityMeasure.toMeasure_map] at h
    exact h
  have hid : ShellField.triadicScale γ (k - m) ∘ ShellField.triadicScale γ (m - k) =
      (id : ShellField d → ShellField d) := by
    funext j
    refine ShellField.ext fun x ↦ ?_
    rw [Function.comp_apply, ShellField.triadicScale_apply, ShellField.triadicScale_apply,
      id, smul_smul, smul_smul]
    change ((3 : ℝ) ^ (γ * (((k : ℤ) - m : ℤ) : ℝ)) *
      (3 : ℝ) ^ (γ * ((m - (k : ℤ) : ℤ) : ℝ))) • _ = _
    rw [← Real.rpow_add three_pos, ← mul_inv, ← zpow_add₀ (three_ne_zero' ℝ),
      sub_add_sub_cancel, sub_self, zpow_zero, inv_one, one_smul, ← mul_add, ← Int.cast_add,
      sub_add_sub_cancel, sub_self, Int.cast_zero, mul_zero, Real.rpow_zero, one_smul]
  change M.P.toMeasure.map
    (ShellField.triadicScale γ (k - m) ∘ fun ω : ℤ → ShellField d ↦ ω (m - k)) = μ₀
  rw [← Measure.map_map (ShellField.measurable_triadicScale _ _)
    (ShellField.measurable_shellCoordinate _), h,
    Measure.map_map (ShellField.measurable_triadicScale _ _)
      (ShellField.measurable_triadicScale _ _), hid, Measure.map_id]

/-- **The unit shells are independent with the law of `j₀`** (`01-statements.tex:408-410`): two unit
shells of distinct indices have the product law `μ₀ ⊗ μ₀`, under every shell model with law `μ₀`. -/
theorem srlaw_indep (M : ABKModel d) {γ cstar : ℝ} (hM : IsShellModel M γ cstar)
    (μ₀ : Measure (ShellField d)) (hlaw : M.P.toMeasure.map (fun ω ↦ ω 0) = μ₀) (m : ℤ)
    {k₀ k₁ : ℕ} (hk : k₀ ≠ k₁) :
    M.P.toMeasure.map (fun ω ↦ (srlawShell γ m k₀ ω, srlawShell γ m k₁ ω)) = μ₀.prod μ₀ := by
  have hi : IndepFun (srlawShell (d := d) γ m k₀) (srlawShell γ m k₁) M.P.toMeasure :=
    (M.shellPrefix.independent.indepFun (show m - (k₀ : ℤ) ≠ m - k₁ by omega)).comp
      (ShellField.measurable_triadicScale γ (k₀ - m))
      (ShellField.measurable_triadicScale γ (k₁ - m))
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_srlawShell γ m k₀).aemeasurable
    (measurable_srlawShell γ m k₁).aemeasurable).1 hi, srlaw_map M hM μ₀ hlaw,
    srlaw_map M hM μ₀ hlaw]

end

end IntermittentField
