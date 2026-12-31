module

public import IntermittentField.Inviscid.Bridge.Diffusivity
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Frozen.Defs.coeffField
public import SpontaneousStochasticity.CutoffRegularity.LiteralDepth
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Measurability.Cutoff
import AnomalousScaling.Prelim.Pullback.Response
import SpontaneousStochasticity.CutoffRegularity.LiteralMeasurable

/-! # The exponents and random variables of the positive-viscosity estimates -/

public section

open MeasureTheory AnomalousScaling Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open SpontaneousStochasticity.CutoffRegularity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} {γ cstar : ℝ}

/-- The Hölder exponent from (e.inv.parameters). -/
@[expose] noncomputable def ivpre_alpha (Creg γ : ℝ) : ℝ :=
  1 - Creg * Real.sqrt γ


/-- The exponent used for the uniform convergence rate. -/
@[expose] noncomputable def ivpre_kappa' (d : ℕ) (κ₁ : ℝ) : ℝ :=
  κ₁ / (2 * (2 * (d : ℝ) + 1))

/-- The SS square-root cap at the model exponent places `α` in the required interval. -/
theorem ivpre_alpha_mem_Ico {Creg : ℝ} (hC : 1 ≤ Creg) (hγ : 0 < γ)
    (hcap : Creg * Real.sqrt γ ≤ 1 / 4) :
    ivpre_alpha Creg γ ∈ Set.Ico (3 / 4 : ℝ) 1 := by
  have hp := mul_pos (zero_lt_one.trans_le hC) (Real.sqrt_pos.2 hγ)
  exact ⟨by unfold ivpre_alpha; linarith only [hcap],
    by unfold ivpre_alpha; linarith only [hp]⟩

/-- The affine energy factor `1 + 2 ℰ_{1/16}` in (e.inv.rv). -/
@[expose] noncomputable def ivpre_R [NeZero d] (M : ABKModel d) (ν : {v : ℝ // 0 < v})
    (ω : ℤ → ShellField d) : ℝ :=
  1 + 2 * homogErrorS (1 / 16) 1 0 0 (coeffField ν.1 0 ω).toFun
    (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)

/-- The affine energy factor is at least one. -/
theorem ivpre_one_le_R [NeZero d] (M : ABKModel d) (ν : {v : ℝ // 0 < v})
    (ω : ℤ → ShellField d) : 1 ≤ ivpre_R M ν ω :=
  le_add_of_nonneg_right (mul_nonneg (by norm_num) (homogErrorS_nonneg (by norm_num) ..))

/-- The affine energy factor is measurable in the shells. -/
theorem ivpre_measurable_R [NeZero d] (M : ABKModel d) (ν : {v : ℝ // 0 < v}) :
    Measurable (ivpre_R M ν) := by
  have hσ : 0 < sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0 := (Annealed.sigmaBar _ _).2
  refine measurable_const.add (measurable_const.mul (measurable_homogErrorS_of ν.2
    (one_mem _) 0 0 (fun ω i j ↦ (continuous_coeffField ν.1 0 ω).matrix_elem i j)
    (coeffField_add_swap ν.1 0) (fun _ _ _ y _ i j ↦ ?_) (fun ω ↦ ?_) (by norm_num) hσ))
  · exact (measurable_apply_entry y i j).comp (measurable_coeffField ν.1 0)
  · rw [compare_rotCube_one]
    exact coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1

/-- The common signed separation depth at exponent `α` in the unit cube. -/
@[expose] noncomputable def ivpre_X (M : ABKModel d) (hP : SpontaneousStochasticity.ShellLaw d γ cstar M.P)
    (ν : {v : ℝ // 0 < v}) (C1 α : ℝ) (kC : ℕ) : (ℤ → ShellField d) → ℕ :=
  literalCutoffDepth hP ν C1 α kC 0 0

/-- The common signed separation depth at exponent one half. -/
@[expose] noncomputable def ivpre_X' (M : ABKModel d) (hP : SpontaneousStochasticity.ShellLaw d γ cstar M.P)
    (ν : {v : ℝ // 0 < v}) (C1 : ℝ) (kC : ℕ) : (ℤ → ShellField d) → ℕ :=
  ivpre_X M hP ν C1 (1 / 2) kC

/-- The common signed separation depth is measurable. -/
theorem ivpre_measurable_X (M : ABKModel d) (hP : SpontaneousStochasticity.ShellLaw d γ cstar M.P)
    (ν : {v : ℝ // 0 < v}) (C1 α : ℝ) (kC : ℕ) : Measurable (ivpre_X M hP ν C1 α kC) :=
  measurable_literalCutoffDepth hP ν C1 α kC 0 0

/-- The depth at exponent one half is measurable. -/
theorem ivpre_measurable_X' (M : ABKModel d) (hP : SpontaneousStochasticity.ShellLaw d γ cstar M.P)
    (ν : {v : ℝ // 0 < v}) (C1 : ℝ) (kC : ℕ) : Measurable (ivpre_X' M hP ν C1 kC) :=
  ivpre_measurable_X M hP ν C1 (1 / 2) kC

end IntermittentField
