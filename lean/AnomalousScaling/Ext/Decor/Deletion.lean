module

public import AnomalousScaling.Prelim.Shared.ShellSigma
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AnomalousScaling.LocalStability.Meas.CondExp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! # Conditional cancellation of a deleted shell

AZ §13, Step 1 of the decoupling proof. A test that omits the current shell
has zero conditional pairing with that shell's martingale difference.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Decor

variable {d : ℕ}

/-- A test measurable without shell (k) is orthogonal to the martingale difference
at (k), even after conditioning on the previous shells. -/
theorem condExp_mul_shellDifference_eq_zero (M : ABKModel d) (k : ℤ)
    {f g : (ℤ → ShellField d) → ℝ} (hf : MemLp f 2 M.P.toMeasure)
    (hg : MemLp g 2 M.P.toMeasure) (hgm : StronglyMeasurable[shellsSigma d {k}ᶜ] g) :
    let μ := M.P.toMeasure
    let m₁ := shellsSigma d (Set.Iic (k - 1))
    let m₂ := shellsSigma d (Set.Iic k)
    μ[g * (μ[f | m₂] - μ[f | m₁]) | m₁] =ᵐ[μ] 0 := by
  intro μ m₁ m₂
  have h₁₂ : m₁ ≤ m₂ := biSup_mono fun j hj ↦
    Set.mem_Iic.2 ((Set.mem_Iic.1 hj).trans (sub_le_self _ (by decide)))
  have h₂ : m₂ ≤ MeasurableSpace.pi := shellsSigma_le_pi _
  have hc : shellsSigma d {k}ᶜ ≤ m₁ ⊔ shellsSigma d (Set.Ioi k) := by
    refine iSup₂_le fun j hj ↦ ?_
    rcases lt_or_gt_of_ne (show j ≠ k from hj) with h | h
    · exact le_sup_of_le_left (comap_le_shellsSigma (Set.mem_Iic.2 (by omega)))
    · exact le_sup_of_le_right (comap_le_shellsSigma (Set.mem_Ioi.2 h))
  have hg1 : Integrable g μ := hg.integrable (by norm_num)
  have hgcond : μ[g | m₂] =ᵐ[μ] μ[g | m₁] :=
    AnomalousScaling.LocalStability.condExp_ae_eq_condExp_of_indep_sup
      (mΩ := MeasurableSpace.pi) (𝒞 := shellsSigma d (Set.Ioi k)) h₁₂ h₂
      (shellsSigma_le_pi _) (indep_shellsSigma M (Set.Iic_disjoint_Ioi le_rfl).symm)
      (hgm.mono hc) hg1
  let D := μ[f | m₂] - μ[f | m₁]
  have hD : MemLp D 2 μ := (hf.condExp (by norm_num)).sub (hf.condExp (by norm_num))
  have hDm : StronglyMeasurable[m₂] D :=
    stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono h₁₂)
  have hDcond : μ[D | m₁] =ᵐ[μ] 0 := by
    refine (condExp_sub integrable_condExp integrable_condExp m₁).trans ?_
    filter_upwards [condExp_condExp_of_le (f := f) (μ := μ) h₁₂ h₂] with ω hω
    rw [Pi.sub_apply, hω, condExp_of_stronglyMeasurable (h₁₂.trans h₂)
      stronglyMeasurable_condExp integrable_condExp, sub_self, Pi.zero_apply]
  have hstep : μ[g * D | m₂] =ᵐ[μ] μ[g | m₁] * D :=
    (condExp_mul_of_stronglyMeasurable_right hDm (hg.integrable_mul hD) hg1).trans
      (hgcond.mul Filter.EventuallyEq.rfl)
  calc
    μ[g * D | m₁] =ᵐ[μ] μ[μ[g * D | m₂] | m₁] := (condExp_condExp_of_le h₁₂ h₂).symm
    _ =ᵐ[μ] μ[μ[g | m₁] * D | m₁] := condExp_congr_ae hstep
    _ =ᵐ[μ] μ[g | m₁] * μ[D | m₁] :=
      condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp
        ((hg.condExp (by norm_num)).integrable_mul hD) (hD.integrable (by norm_num))
    _ =ᵐ[μ] 0 := by
      filter_upwards [hDcond] with ω hω
      rw [Pi.mul_apply, hω, Pi.zero_apply, mul_zero]

end AnomalousScaling.Decor
