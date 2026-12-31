module

public import AnomalousScaling.LocalStability.Defs.Quantities
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Root.Defs.Shell
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.LocalStability.Modified34.Moments
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The fresh shell sum on the child

Measurability and the second moment of `𝖥` in AZ
`sections/12-local-stability.tex:359–363`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.LocalStability

/-- Only the fresh shells enter the far-adjoint shell sum. Its second moment is uniformly
bounded, by the upper-band term of the modified-field shell estimate. -/
theorem exists_loc_far_shellSum_moment (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (γ : ℝ) (M : ABKModel d), M.gamma = γ →
      ∀ (z : Vec d) (L m : ℤ),
      let F := fun ω : ℤ → ShellField d ↦ shellSum γ
        (fun k ↦ (Root.shellSize γ k (cube z L) (ω k)).toReal) L m
      Measurable[sigmaIoc M L m] F ∧ Measurable F ∧
        (∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂M.P.toMeasure) ≤ ENNReal.ofReal C := by
  obtain ⟨K, hK, hmom⟩ := exists_eLpNorm_locModifiedShells_le d
  refine ⟨K ^ 2, sq_nonneg _, ?_⟩
  intro γ M hγ z L m F
  subst γ
  have hm : Measurable F := Finset.measurable_sum _ fun k _ ↦
    (((Root.measurable_shellSize M.gamma k (cube z L)).comp
      (measurable_pi_apply k)).ennreal_toReal).const_mul _
  refine ⟨Finset.measurable_sum _ (fun k hk ↦
    (((Root.measurable_shellSize M.gamma k (cube z L)).comp
      (Block.blk_measurable_shell M (S := Set.Ioc L m) (Finset.mem_Ioc.1 hk))).ennreal_toReal).const_mul _),
    hm, ?_⟩
  have hF (ω : ℤ → ShellField d) : 0 ≤ F ω :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg
  have hle (ω : ℤ → ShellField d) : ‖F ω‖ₑ ≤ locModifiedShells M.gamma z L m ω := by
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hF ω)]
    change ENNReal.ofReal (∑ k ∈ Finset.Ioc L m,
      (3 : ℝ) ^ (-(1 - M.gamma) * ((k : ℝ) - L)) *
        (Root.shellSize M.gamma k (cube z L) (ω k)).toReal) ≤ _
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      mul_nonneg (Real.rpow_nonneg zero_le_three _) ENNReal.toReal_nonneg]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (le_add_of_nonneg_left zero_le)
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_three _)]
    exact mul_le_mul_right ENNReal.ofReal_toReal_le _
  have h2 : eLpNorm F 2 M.P.toMeasure ≤ ENNReal.ofReal K :=
    (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num : (2 : ℝ≥0∞) ≤ 4)).trans
      ((eLpNorm_mono_enorm hm.aestronglyMeasurable hle).trans (hmom M z L m))
  have hs : (∫⁻ ω, ENNReal.ofReal (F ω ^ 2) ∂M.P.toMeasure) = eLpNorm F 2 M.P.toMeasure ^ 2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hm.aestronglyMeasurable,
      ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
    refine lintegral_congr fun ω ↦ ?_
    rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hF ω), ENNReal.ofReal_pow (hF ω)]
  rw [hs, ENNReal.ofReal_pow hK]
  exact pow_le_pow_left' h2 2

end AnomalousScaling.LocalStability
