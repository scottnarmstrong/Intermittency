module

public import AnomalousScaling.Prelim.CountGeo.ShellFields
import Algsuperdiff.Section3.Provider.BadEvents.IncrementBridge
import Algsuperdiff.Section3.Provider.Stream.IncrementGauge

/-!
# The size of `K = ∑ j_k` from sup bounds on the shells

AZ, proof of Lemma `l.pre.count`, Step 2 (`sections/05-preliminaries.tex:259-261`): sup bounds `b₁ k`,
`b₂ k` on `∇j_k`, `∇²j_k` over the cube `y + □_{l'}` give
`‖K‖_{(l')} ≤ σ^{-1}(3^{l'} ∑ b₁ + 3^{2l'} ∑ b₂)` for `K = ∑_{k=l'-1}^m j_k`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.BadEvents
  (frozen_matrixDerivativeNorm_eq frozen_matrixSecondDerivativeNorm_eq)
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

variable {d : ℕ}

/-- `‖K‖_{(l')} ≤ σ^{-1}(3^{l'} ∑ b₁ + 3^{2l'} ∑ b₂)` for `K = ∑_{k=l'-1}^m j_k`, from sup bounds `b₁`,
`b₂` on `∇j_k`, `∇²j_k` over the cube. -/
theorem skewSize_countK_le {σ : ℝ} (hσ : 0 < σ) (ω : ℤ → ShellField d) {y : Vec d} {l' m : ℤ}
    {b₁ b₂ : ℤ → ℝ} (hb₁ : ∀ k, 0 ≤ b₁ k) (hb₂ : ∀ k, 0 ≤ b₂ k)
    (h₁ : ∀ k ∈ Finset.Ioc (l' - 2) m, ∀ z ∈ cube y l',
      ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) z) ≤ b₁ k)
    (h₂ : ∀ k ∈ Finset.Ioc (l' - 2) m, ∀ z ∈ cube y l',
      ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) z) ≤ b₂ k) :
    skewSize σ l' (cube y l') (countK ω l' m) ≤ ENNReal.ofReal
      (σ⁻¹ * ((3 : ℝ) ^ l' * ∑ k ∈ Finset.Ioc (l' - 2) m, b₁ k +
        (3 : ℝ) ^ (2 * l') * ∑ k ∈ Finset.Ioc (l' - 2) m, b₂ k)) := by
  set F := Finset.Ioc (l' - 2) m with hF
  have hD : ∀ z : Vec d, HasFDerivAt (countK ω l' m)
      (∑ k ∈ F, ShellField.deriv (ω k) z) z := fun z ↦
    HasFDerivAt.fun_sum fun k _ ↦ (ω k).hasFDerivAt z
  have hD2 : ∀ z : Vec d, HasFDerivAt (fderiv ℝ (countK ω l' m))
      (∑ k ∈ F, ShellField.secondDeriv (ω k) z) z := fun z ↦ by
    rw [show fderiv ℝ (countK ω l' m) = fun z ↦ ∑ k ∈ F, ShellField.deriv (ω k) z from
      funext fun z ↦ (hD z).fderiv]
    exact HasFDerivAt.fun_sum fun k _ ↦ (ω k).deriv_hasFDerivAt z
  have hQm : MeasurableSet (cube y l') := by
    rw [show cube y l' = Metric.ball y ((3 : ℝ) ^ l' / 2) from Set.ext fun z ↦ by
      rw [Metric.mem_ball, dist_eq_norm, mem_cube_iff_norm_sub_lt]]
    exact measurableSet_ball
  have hess1 : essSup (fun z ↦ ENNReal.ofReal (Algsuperdiff.Frozen.Section24.matrixDerivativeNorm
      (fderiv ℝ (countK ω l' m) z))) (volume.restrict (cube y l')) ≤
        ENNReal.ofReal (∑ k ∈ F, b₁ k) := by
    refine essSup_le_of_ae_le _ ((ae_restrict_mem hQm).mono
      fun z hz ↦ ENNReal.ofReal_le_ofReal ?_)
    rw [(hD z).fderiv, frozen_matrixDerivativeNorm_eq]
    exact (Finset.le_sum_of_subadditive ShellField.matrixDerivativeNorm
      Provider.Stream.matrixDerivativeNorm_zero_le
      ShellField.matrixDerivativeNorm_add_le _ _).trans
      (Finset.sum_le_sum fun k hk ↦ h₁ k hk z hz)
  have hess2 : essSup (fun z ↦ ENNReal.ofReal
      (Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm
        (fderiv ℝ (fderiv ℝ (countK ω l' m)) z))) (volume.restrict (cube y l')) ≤
        ENNReal.ofReal (∑ k ∈ F, b₂ k) := by
    refine essSup_le_of_ae_le _ ((ae_restrict_mem hQm).mono
      fun z hz ↦ ENNReal.ofReal_le_ofReal ?_)
    rw [(hD2 z).fderiv, frozen_matrixSecondDerivativeNorm_eq]
    exact (Finset.le_sum_of_subadditive ShellField.matrixSecondDerivativeNorm
      Provider.Stream.matrixSecondDerivativeNorm_zero_le
      ShellField.matrixSecondDerivativeNorm_add_le _ _).trans
      (Finset.sum_le_sum fun k hk ↦ h₂ k hk z hz)
  have hα0 : 0 ≤ ∑ k ∈ F, b₁ k := Finset.sum_nonneg fun k _ ↦ hb₁ k
  have hβ0 : 0 ≤ ∑ k ∈ F, b₂ k := Finset.sum_nonneg fun k _ ↦ hb₂ k
  have h3l : (0 : ℝ) ≤ (3 : ℝ) ^ l' := zpow_nonneg (by norm_num) _
  have h3l2 : (0 : ℝ) ≤ (3 : ℝ) ^ (2 * l') := zpow_nonneg (by norm_num) _
  rw [skewSize, ENNReal.ofReal_mul (inv_nonneg.2 hσ.le),
    ENNReal.ofReal_add (mul_nonneg h3l hα0) (mul_nonneg h3l2 hβ0), ENNReal.ofReal_mul h3l,
    ENNReal.ofReal_mul h3l2]
  gcongr

end AnomalousScaling
