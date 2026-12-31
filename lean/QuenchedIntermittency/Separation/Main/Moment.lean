module

public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Genealogy.Descent.Average
import LagrangianIntermittency.PathMoments.Quenched.Lyapunov
import QuenchedIntermittency.Common.Rates.PowerMean

/-! # Power means for the positive-viscosity structure function

Apply Jensen first to the cells and then to the shell probability measure
to compare the moments in Theorem 3.10(c).
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Separation

/-- The order-`r` moment dominates the order-`p` moment raised to `r / p`. -/
theorem qisep_structureFn_rpow_le {d : ℕ} (M : ABKModel d) (e' : Vec d)
    {p r : ℝ} (hp : 0 < p) (hpr : p ≤ r) {m n : ℤ} (hm : n + 2 ≤ m) :
    structureFn M e' p m n hm ^ (r / p) ≤ structureFn M e' r m n hm := by
  have := neZero_of_model M
  let S := cellIndex d n (m - 2)
  let f (y : S) (ω : ℤ → ShellField d) := vecNorm (matVecMul (matTranspose
    (cellMatrix M.nu_pos hm (z := 0) (z' := y) (by simp [S]) ω)) e')
  let avg (q : ℝ) (ω : ℤ → ShellField d) := cellAvg S fun y ↦ f y ω ^ q
  have hr := hp.trans_le hpr
  have hs : 0 < p / r := div_pos hp hr
  have hs₁ : p / r ≤ 1 := (div_le_one hr).2 hpr
  have hnn (q : ℝ) (ω : ℤ → ShellField d) : 0 ≤ avg q ω :=
    div_nonneg (finsum_nonneg fun _ ↦ Real.rpow_nonneg (vecNorm_nonneg _) _) (Nat.cast_nonneg _)
  have he (y : S) : AEMeasurable (f y) M.P.toMeasure := by
    have hy : (y : Fin d → ℤ) - 0 ∈ cellIndex d n (m - 2) := by simpa only [sub_zero] using y.property
    have hQ := gndesc_cell_subset hm hy
    rw [TwoLevel.latticePt_zero] at hQ
    have hB (ω : ℤ → ShellField d) := cubeMatrix_eq_cellMatrix M.nu_pos hm hy ω
    simp only [TwoLevel.latticePt_zero] at hB
    simp only [f, ← hB]
    exact (gndesc_continuous_vecNorm_transpose e').measurable.comp_aemeasurable
      (gndesc_aemeasurable_cubeMatrix M m 0 hQ.1 hQ.2)
  have ha : AEMeasurable (fun ω ↦ ENNReal.ofReal (avg r ω)) M.P.toMeasure :=
    (gndesc_aemeasurable_cellAvg (finite_cellIndex d n (m - 2))
      (fun y ↦ (he y).pow_const r)).ennreal_ofReal
  have hle (ω : ℤ → ShellField d) : ENNReal.ofReal (avg p ω) ≤
      ENNReal.ofReal (avg r ω) ^ (p / r) := by
    have h := Common.qicommon_cellAvg_rpow_le S (fun y ↦ f y ω)
      (fun _ ↦ vecNorm_nonneg _) hp hpr
    rw [ENNReal.ofReal_rpow_of_nonneg (hnn r ω) hs.le]
    apply ENNReal.ofReal_le_ofReal
    have h' := Real.rpow_le_rpow (Real.rpow_nonneg (hnn p ω) _) h hs.le
    rw [← Real.rpow_mul (hnn p ω), div_mul_div_cancel₀ hp.ne', div_self hr.ne', Real.rpow_one] at h'
    exact h'
  have h := (lintegral_mono hle).trans (LagrangianIntermittency.PathMoments.ljquen_lintegral_rpow_le
    M.P.toMeasure ha hs hs₁)
  change structureFn M e' p m n hm ≤ structureFn M e' r m n hm ^ (p / r) at h
  have h' := ENNReal.rpow_le_rpow h (div_nonneg hr.le hp.le)
  rw [← ENNReal.rpow_mul, div_mul_div_cancel₀ hr.ne', div_self hp.ne', ENNReal.rpow_one] at h'
  exact h'

end QuenchedIntermittency.Separation
