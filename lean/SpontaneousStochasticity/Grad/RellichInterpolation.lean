module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Interpolation for the compact Sobolev embedding

At the arithmetic midpoint of (2) and (s), split the corresponding
moment into powers (1) and (s/2) and apply Cauchy–Schwarz.
-/

public section

namespace SpontaneousStochasticity.Grad

open MeasureTheory
open scoped ENNReal

theorem rellich_midpoint_interpolation {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : AEStronglyMeasurable f μ) {s : ℝ} (hs : 2 < s) :
    eLpNorm f (ENNReal.ofReal (1 + s / 2)) μ ^ (1 + s / 2) ≤
      eLpNorm f 2 μ * eLpNorm f (ENNReal.ofReal s) μ ^ (s / 2) := by
  let g (x : X) := ‖f x‖
  let h (x : X) := ‖f x‖ ^ (s / 2)
  have hspos : 0 < s / 2 := by linarith
  have hg : AEStronglyMeasurable g μ := hf.norm
  have hh : AEStronglyMeasurable h μ :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ s / 2)).comp_aestronglyMeasurable hg
  have he : g • h = fun x => ‖f x‖ ^ (1 + s / 2) := by
    funext x
    change ‖f x‖ * ‖f x‖ ^ (s / 2) = _
    rw [Real.rpow_add_of_nonneg (norm_nonneg _) zero_le_one hspos.le, Real.rpow_one]
  let : ENNReal.HolderTriple 2 2 1 := inferInstance
  have hholder := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hg hh
  rw [he, eLpNorm_norm_rpow f hf (show 0 < 1 + s / 2 by linarith), one_mul] at hholder
  have hexp : (2 : ℝ≥0∞) * ENNReal.ofReal (s / 2) = ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  simpa only [g, h, eLpNorm_norm _ hf, eLpNorm_norm_rpow f hf hspos, hexp] using hholder

end SpontaneousStochasticity.Grad
