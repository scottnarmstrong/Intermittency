module

public import AnomalousScaling.Root.Defs.Expansion
public import AnomalousScaling.Root.ExpB.CubeFamilies
import AnomalousScaling.Root.ExpB.Far
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # The outside-measurable square root of the far maximum (07:323, 346) -/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Root

/-- The maximum over a finite set of far cubes is outside-measurable. -/
theorem measurable_root_farMaximum {d : ℕ} [NeZero d] (M : ABKModel d) (V : Window d)
    (l m L : ℤ) (S : Finset (Vec d))
    (hfar : ∀ x ∈ S, ¬ V.IsNear (rotCube (V.rot : Mat d) x m)) :
    Measurable[outsideSigma M V]
      fun ω ↦ ⨆ x : S, rootInverseEllipticity M (V.rot : Mat d) x l m L ω := by
  refine Measurable.iSup fun x ↦ ?_
  have hdisj : Disjoint (rotCube (V.rot : Mat d) (x : Vec d) m) (V.nbhd (rho2 d)) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp (hfar x x.property))
  exact ENNReal.measurable_ofReal.comp
    ((measurable_lowerEllipticity_outsideSigma M M.nu_pos V L V.rot.2 x m hdisj
      (1 / 8) (.finite 2)).inv.const_mul (Annealed.sigmaBar M l : ℝ))

/-- The square-root cost measured with the completed law is bounded by the
square root of the original moment of the far maximum. -/
theorem root_eLpNorm_farSqrt_le {d : ℕ} (M : ABKModel d) (V : Window d)
    {F : (ℤ → ShellField d) → ℝ≥0∞} (hF : Measurable[outsideSigma M V] F)
    (q : ℝ) :
    eLpNorm (fun ω ↦ F ω ^ (1 / 2 : ℝ)) (ENNReal.ofReal q) (completedLaw M) ≤
      eLpNorm F (ENNReal.ofReal q) M.P.toMeasure ^ (1 / 2 : ℝ) := by
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hm := hF.mono (outsideSigma_le_completedSigma M V) le_rfl
  have hae : AEMeasurable F M.P.toMeasure :=
    (show NullMeasurable F M.P.toMeasure from hm).aemeasurable
  let : MeasurableSpace (ℤ → ShellField d) := completedSigma M
  have hpow := eLpNorm_enorm_rpow (μ := completedLaw M) (p := ENNReal.ofReal q)
    F hm.aestronglyMeasurable hh
  simp only [enorm_eq_self] at hpow
  rw [hpow, eLpNorm_completedLaw M hae]
  refine ENNReal.rpow_le_rpow (eLpNorm_le_eLpNorm_of_exponent_le ?_) hh.le
  exact mul_le_of_le_one_right' (by norm_num)

end AnomalousScaling.Root
