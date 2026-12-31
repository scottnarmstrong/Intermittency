module

public import AnomalousScaling.Frozen.Defs.resampledSlope
public import AnomalousScaling.TwoLevel.Defs.Solutions
import AnomalousScaling.Model.BlockLinear.AffineSlope

/-!
# The slope of the response difference

AZ 13:360 reads the difference of the two coarse slopes from the
difference of the parent-minus-child functions on the grandchild.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.TwoLevel
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

/-- The slope readout in AZ 13:360, in terms of any representative of the
difference on the grandchild. -/
theorem oneShell_resampled_coarseSlope_apply {d : ℕ} (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (k : ℤ)
    (ω : ℤ → ShellField d) (J : ShellField d) (e : Vec d) {w : Vec d → ℝ}
    (hw : MemLp w 2 (volume.restrict (cube (latticePt n i.1.2) L')))
    (h : w =ᵐ[volume.restrict (cube (latticePt n i.1.2) L')]
      fun x ↦ twoW M hs i ω e x - twoW M hs i (Function.update ω k J) e x) :
    matVecMul (coarseSlope M hs i ω - resampledSlope M hs i k ω J) e =
      affineSlope (cube (latticePt n i.1.2) L') (cube_isDomain _ L') (hw.toLp w) := by
  let ω' := Function.update ω k J
  let U := cube (latticePt n i.1.2) L'
  let P := coarseCorrection M hs i ω e
  let P' := coarseCorrection M hs i ω' e
  change matVecMul (coarseSlope M hs i ω - coarseSlope M hs i ω') e =
    affineSlope U (cube_isDomain _ L') (hw.toLp w)
  rw [show matVecMul (coarseSlope M hs i ω - coarseSlope M hs i ω') e =
      matVecMul (coarseSlope M hs i ω) e - matVecMul (coarseSlope M hs i ω') e from
    Matrix.sub_mulVec _ _ _,
    (eq_coarseSlope_iff M hs i ω _).1 rfl e, (eq_coarseSlope_iff M hs i ω' _).1 rfl e]
  have hlin := AnomalousScaling.Model.affineSlope_smul_add (cube_isDomain (latticePt n i.1.2) L') (-1) P' P
  rw [neg_one_smul, neg_one_smul, neg_add_eq_sub, neg_add_eq_sub] at hlin
  rw [← hlin]
  refine congrArg _ (Lp.ext ?_)
  filter_upwards [Lp.coeFn_sub P P', hw.coeFn_toLp, h, coarseCorrection_ae_eq_twoW M hs i ω e,
    coarseCorrection_ae_eq_twoW M hs i ω' e] with x hp hwp h₁ h₂ h₃
  rw [hp, Pi.sub_apply, hwp, h₁, h₂, h₃]

end AnomalousScaling.FirstOrder
