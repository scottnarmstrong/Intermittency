module

public import IntermittentField.Inviscid.Limit.Linear
public import QuenchedIntermittency.Flat.Analytic.Main.Removal
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Prelim.Measurability.Cutoff
import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import QuenchedIntermittency.Frozen.Defs.Flat_qiflatD_affineError

/-! # The affine correction at the removed-shell cutoff

The last term in (e.flat.Z) uses the (L^2(D)) norms of the zero-trace
corrections to the coordinate Dirichlet data. These are measurable on shell space.
-/

public noncomputable section

open MeasureTheory Homogenization AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions DivergenceFormProcess.Form
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

/-- The error is the essential (L^2(D)) norm of the canonical solution minus the coordinate. -/
theorem qiflatD_affineError_eq (ν : {v : ℝ // 0 < v}) (L : ℕ) (ω : ℤ → ShellField d) (i : Fin d) :
    qiflatD_affineError ν L ω i =
      eLpNorm (fun x ↦ TwoLevel.solutionFun (cube 0 0) (cube_isDomain 0 0)
        (coeffField ν.1 (-(L : ℤ)) ω)
        (coeffField_isUniformlyElliptic ν.2 (-(L : ℤ)) ω (cube_isDomain 0 0).2.1)
        (basisVec i) 0 x - x i) 2 (volume.restrict (cube (0 : Vec d) 0)) := by
  let f := ZeroTraceSobolev.toL2
    (solutionZeroTrace (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 (-(L : ℤ)) ω)
      (coeffField_isUniformlyElliptic ν.2 (-(L : ℤ)) ω (cube_isDomain 0 0).2.1) (basisVec i) 0)
  change ENNReal.ofReal ‖f‖ = eLpNorm _ _ _
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  congr 1
  funext x
  change f x = vecDot (basisVec i) x + f x - x i
  rw [vecDot_basisVec_left, add_sub_cancel_left]

/-- The coordinate correction norm is Borel measurable on shell space. -/
theorem qiflatD_measurable_affineError (ν : {v : ℝ // 0 < v}) (L : ℕ) (i : Fin d) :
    Measurable (fun ω : ℤ → ShellField d ↦ qiflatD_affineError ν L ω i) := by
  let m := -(L : ℤ)
  have hw := stronglyMeasurable_solutionZeroTrace (A := fun ω ↦ coeffField ν.1 m ω) ν.2
    (cube_isDomain (0 : Vec d) 0)
    (fun ω i j ↦ (continuous_coeffField ν.1 m ω).matrix_elem i j)
    (coeffField_add_swap ν.1 m)
    (fun x _ i j ↦ (measurable_apply_entry x i j).comp (measurable_coeffField ν.1 m))
    (fun ω ↦ coeffField_isUniformlyElliptic ν.2 m ω (cube_isDomain 0 0).2.1) (basisVec i) 0
  exact ((ZeroTraceSobolev.toL2.continuous.comp_stronglyMeasurable hw).norm.measurable).ennreal_ofReal

end QuenchedIntermittency.Flat
