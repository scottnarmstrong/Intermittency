module

public import IntermittentField.Frozen.Defs.cubeError
import IntermittentField.Local.Base.Comparison
import AnomalousScaling.LocalStability.Reg.HarmonicComparison
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Root.ExpA.Far
import AnomalousScaling.Prelim.Pullback.Field

/-!
# The skew-shifted field on a cube

For `S = rootCutoffShift ν 1 z k m ω` the field `coeffField ν m ω - S` has symmetric part `ν I`, is uniformly
elliptic on `cube z k`, and has the same weak solutions in `cube z k` as `coeffField ν m ω`
(the pattern of `IntermittentField.equi_cubeMatrix_sq_le`). This is the field of `cubeError`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling AnomalousScaling.Root IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section4.Provider.ExcessDecay

namespace LagrangianIntermittency

variable {d : ℕ}

/-- The shifted field is uniformly elliptic with symmetric part `ν I`, and solves the same equations. -/
theorem licube_shift_solution (M : ABKModel d) (m : ℤ) (z : Vec d) (k : ℤ) (ω : ℤ → ShellField d)
    (u : H1Function (cube z k))
    (hu : IsDivFormWeakSolutionOn (coeffField M.nu m ω) (cube z k) u 0) :
    IsUniformlyElliptic (cube z k) (fun p ↦ coeffField M.nu m ω p - rootCutoffShift M.nu 1 z k m ω) ∧
    (∀ᵐ p ∂volume.restrict (cube z k),
      symmPart (coeffField M.nu m ω p - rootCutoffShift M.nu 1 z k m ω) = M.nu • (1 : Mat d)) ∧
    IsDivFormWeakSolutionOn (fun p ↦ coeffField M.nu m ω p - rootCutoffShift M.nu 1 z k m ω)
      (cube z k) u 0 := by
  have hskew := rootCutoffShift_isSkew M.nu 1 z k m ω
  refine ⟨?_, ?_, (localBase_solution_sub_skew hskew u).mpr hu⟩
  · simpa only [compare_rotCube_one] using
      rootAdjusted_elliptic M.nu_pos (R := 1) (one_mem _) z k m ω
  · filter_upwards with p
    rw [symmPart_sub_const_of_skew hskew]
    ext i j
    simp only [symmPart, Matrix.smul_apply, smul_eq_mul]
    linarith only [coeffField_add_swap M.nu m ω p i j]

end LagrangianIntermittency
