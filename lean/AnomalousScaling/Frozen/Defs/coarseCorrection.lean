module

public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.blockFresh
public import AnomalousScaling.Frozen.memLp_affine_sub

/-! # `coarseCorrection` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

/-- `w_z[ξ] = u[ξ] − v_z[ξ]` on `W'_i`, with `u[ξ] = F(□_m, ξ, 0; a_m)` and
`v_z[ξ] = F(W_z, (I + T_z)ξ, 0; a_L)`. -/
def coarseCorrection (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) (ξ : Vec d) :
    ScalarL2 (cube (latticePt n i.1.2) L') :=
  haveI := neZero_of_model M
  (memLp_affine_sub (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
    (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
    (cube_isDomain (latticePt n i.1.2) L').2.1 ξ (matVecMul (1 + blockFresh M hs i ω) ξ)
    (ZeroTraceSobolev.toL2 (solutionZeroTrace (cube (latticePt n 0) m)
      (cube_isDomain _ m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain _ m).2.1) ξ 0))
    (ZeroTraceSobolev.toL2 (solutionZeroTrace (cube (latticePt n i.1.1) L)
      (cube_isDomain _ L) (coeffField M.nu L ω)
      (coeffField_isUniformlyElliptic M.nu_pos L ω (cube_isDomain _ L).2.1)
      (matVecMul (1 + blockFresh M hs i ω) ξ) 0))).toLp _

end

end AnomalousScaling
