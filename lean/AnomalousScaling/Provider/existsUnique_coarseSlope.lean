module

public import AnomalousScaling.Frozen.Defs.affineSlope
public import AnomalousScaling.Frozen.Defs.coarseCorrection
import AnomalousScaling.Model.BlockLinear.CoarseSlope
import AnomalousScaling.Frozen.subcube_subset_cube
import AnomalousScaling.Frozen.const_isUniformlyElliptic
import AnomalousScaling.Frozen.memLp_freshForcing
import AnomalousScaling.Frozen.memLp_affine_sub

/-! Proof of the theorem `existsUnique_coarseSlope`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

variable {d : ℕ}
variable {n L' L m : ℤ}

theorem existsUnique_coarseSlope (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (ω : ℤ → ShellField d) :
    ∃! S : Mat d, ∀ ξ, matVecMul S ξ = affineSlope (cube (latticePt n i.1.2) L')
      (cube_isDomain _ L') (coarseCorrection M hs i ω ξ) := by
  exact Model.existsUnique_coarseSlope M hs i ω
    (subcube_subset_cube (x := 0) (by omega) hs.2.2 (by simpa using i.2.1))
    (const_isUniformlyElliptic (Annealed.sigmaBar M (m - (m - L).toNat)).2 _)
    (memLp_freshForcing (latticePt n 0) m (m - L).toNat ω)
    (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
    (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
    (memLp_affine_sub (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
      (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
      (cube_isDomain (latticePt n i.1.2) L').2.1)

end

end AnomalousScaling.Provider
