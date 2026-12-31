module

public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.sphereProb
public import LagrangianIntermittency.Frozen.Defs.pointwiseGradMoment
public import LagrangianIntermittency.Peclet.Lower.Cells

import AnomalousScaling.Frozen.neZero_of_model
import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
import AnomalousScaling.Prelim.Compare.FaceGeometry
import IntermittentField.Frozen.eq_cubeMatrix_iff

/-! # The cell lower bound for `G_p(m)` (`sections/05:70-71`)

For `n + 2 ≤ m`, Jensen's inequality on each cell of `𝒞_n(□_{m-2})` bounds `G_p(m)` from below by
`E ∫ ⨍_Q |𝔹_Q ξ|^p dσ(ξ)`, since `(∇u_m[ξ])_Q = 𝔹_Q ξ`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace LagrangianIntermittency.Peclet

variable {d : ℕ}

/-- `∇u_m[ξ]` is square integrable on `□_m`, hence integrable on `□_{m-2}`. -/
theorem lipec_integrableOn_solutionGrad [NeZero d] {ν : ℝ} (hν : 0 < ν) (m : ℤ) (ω : ℤ → ShellField d)
    (ξ : Vec d) {k : ℤ} (hk : k ≤ m) :
    IntegrableOn (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField ν m ω)
      (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) ξ 0) (cube 0 k) := by
  have : IsFiniteMeasure (volume.restrict (cube (0 : Vec d) m)) :=
    isFiniteMeasure_restrict.2 (cube_isDomain 0 m).2.1.measure_lt_top.ne
  have h2 : MemLp (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField ν m ω)
      (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) ξ 0) 2
      (volume.restrict (cube 0 m)) := (memLp_const ξ).add (Lp.memLp _)
  exact (h2.integrable one_le_two).mono_measure (Measure.restrict_mono (compare_cube_mono 0 hk) le_rfl)

/-- The cell matrix applied to `ξ` is the average of the gradient over the cell. -/
theorem lipec_cubeMatrix_mulVec [NeZero d] {ν : ℝ} (hν : 0 < ν) {n m : ℤ} (hl : n + 2 ≤ m)
    (y : Fin d → ℤ) (hy : y ∈ cellIndex d n (m - 2)) (ω : ℤ → ShellField d) (ξ : Vec d) :
    matVecMul (cubeMatrix hν m 0 (cube (latticePt n y) n) ω) ξ =
      volumeAverageVec (cube (latticePt n y) n) (solutionGrad (cube 0 m) (cube_isDomain 0 m)
        (coeffField ν m ω) (coeffField_isUniformlyElliptic hν m ω (cube_isDomain 0 m).2.1) ξ 0) := by
  have hsub := ((cube_cellPartition (d := d) (by omega : n ≤ m - 2) 0).2.1 y hy)
  rw [zero_add] at hsub
  exact (eq_cubeMatrix_iff hν m 0 _ (cube_isDomain _ n) ((hsub.trans (compare_cube_mono 0 (by omega))))
    ω _).1 rfl ξ

/-- **Jensen on the cells** (`sections/05:70`): `E ∫ ⨍_Q |𝔹_Q ξ|^p dσ ≤ G_p(m)` for `n + 2 ≤ m`, `p ≥ 1`. -/
theorem lipec_cells_le_pointwiseGradMoment (M : ABKModel d) {p : ℝ} (hp : 1 ≤ p) {n m : ℤ}
    (hl : n + 2 ≤ m) :
    haveI := neZero_of_model M
    ∫⁻ ω, ∫⁻ ξ, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
        Book.Ch02.vecNorm (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n y.1) n) ω)
          (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d)))) ^ p) ∂sphereProb d ∂M.P.toMeasure ≤
      pointwiseGradMoment M p m := by
  have := neZero_of_model M
  refine lintegral_mono fun ω ↦ lintegral_mono fun ξ ↦ ?_
  have := lipec_cells_le (d := d) (n := n) (k := m - 2) (by omega) (p := p) (F := solutionGrad (cube 0 m)
    (cube_isDomain 0 m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1)
    (WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) 0)
    (lipec_integrableOn_solutionGrad M.nu_pos m ω _ (by omega)) hp
  convert this using 4
  rename_i y
  rw [lipec_cubeMatrix_mulVec M.nu_pos hl _ y.2 ω]

end LagrangianIntermittency.Peclet
