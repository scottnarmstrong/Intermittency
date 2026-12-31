module

public import AnomalousScaling.Frozen.Defs.IsUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.rotCube
import AnomalousScaling.Frozen.rotCube_isDomain
import AnomalousScaling.Prelim.Pullback.Field

/-!
# Ellipticity of fields with symmetric part `ν Id` on rotated cubes

A field with symmetric part `ν Id` which is continuous up to the boundary of a rotated cube is
uniformly elliptic on the cube. (The continuity of `𝔍` in the field is
`AnomalousScaling.continuous_coarseJ_skewExt`.)
-/

public section

open MeasureTheory Homogenization

namespace AnomalousScaling.Root

variable {d : ℕ}

/-- `symmPart A = ν Id` entrywise, the form of the hypothesis on `AnomalousScaling.SkewField`. -/
theorem rootAdd_swap_of_symmPart {A : Mat d} {ν : ℝ} (hA : symmPart A = ν • (1 : Mat d))
    (i j : Fin d) : A i j + A j i = 2 * ν * (1 : Mat d) i j := by
  have h := congrFun₂ hA i j
  simp only [symmPart, Matrix.smul_apply, smul_eq_mul] at h
  linarith only [h]

/-- A field which is continuous on the closure of a rotated cube and has symmetric part `ν Id`
there is uniformly elliptic on the cube. -/
theorem isUniformlyElliptic_rotCube_of_continuousOn {R : Mat d}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) {x : Vec d} {l : ℤ} {a : CoeffField d}
    {ν : ℝ} (hν : 0 < ν) (hac : ContinuousOn a (closure (rotCube R x l)))
    (has : ∀ y ∈ closure (rotCube R x l), symmPart (a y) = ν • (1 : Mat d)) :
    IsUniformlyElliptic (rotCube R x l) a := by
  have hdom := rotCube_isDomain hR x l
  have : IsFiniteMeasure (volume.restrict (rotCube R x l)) :=
    isFiniteMeasure_restrict.2 hdom.2.1.measure_lt_top.ne
  refine ⟨fun i j ↦ ?_, ν, hν, ?_⟩
  · have hc : ContinuousOn (fun y ↦ a y i j) (closure (rotCube R x l)) :=
      (continuous_id.matrix_elem i j).comp_continuousOn hac
    obtain ⟨C, hC⟩ := hdom.2.1.isCompact_closure.exists_bound_of_continuousOn hc
    refine MemLp.of_bound ((hc.mono subset_closure).aestronglyMeasurable
      hdom.1.measurableSet) C ?_
    filter_upwards [ae_restrict_mem hdom.1.measurableSet] with y hy
    exact hC y (subset_closure hy)
  · filter_upwards [ae_restrict_mem hdom.1.measurableSet] with y hy ζ
    exact (vecDot_matVecMul_of_add_swap
      (rootAdd_swap_of_symmPart (has y (subset_closure hy))) ζ).ge

end AnomalousScaling.Root
