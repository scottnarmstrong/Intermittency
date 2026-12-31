module

public import IntermittentField.Frozen.Defs.chainOscillation
import AnomalousScaling.LocalStability.Far.Geometry
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Defs.Size
import AnomalousScaling.Prelim.HomogDet.Transport
import AnomalousScaling.TwoLevel.A2.ParentReadout
import AnomalousScaling.TwoLevel.ChainA.Cubes

/-! # Crude chain comparison

The two deterministic bounds in (e.osc.crude), Lemma 4.5, Step 1.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support

namespace IntermittentField

/-- The excess is bounded by the oscillation, and descending by two scales costs at most
(3^{2+d}) in oscillation. -/
theorem chainStep_crude {d : ℕ} (M : ABKModel d) (e : Vec d) (n m : ℤ)
    (y : Fin d → ℤ) (hy : y ∈ cellIndex d n (m - 2))
    (ω : ℤ → ShellField d) (i : ℤ) (hi : i ≤ m - 3) :
    haveI := neZero_of_model M
    let u := TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) e 0
    affineExcess (cube (latticePt n y) i) u ≤ chainOscillation M m e n y i ω ∧
      chainOscillation M m e n y i ω ≤ (3 : ℝ) ^ (2 + d) * chainOscillation M m e n y (i + 2) ω := by
  let _ : NeZero d := neZero_of_model M
  let x := latticePt n y
  let u := TwoLevel.solutionFun (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
    (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) e 0
  change affineExcess (cube x i) u ≤ cubeOscillation (cube x i) i u ∧
    cubeOscillation (cube x i) i u ≤ (3 : ℝ) ^ (2 + d) * cubeOscillation (cube x (i + 2)) (i + 2) u
  constructor
  · have hnorm : (volume (cube x i)).toReal ^ (-(d : ℝ)⁻¹) = (3 : ℝ) ^ (-i) := by
      have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
      rw [(compare_cube_domain x i).2.2.2, ← Real.rpow_natCast_mul (by positivity),
        mul_neg, mul_inv_cancel₀ hd, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
      simp only [mul_neg, mul_one, ← Int.cast_neg, Real.rpow_intCast]
    rw [affineExcess, hnorm, cubeOscillation]
    exact mul_le_mul_of_nonneg_left (affineExcessRaw_le_normalizedL2On_sub_const ..) (by positivity)
  · have hx : x ∈ cube (0 : Vec d) (m - 2) := by
      rw [cube_zero_eq]
      exact hy
    have hsub : cube x (i + 2) ⊆ cube (0 : Vec d) m :=
      (TwoLevel.chainA_cube_subset x (show i + 2 ≤ m - 1 by omega)).trans
        (LocalStability.loc_far_top_subset_child hx)
    obtain ⟨w, hw, _, _, _⟩ := TwoLevel.exists_twoLevel_affine_h1 (compare_cube_domain (0 : Vec d) m).1
      (cube_isDomain 0 m) (coeffField M.nu m ω)
      (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) e
    have hu : MemLp u 2 (volume.restrict (cube (0 : Vec d) m)) := (memLp_congr_ae hw).mp w.memL2
    have hc : cube x i ⊆ cube x (i + 2) := TwoLevel.chainA_cube_subset x (by omega)
    have hR : (1 : Mat d) ∈ Matrix.orthogonalGroup (Fin d) ℝ := one_mem _
    have h := cubeOscillation_le_of_subset hR hR (x := x) (y := x) (l' := i) (l := i + 2) (u := u)
      (by simpa only [compare_rotCube_one] using hc)
      (by simpa only [compare_rotCube_one] using hu.mono_measure (Measure.restrict_mono hsub le_rfl))
    have hexp : (((i + 2 : ℤ) : ℝ) - (i : ℝ)) * ((d : ℝ) + 2) / 2 = ((2 + d : ℕ) : ℝ) := by
      push_cast
      ring
    simpa only [compare_rotCube_one, hexp, Real.rpow_natCast] using h

end IntermittentField
