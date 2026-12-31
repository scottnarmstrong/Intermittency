module

public import IntermittentField.Exponents.Projections.Face
public import AnomalousScaling.Prelim.Defs.Seminorms
import IntermittentField.Exponents.Replacement.Local.Product

/-!
# The normalized oscillation `M(U; f)` as a depth-zero Besov average (08:190)

For `f(z + ·) ∈ L²(□_i)`, in particular for `f` continuous or `H¹`,
`M(z + □_i; f) = 3^{-i} (cubeBesovDepthAverage □_i 2 f(z + ·) 0)^{1/2}`: the left side of `exproj_poincare_h1` and
`exproj_poincare_cont` at depth `j = 0`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling
open scoped Pointwise

namespace IntermittentField

variable {d : ℕ}

theorem exosc_memLp (Q : TriadicCube d) {u : Vec d → ℝ} (hu : Continuous u) :
    MemLp u 2 (normalizedCubeMeasure Q) := by
  refine (memLp_two_iff_integrable_sq hu.aestronglyMeasurable).2 ?_
  have hf : IntegrableOn (fun x ↦ u x ^ 2) (cubeSet Q) volume := by
    rw [integrableOn_cubeSet_iff_integrableOn_openCubeSet, openCubeSet_eq_cube]
    exact integrableOn_cube (hu.pow 2)
  rw [normalizedCubeMeasure, cubeMeasure]
  exact (integrable_smul_measure (ENNReal.ofReal_pos.2 (inv_pos.2 (cubeVolume_pos Q))).ne'
    ENNReal.ofReal_ne_top).2 hf

/-- `M(z + □_i; f) = 3^{-i} (⨍ |f(z+·) - mean|²)^{1/2}` as the depth-zero Besov average of `f(z + ·)`. -/
theorem exosc_cubeOscillation_eq_of_memLp (i : ℤ) (z : Vec d) {f : Vec d → ℝ}
    (hf : MemLp (fun y ↦ f (z + y)) 2 (normalizedCubeMeasure (originCube d i))) :
    cubeOscillation (cube z i) i f =
      (3 : ℝ) ^ (-i) * (cubeBesovDepthAverage (originCube d i) 2 (fun y ↦ f (z + y)) 0) ^ (1 / 2 : ℝ) := by
  set Q := originCube d i
  set g : Vec d → ℝ := fun y ↦ f (z + y) with hg
  have hQ : latticePt Q.scale Q.index = 0 := by ext a; simp [latticePt, Q, originCube]
  have h0 : cubeBesovDepthAverage Q 2 g 0 = cubeBesovOscillation Q 2 g ^ 2 := by
    rw [exrepl_loc_depthAvg_eq]
    simp [descendantsAverage, descendantsAtDepth_zero]
  have hQs : Q.scale = i := rfl
  have hcz : cube z i = z +ᵥ cube (0 : Vec d) i := by
    rw [cube, cube_zero_eq]
  have hmean : volumeAverage (cube z i) f = cubeAverage Q g := by
    rw [cubeAverage_eq_volumeAverage_cube, hQ, hQs, hcz, volumeAverage_vadd]
  have hsq : cubeBesovOscillation Q 2 g ^ 2 =
      volumeAverage (cube z i) fun x ↦ (f x - volumeAverage (cube z i) f) ^ 2 := by
    have hfl : MemLp (cubeFluctuation Q g) 2 (normalizedCubeMeasure Q) :=
      MemLp.sub hf (memLp_const _)
    rw [hmean, cubeBesovOscillation, exrepl_loc_sq_eq Q hfl,
      ← cubeAverage_eq_integral_normalizedCubeMeasure,
      cubeAverage_eq_volumeAverage_cube Q (fun x ↦ cubeFluctuation Q g x ^ 2), hQ, hQs, hcz,
      volumeAverage_vadd]
    simp [cubeFluctuation, hg]
  rw [cubeOscillation, Algsuperdiff.Section4.Support.normalizedL2On, ← hsq, h0, ← Real.sqrt_eq_rpow]

/-- The case of `f` continuous. -/
theorem exosc_cubeOscillation_eq (i : ℤ) (z : Vec d) {f : Vec d → ℝ} (hf : Continuous f) :
    cubeOscillation (cube z i) i f =
      (3 : ℝ) ^ (-i) * (cubeBesovDepthAverage (originCube d i) 2 (fun y ↦ f (z + y)) 0) ^ (1 / 2 : ℝ) :=
  exosc_cubeOscillation_eq_of_memLp i z (exosc_memLp _ (hf.comp (by fun_prop)))

end IntermittentField
