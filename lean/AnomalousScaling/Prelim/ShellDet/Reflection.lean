module

public import Homogenization.Sobolev.Foundations.CubeDirichletH2.ReflectionFiniteP
public import Homogenization.Sobolev.Foundations.Cutoff.Euclidean
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Local energy under cube reflection

An observation ball centered in the original cube folds into itself.
Thus the energy on the reflected ball is bounded by the energy on the
portion of the original cube in that same ball, with the reflection
multiplicity. This is the norm comparison used at
`05-preliminaries.tex:496`.
-/

public section

open Homogenization MeasureTheory
open scoped ENNReal

namespace AnomalousScaling.Prelim.ShellDet

private theorem abs_reflect_sub_le {a x y : ℝ} (hx : x ≤ a) (hy : a ≤ y) :
    |2 * a - x - y| ≤ |x - y| := by
  rw [abs_of_nonpos (sub_nonpos.mpr (hx.trans hy))]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem fold_mem_ball {d : ℕ} (Q : TriadicCube d) {x y : Vec d} {R : ℝ}
    (hx : x ∈ openCubeSet Q) (hy : y ∈ euclideanBall x R) :
    cubeCoordinateFold Q y ∈ euclideanBall x R := by
  change euclideanSqDist y x < R ^ 2 at hy
  change euclideanSqDist (cubeCoordinateFold Q y) x < R ^ 2
  refine lt_of_le_of_lt ?_ hy
  simp only [euclideanSqDist, vecNormSq, vecDot, Pi.sub_apply, ← pow_two]
  apply Finset.sum_le_sum
  intro i _
  have hlo : cubeLowerFaceCoord Q i < x i := by
    simpa [cubeLowerFaceCoord] using (hx i).1
  have hup : x i < cubeUpperFaceCoord Q i := by
    simpa [cubeUpperFaceCoord] using (hx i).2
  unfold cubeCoordinateFold
  split
  · rename_i h
    exact sq_le_sq.mpr (abs_reflect_sub_le h.le hlo.le)
  · split
    · exact le_rfl
    · rename_i h
      have hle := abs_reflect_sub_le hup.le (le_of_not_gt h)
      have he : 2 * cubeUpperFaceCoord Q i - y i - x i =
          2 * cubeUpperFaceCoord Q i - x i - y i := by ring
      rw [he]
      exact sq_le_sq.mpr (hle.trans_eq (abs_sub_comm _ _))

/-- Local unnormalized `L²` control for the odd-reflected gradient. The ball
may meet any number of cube faces. -/
theorem eLpNorm_oddReflection_on_ball_le {d : ℕ} {m : ℤ}
    (G : Vec d → Vec d) {x : Vec d} {R : ℝ}
    (hx : x ∈ openCubeSet (originCube d m))
    (hB : euclideanBall x R ⊆ openCubeSet (originCube d (m + 1))) :
    eLpNorm (fun y => HilbertVec.ofVec
        (cubeDirichletOddReflectionVectorField (originCube d m) G y))
      2 (volume.restrict (euclideanBall x R)) ≤
      ((3 : ℝ≥0∞) ^ d) ^ (1 / 2 : ℝ) *
        eLpNorm (fun y => HilbertVec.ofVec (G y))
          2 (volume.restrict (openCubeSet (originCube d m) ∩ euclideanBall x R)) := by
  let Q := originCube d m
  let B := euclideanBall x R
  let GB := B.indicator G
  let ref (F : Vec d → Vec d) := fun y =>
    HilbertVec.ofVec (cubeDirichletOddReflectionVectorField Q F y)
  have hmeas : MeasurableSet B := (isOpen_euclideanBall x R).measurableSet
  have heq : ref G =ᵐ[volume.restrict B] ref GB := by
    filter_upwards [ae_restrict_mem hmeas] with y hy
    have hGB : GB (cubeCoordinateFold Q y) = G (cubeCoordinateFold Q y) :=
      Set.indicator_of_mem (fold_mem_ball Q hx hy) G
    unfold ref cubeDirichletOddReflectionVectorField cubeCoordinateFoldReflectedVectorField
    rw [hGB]
  calc
    _ = eLpNorm (ref GB) 2 (volume.restrict B) := eLpNorm_congr_ae heq
    _ ≤ eLpNorm (ref GB) 2 (volume.restrict (openCubeSet (originCube d (m + 1)))) :=
      eLpNorm_mono_measure _ (Measure.restrict_mono hB le_rfl)
    _ = _ := by
      have href := eLpNorm_openCubeSet_succ_originCube_cubeDirichletOddReflectionVectorField
        (m := m) GB FiniteLpExponent.two
      change eLpNorm (ref GB) 2 _ =
        ((3 : ℝ≥0∞) ^ d) ^ (1 / 2 : ℝ) *
          eLpNorm (fun y => HilbertVec.ofVec (GB y)) 2 _ at href
      rw [href]
      have hfun : (fun y => HilbertVec.ofVec (GB y)) =
          B.indicator (fun y => HilbertVec.ofVec (G y)) := by
        funext y
        by_cases hy : y ∈ B <;> simp [GB, hy]
      rw [hfun, eLpNorm_indicator_eq_eLpNorm_restrict hmeas,
        Measure.restrict_restrict hmeas, Set.inter_comm]

end AnomalousScaling.Prelim.ShellDet
