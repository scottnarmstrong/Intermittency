module

public import AZCondensed.Frozen.Defs.observationVector
public import AZCondensed.Frozen.Defs.threeScaleRemainderGrad
public import Homogenization.Besov.Basic
import AZCondensed.Prelim.Cubes.Geometry
import Homogenization.Besov.Localization

/-! The cell identity for the slope and the comparison remainder. -/

public section

open MeasureTheory Homogenization DivergenceFormProcess.Form
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported (shrinkingAverageLimit)
open scoped ENNReal

namespace AZCondensed.Slopes

noncomputable section

variable {d : ℕ}

private theorem harmonicCubeGrad_integrable_coord (M : ABKModel d) (x : Vec d) (l : ℤ)
    (ω : ℤ → ShellField d) (e : Vec d) (j : Fin d) :
    Integrable (fun y ↦ harmonicCubeGrad M x l ω e y j) (volume.restrict (cube x l)) := by
  have := neZero_of_model M
  let U := cube x l
  have hU : IsOpen U ∧ Bornology.IsBounded U :=
    ⟨(Model.cube_isDomain x l).1, (Model.cube_isDomain x l).2.1⟩
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.2 hU.2.measure_lt_top.ne
  let w := solutionZeroTrace U hU _ (coeffField_isUniformlyElliptic M.nu_pos l ω hU.2) e 0
  let G := hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient w)
  have hG := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp_memLp' (Lp.memLp G)
  change Integrable (fun y ↦ e j + G y j) (volume.restrict U)
  exact (integrable_const _).add (hG.integrable (by norm_num))

/-- The pointwise cell equality used in the proof of Proposition 8.4, before averaging over the
nested grids and taking expectation. -/
theorem comparison_gradient_cell_identity_of_inputs
    (observation_vector_dot :
      ∀ {d : ℕ} (M : ABKModel d)
        (n m : ℤ) (z y e' ξ : Vec d) (_hm : n + 2 ≤ m)
        (_hz : ∃ k : Fin d → ℤ, z = (3 : ℝ) ^ (m - 2) • fun i ↦ (k i : ℝ))
        (_hy : ∃ k : Fin d → ℤ, y = (3 : ℝ) ^ n • fun i ↦ (k i : ℝ))
        (_hyz : y ∈ cube z (m - 2))
        (obs : Observation d n)
        (_he : obs.isSome → Book.Ch02.vecNorm e' = 1) (ω : ℤ → ShellField d),
        vecDot (observationVector M n e' obs z m y ω) ξ =
          observationValue n e' obs y
            (shrinkingAverageLimit (harmonicCubeFun M z m ω ξ))
            (harmonicCubeGrad M z m ω ξ))
    (M : ABKModel d) (m L c : ℤ) (z z' : Vec d)
    (hgrid : ∃ k : Fin d → ℤ, z' = (3 : ℝ) ^ (c - 2) • fun i ↦ (k i : ℝ))
    (hsub : cube z' (c - 2) ⊆ cube z L ∩ cube 0 m)
    (ω : ℤ → ShellField d) (e e' : Vec d) :
    let V := cube z' (c - 2)
    let u := harmonicCubeGrad M 0 m ω e
    let v := harmonicCubeGrad M z L ω (matVecMul (freshPairMatrix M 0 z m L ω) e)
    let s := matVecMul (twoLevelSigma M m L c z z' ω) e
    vecDot e' (volumeAverageVec V (u - v)) =
      vecDot (observationVector M (c - 2) e' none z' c z' ω) s +
        vecDot e' (volumeAverageVec V (threeScaleRemainderGrad M m L c z z' ω e)) := by
  intro V u v s
  let w := harmonicCubeGrad M z' c ω s
  have hV : V ⊆ cube z' c := (Prelim.cube_subset_cube_iff (by omega) z' z').2 (by
    simp only [sub_self, norm_zero, mul_zero, sub_nonneg]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega))
  have hI (i : Fin d) : Integrable (fun y ↦ (u - v) y i) (volume.restrict V) :=
    ((harmonicCubeGrad_integrable_coord M 0 m ω e i).mono_measure
      (Measure.restrict_mono (hsub.trans Set.inter_subset_right) le_rfl)).sub
        ((harmonicCubeGrad_integrable_coord M z L ω _ i).mono_measure
          (Measure.restrict_mono (hsub.trans Set.inter_subset_left) le_rfl))
  have hW (i : Fin d) : Integrable (fun y ↦ w y i) (volume.restrict V) :=
    (harmonicCubeGrad_integrable_coord M z' c ω s i).mono_measure
      (Measure.restrict_mono hV le_rfl)
  have hz' : z' ∈ cube z' (c - 2) := by
    rw [Prelim.mem_cube_iff_coord]
    intro i
    rw [sub_self, abs_zero]
    positivity
  have hobs := observation_vector_dot M (c - 2) c z' z' e' s
    (by omega) hgrid hgrid hz' none (by simp) ω
  change _ = vecDot e' (volumeAverageVec V w) at hobs
  have hav : volumeAverageVec V (threeScaleRemainderGrad M m L c z z' ω e) =
      volumeAverageVec V (u - v) - volumeAverageVec V w := by
    funext i
    change (volume V).toReal⁻¹ * (∫ y in V, ((u - v) y i - w y i)) =
      (volume V).toReal⁻¹ * (∫ y in V, (u - v) y i) -
        (volume V).toReal⁻¹ * (∫ y in V, w y i)
    rw [integral_sub (hI i) (hW i), mul_sub]
  rw [hobs, hav]
  change e' ⬝ᵥ volumeAverageVec V (u - v) =
    e' ⬝ᵥ volumeAverageVec V w + e' ⬝ᵥ (volumeAverageVec V (u - v) - volumeAverageVec V w)
  rw [dotProduct_sub]
  ring

/-- The volume partition used in the mean decomposition in the proof of Proposition 8.4. Open cubes
and their half-open versions have the same volume averages. -/
theorem volumeAverage_openCubeSet_eq_descendantAverages (Q : TriadicCube d) (j : ℕ)
    (f : Vec d → ℝ) (hf : IntegrableOn f (openCubeSet Q) volume) :
    volumeAverage (openCubeSet Q) f =
      descendantsAverage Q j (fun R ↦ volumeAverage (openCubeSet R) f) := by
  have he (R : TriadicCube d) : volumeAverage (openCubeSet R) f = cubeAverage R f := by
    unfold volumeAverage
    rw [volume_openCubeSet_toReal, ← setIntegral_cubeSet_eq_setIntegral_openCubeSet]
    rfl
  simp only [he]
  exact cubeAverage_eq_descendantsAverage_cubeAverage_of_integrableOn Q j f
    ((integrableOn_cubeSet_iff_integrableOn_openCubeSet).2 hf)

end
end AZCondensed.Slopes
