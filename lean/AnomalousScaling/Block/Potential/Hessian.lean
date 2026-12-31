module

public import Homogenization.Sobolev.Foundations.CubeBesovPoincare.W12NormalizedPartition
public import Homogenization.Sobolev.Foundations.CubeNeumannW22CZ.WeakInterior
import AnomalousScaling.Prelim.Shared.SineH2
import Homogenization.Geometry.TriadicCubeTranslation
import Homogenization.Deterministic.CoarseCaccioppoli.SingleCubeToRaw.HarmonicScalarControls
import Homogenization.Sobolev.Foundations.CubePoisson.AnalyticInput

/-!
# Normalized Hessian control for the Dirichlet dual test

Use the sharp sine estimate and rewrite it in normalized cube norms.
-/

public section

open MeasureTheory Homogenization Real
open scoped ENNReal Pointwise InnerProductSpace

namespace AnomalousScaling.Block.Potential

private theorem sineH2_on_triadic {d : ℕ} (Q : TriadicCube d)
    (φ : H10Function (openCubeSet Q)) {f : Vec d → ℝ}
    (hf : MemScalarL2 (openCubeSet Q) f)
    (hφ : WeakPoissonEquationOn (openCubeSet Q) φ.toH1Function f) :
    (∃ H : HasWeakHessianOn (openCubeSet Q) φ.toH1Function,
        ∑ i, ∑ j, ‖H.hessCoordToScalarL2 i j‖ ^ 2 ≤ ∫ x in openCubeSet Q, f x ^ 2) ∧
      ∀ i, ∫ x in openCubeSet Q, φ.toH1Function.grad x i = 0 := by
  have hQ : openCubeSet Q = triadicCubeShift Q +ᵥ openCubeSet (originCube d Q.scale) := by
    rw [openCubeSet_eq_translateSet_originCube_of_triadicCube]
    ext x
    simp only [translateSet, Set.mem_ofPred_eq, Set.mem_vadd_set, vadd_eq_add, add_comm,
      eq_comm]
  revert φ hf hφ
  rw [hQ]
  exact fun φ hf hφ => AnomalousScaling.SineH2.sineH2_poisson_cube (triadicCubeShift Q) Q.scale φ hf hφ

private theorem scalarL2_sq_eq {d : ℕ} {U : Set (Vec d)} {f : Vec d → ℝ}
    (hf : MemScalarL2 U f) :
    ‖Homogenization.toScalarL2 hf‖ ^ 2 = ∫ x in U, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, scalarInner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Homogenization.coeFn_toScalarL2 hf] with x hx
  rw [hx, pow_two]

private theorem grad_sq_eq {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (u : W1pFunction (openCubeSet Q) 2) :
    cubeVolume Q * cubeLpNorm Q 2 (fun x => euclideanNorm (u.grad x)) ^ 2 =
      ∑ i, ∫ x in openCubeSet Q, (u.grad x i) ^ 2 := by
  let U := (isOpenBoundedConvexDomain_openCubeSet Q).toBoundedMeasurableDomain
    (Book.Ch02.openCubeSet_nonempty Q)
  have hU := u.gradEuclideanMemLp U 2
  rw [show U.normalizedVolume = normalizedCubeMeasure Q from
    openCubeSet_boundedMeasurableDomain_normalizedVolume_eq_normalizedCubeMeasure Q] at hU
  have he := setIntegral_openCubeSet_sq_eq_cubeVolume_mul_cubeLpNorm_two_rpow Q _ hU
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at he
  rw [← he, ← integral_finsetSum]
  · congr 1
    funext x
    rw [← pow_two, euclideanNorm_sq, vecNormSq, vecDot]
    simp only [pow_two]
  · intro i _
    exact (u.gradMemLp i).integrable_mul (u.gradMemLp i) |>.congr
      (Filter.Eventually.of_forall fun x => (pow_two (u.grad x i)).symm)

/-- Each gradient coordinate is a mean-zero Sobolev test. Its normalized gradient
norm is bounded by the normalized scalar Poisson forcing norm. -/
theorem exists_poisson_gradient_tests {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (φ : H10Function (openCubeSet Q)) {f : Vec d → ℝ}
    (hf : MemScalarL2 (openCubeSet Q) f)
    (hφ : WeakPoissonEquationOn (openCubeSet Q) φ.toH1Function f) :
    ∀ i, ∃ u : W1pFunction (openCubeSet Q) 2,
      u.toFun = (fun x => φ.toH1Function.grad x i) ∧ cubeAverage Q u.toFun = 0 ∧
        cubeLpNorm Q 2 (fun x => euclideanNorm (u.grad x)) ≤ cubeLpNorm Q 2 f := by
  obtain ⟨⟨H, hH⟩, hmean⟩ := sineH2_on_triadic Q φ hf hφ
  intro i
  let u : W1pFunction (openCubeSet Q) 2 :=
    ⟨fun x => φ.toH1Function.grad x i, fun x j => H.hess i j x,
      φ.toH1Function.grad_memL2 i, H.hess_memL2 i, H.weak_second i⟩
  refine ⟨u, rfl, ?_, ?_⟩
  · have h := hmean i
    rw [setIntegral_openCubeSet_eq_cubeVolume_mul_cubeAverage] at h
    exact (mul_eq_zero.mp h).resolve_left (cubeVolume_pos Q).ne'
  · have hrow := Finset.single_le_sum (f := fun i => ∑ j, ‖H.hessCoordToScalarL2 i j‖ ^ 2)
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hrow' : cubeVolume Q * cubeLpNorm Q 2 (fun x => euclideanNorm (u.grad x)) ^ 2
        ≤ ∫ x in openCubeSet Q, f x ^ 2 := by
      rw [grad_sq_eq]
      simpa only [u, HasWeakHessianOn.hessCoordToScalarL2, scalarL2_sq_eq]
        using hrow.trans hH
    have hs := setIntegral_openCubeSet_sq_eq_cubeVolume_mul_cubeLpNorm_two_rpow Q f
      (memLp_normalizedCubeMeasure_of_memL2On_openCubeSet Q hf)
    simp only [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hs
    have hsq := funext (fun x => pow_two (f x))
    rw [hsq, hs] at hrow'
    exact (sq_le_sq₀ (cubeLpNorm_nonneg Q 2 _) (cubeLpNorm_nonneg Q 2 _)).1
      ((mul_le_mul_iff_right₀ (cubeVolume_pos Q)).mp hrow')

end AnomalousScaling.Block.Potential
