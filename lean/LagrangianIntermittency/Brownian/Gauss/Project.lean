module

public import LagrangianIntermittency.Brownian.Gauss.Process
import Mathlib.Probability.BrownianMotion.Basic

/-!
# The projection of the vector Brownian path on a unit direction

`sections/11-law.tex:77`. SS's `brownianPathLaw ⟨1, _⟩ 0` is the law of the path `t ↦ (Bⁱ_{2t})ᵢ`
with `Bⁱ` independent standard Brownian motions. For a unit vector `e` the path `s ↦ ⟪e, w s⟫ / √2`
is a standard real Brownian motion (`llgauss_project`).
-/

public section

open MeasureTheory ProbabilityTheory MarkovProcess SpontaneousStochasticity.Brown Homogenization
open scoped NNReal

namespace LagrangianIntermittency.Brownian

variable {d : ℕ}

/-- The projected path `s ↦ ⟪e, w s⟫ / √2` of a vector path `w` on a direction `e`. -/
@[expose] noncomputable def projPath (e : Vec d) (w : ContinuousPath (Vec d)) : ContinuousPath ℝ where
  toFun s := vecDot e (w s) / Real.sqrt 2
  continuous_toFun := by
    unfold vecDot
    exact (continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((continuous_apply i).comp w.continuous)).div_const _

/-- Pointwise value of the projected path. -/
@[simp] theorem projPath_apply (e : Vec d) (w : ContinuousPath (Vec d)) (s : ℝ≥0) :
    projPath e w s = vecDot e (w s) / Real.sqrt 2 := rfl

/-- The projection `(e, w) ↦ projPath e w` is jointly continuous. -/
theorem continuous_projPath :
    Continuous (fun p : Vec d × ContinuousPath (Vec d) ↦ projPath p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hev : Continuous (fun x : (Vec d × ContinuousPath (Vec d)) × ℝ≥0 ↦ x.1.2 x.2) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  change Continuous fun x : (Vec d × ContinuousPath (Vec d)) × ℝ≥0 ↦
    vecDot x.1.1 (x.1.2 x.2) / Real.sqrt 2
  unfold vecDot
  exact (continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).mul
      ((continuous_apply i).comp hev)).div_const _

/-- The projection `(e, w) ↦ projPath e w` is jointly measurable. -/
theorem measurable_projPath :
    Measurable (fun p : Vec d × ContinuousPath (Vec d) ↦ projPath p.1 p.2) :=
  continuous_projPath.measurable

private theorem rate_eq : brownianVarianceRate ⟨1, one_pos⟩ = 2 := by
  apply NNReal.eq
  norm_num [brownianVarianceRate]
  rfl

/-- For fixed `e`, the projection `w ↦ projPath e w` is measurable. -/
theorem measurable_projPath_left (e : Vec d) : Measurable (projPath e) :=
  measurable_projPath.comp measurable_prodMk_left

/-- For a unit vector `e` (`|e| = 1`), the projection `w ↦ (s ↦ ⟪e, w s⟫ / √2)` sends
`brownianPathLaw ⟨1, _⟩ 0` to the law `brownianMotion 0` of a standard real Brownian motion. -/
theorem llgauss_project (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    (brownianPathLaw ⟨1, one_pos⟩ (0 : Vec d)).toMeasure.map (projPath e) = brownianMotion 0 := by
  have he2 : vecDot e e = 1 := by
    have h := Book.Ch02.vecNorm_sq_eq_vecNormSq e
    rw [he] at h
    simpa [vecNormSq] using h.symm
  let σ : Set.Ioi (0 : ℝ) := ⟨1, one_pos⟩
  let c : Fin d → ℝ := fun i ↦ e i / Real.sqrt 2
  have hΨ : ∀ (ω : Fin d → ContinuousPath ℝ) (t : ℝ≥0), projPath e (brownianCoordinatePath σ ω) t =
      ∑ i, c i * ω i (brownianVarianceRate σ * t) := fun ω t ↦ by
    simp [projPath_apply, brownianCoordinatePath, vecDot, Finset.sum_div, c, div_mul_eq_mul_div]
  have hZ : IsPreBrownianReal (fun (t : ℝ≥0) (ω : Fin d → ContinuousPath ℝ) ↦
      ∑ i, c i * ω i (brownianVarianceRate σ * t)) (llgaussProd d) := by
    refine (llgauss_isGaussianProcess c _).isPreBrownianReal_of_covariance
      (fun t ↦ llgauss_integral_comb c _ t) fun s t hst ↦ ?_
    have hc : ∑ i, c i ^ 2 = 1 / 2 := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have he2' : ∑ i, e i * e i = 1 := he2
      calc ∑ i, c i ^ 2 = (∑ i, e i * e i) / (Real.sqrt 2 * Real.sqrt 2) := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun i _ ↦ by simp only [c]; ring
        _ = 1 / 2 := by rw [he2', h2]
    rw [llgauss_covariance_comb, hc, rate_eq, min_eq_left (by gcongr)]
    push_cast
    ring
  have hmeas : Measurable (fun ω : Fin d → ContinuousPath ℝ ↦
      projPath e (brownianCoordinatePath σ ω)) :=
    (measurable_projPath_left e).comp (brownianCoordinatePath_continuous σ).measurable
  change ((llgaussProd d).map (brownianCoordinatePath σ)).map (projPath e) = _
  rw [Measure.map_map (measurable_projPath_left e) (brownianCoordinatePath_continuous σ).measurable]
  have : IsProbabilityMeasure ((llgaussProd d).map (projPath e ∘ brownianCoordinatePath σ)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  apply llgauss_eq_brownianMotion
  refine ⟨fun I ↦ ⟨?_, ?_⟩⟩
  · exact (measurable_pi_iff.2 fun t ↦ ContinuousPath.measurable_coordinateProcess _).aemeasurable
  · have hI : Measurable (fun (w : ContinuousPath ℝ) (t : I) ↦ w t) :=
      measurable_pi_iff.2 fun t ↦ ContinuousPath.measurable_coordinateProcess _
    refine (Measure.map_map hI hmeas).trans ?_
    convert (hZ.hasLaw I).map_eq using 2
    funext ω t
    exact hΨ ω t

/-- A nonzero vector has nonzero Euclidean norm. -/
theorem llgauss_vecNorm_ne_zero {x : Vec d} (hx : x ≠ 0) : Book.Ch02.vecNorm x ≠ 0 := by
  intro h
  apply hx
  have h0 := norm_eq_zero.1 h
  simpa using h0

/-- The Euclidean norm of a vector is continuous. -/
theorem llgauss_continuous_vecNorm : Continuous (fun x : Vec d ↦ Book.Ch02.vecNorm x) :=
  continuous_norm.comp (PiLp.continuous_toLp 2 _)

/-- The normalisation `F/|F|` of a nonzero vector is a unit vector. -/
theorem llgauss_vecNorm_inv_smul {x : Vec d} (hx : x ≠ 0) :
    Book.Ch02.vecNorm ((Book.Ch02.vecNorm x)⁻¹ • x) = 1 := by
  have h0 := llgauss_vecNorm_ne_zero hx
  have h1 : Book.Ch02.vecNorm ((Book.Ch02.vecNorm x)⁻¹ • x) ^ 2 = 1 := by
    rw [Book.Ch02.vecNorm_sq_eq_vecNormSq]
    have : vecNormSq ((Book.Ch02.vecNorm x)⁻¹ • x) = ((Book.Ch02.vecNorm x)⁻¹) ^ 2 * vecNormSq x := by
      simp only [vecNormSq, vecDot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this, ← Book.Ch02.vecNorm_sq_eq_vecNormSq, ← mul_pow, inv_mul_cancel₀ h0, one_pow]
  have h2 := Book.Ch02.vecNorm_nonneg ((Book.Ch02.vecNorm x)⁻¹ • x)
  nlinarith


end LagrangianIntermittency.Brownian
