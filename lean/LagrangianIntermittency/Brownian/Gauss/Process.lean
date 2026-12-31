module

public import LagrangianIntermittency.Brownian.Gauss.Unique
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Linear combinations of independent Brownian coordinates

Under `Measure.pi (fun _ ↦ brownianMotion 0)` on `Fin d → ContinuousPath ℝ` (the law behind
SS's `brownianPathLaw`), the process `t ↦ ∑ᵢ cᵢ ωᵢ(a t)` is a centred Gaussian process with
covariance `(∑ᵢ cᵢ²) a min(s, t)`.
-/

public section

open MeasureTheory ProbabilityTheory MarkovProcess
open scoped NNReal

namespace LagrangianIntermittency.Brownian

variable {d : ℕ}

/-- The product of `d` independent Brownian motions started at `0`. -/
noncomputable abbrev llgaussProd (d : ℕ) : Measure (Fin d → ContinuousPath ℝ) :=
  Measure.pi fun _ ↦ brownianMotion 0

private theorem llgauss_iIndepFun_coord :
    iIndepFun (fun (i : Fin d) (ω : Fin d → ContinuousPath ℝ) ↦ ω i) (llgaussProd d) :=
  iIndepFun_pi (X := fun _ ↦ (id : ContinuousPath ℝ → ContinuousPath ℝ)) fun _ ↦ aemeasurable_id

private theorem llgauss_isPreBrownianReal_coord (i : Fin d) :
    IsPreBrownianReal (fun (t : ℝ≥0) (ω : Fin d → ContinuousPath ℝ) ↦ ω i t) (llgaussProd d) := by
  refine ⟨fun I ↦ ?_⟩
  have h := (llgauss_isPreBrownianReal_brownianMotion.hasLaw I)
  exact h.comp (measurePreserving_eval (fun _ : Fin d ↦ brownianMotion 0) i).hasLaw

/-- A linear combination `t ↦ ∑ᵢ cᵢ ωᵢ(a t)` of independent Brownian coordinates is a Gaussian
process. -/
theorem llgauss_isGaussianProcess (c : Fin d → ℝ) (a : ℝ≥0) :
    IsGaussianProcess (fun (t : ℝ≥0) (ω : Fin d → ContinuousPath ℝ) ↦ ∑ i, c i * ω i (a * t))
      (llgaussProd d) := by
  classical
  refine ⟨fun I ↦ ?_⟩
  let J : Finset ℝ≥0 := I.image (a * ·)
  have hJ : ∀ t : I, a * (t : ℝ≥0) ∈ J := fun t ↦ Finset.mem_image_of_mem _ t.2
  let X : Fin d → (Fin d → ContinuousPath ℝ) → (J → ℝ) := fun i ω t ↦ ω i t
  have hX : ∀ i, HasGaussianLaw (X i) (llgaussProd d) := fun i ↦
    (llgauss_isPreBrownianReal_coord i).isGaussianProcess.hasGaussianLaw J
  have hind : iIndepFun X (llgaussProd d) :=
    llgauss_iIndepFun_coord.comp (fun i (v : ContinuousPath ℝ) (t : J) ↦ v t)
      fun i ↦ measurable_pi_iff.2 fun t ↦ ContinuousPath.measurable_coordinateProcess t
  let L : (Fin d → J → ℝ) →ₗ[ℝ] (I → ℝ) :=
    { toFun := fun v t ↦ ∑ i, c i * v i ⟨a * t, hJ t⟩
      map_add' := fun v w ↦ by ext t; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        ext t
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring }
  have := (iIndepFun.hasGaussianLaw hX hind).map_fun L.toContinuousLinearMap
  exact this

private theorem memLp_coord (i : Fin d) (t : ℝ≥0) :
    MemLp (fun ω : Fin d → ContinuousPath ℝ ↦ ω i t) 2 (llgaussProd d) :=
  ((llgauss_isPreBrownianReal_coord i).isGaussianProcess.hasGaussianLaw_eval t).memLp_two

/-- The covariance of `t ↦ ∑ᵢ cᵢ ωᵢ(a t)` is `(∑ᵢ cᵢ²) · a · min(s, t)`. -/
theorem llgauss_covariance_comb (c : Fin d → ℝ) (a s t : ℝ≥0) :
    cov[fun ω : Fin d → ContinuousPath ℝ ↦ ∑ i, c i * ω i (a * s),
        fun ω : Fin d → ContinuousPath ℝ ↦ ∑ i, c i * ω i (a * t); llgaussProd d] =
      (∑ i, c i ^ 2) * ((min (a * s) (a * t) : ℝ≥0) : ℝ) := by
  refine (covariance_fun_sum_fun_sum (X := fun i (ω : Fin d → ContinuousPath ℝ) ↦ c i * ω i (a * s))
    (Y := fun j (ω : Fin d → ContinuousPath ℝ) ↦ c j * ω j (a * t))
    (fun i ↦ (memLp_coord i _).const_mul _) (fun i ↦ (memLp_coord i _).const_mul _)).trans ?_
  have key : ∀ i j : Fin d, cov[fun ω : Fin d → ContinuousPath ℝ ↦ c i * ω i (a * s),
      fun ω : Fin d → ContinuousPath ℝ ↦ c j * ω j (a * t); llgaussProd d] =
      if i = j then c i ^ 2 * ((min (a * s) (a * t) : ℝ≥0) : ℝ) else 0 := by
    intro i j
    rw [covariance_const_mul_left, covariance_const_mul_right]
    split_ifs with h
    · subst h
      rw [(llgauss_isPreBrownianReal_coord i).covariance_fun_eval]
      ring
    · have hind := (llgauss_iIndepFun_coord.indepFun h).comp
        (φ := fun v : ContinuousPath ℝ ↦ v (a * s)) (ψ := fun v : ContinuousPath ℝ ↦ v (a * t))
        (ContinuousPath.measurable_coordinateProcess _)
        (ContinuousPath.measurable_coordinateProcess _)
      have h0 : cov[fun ω : Fin d → ContinuousPath ℝ ↦ ω i (a * s),
          fun ω : Fin d → ContinuousPath ℝ ↦ ω j (a * t); llgaussProd d] = 0 :=
        hind.covariance_eq_zero (memLp_coord i _) (memLp_coord j _)
      rw [h0]
      ring
  simp_rw [key]
  simp [Finset.sum_mul]

/-- The process `t ↦ ∑ᵢ cᵢ ωᵢ(a t)` is centred. -/
theorem llgauss_integral_comb (c : Fin d → ℝ) (a t : ℝ≥0) :
    ∫ ω : Fin d → ContinuousPath ℝ, ∑ i, c i * ω i (a * t) ∂llgaussProd d = 0 := by
  rw [integral_finsetSum _ fun i _ ↦ ((memLp_coord i _).integrable one_le_two).const_mul _]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul]
  have := (llgauss_isPreBrownianReal_coord i).integral_eval (a * t)
  simp [this]

end LagrangianIntermittency.Brownian
