module

public import MatrixChaos.Triadic.Mart.Exponential
public import MatrixChaos.Frozen.Defs.matrixIntegral
public import Mathlib.LinearAlgebra.UnitaryGroup
import MatrixChaos.Common.Gaussian.Isotropy
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Scalar expectations from orthogonal invariance -/

public section

open MeasureTheory ProbabilityTheory Matrix NormedSpace
open scoped ENNReal

namespace MatrixChaos.Triadic

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Orthogonal conjugation as a continuous linear map. -/
@[expose] def orthogonalConj (R : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ where
  toLinearMap := (LinearMap.mulRight ℝ Rᵀ).comp (LinearMap.mulLeft ℝ R)
  cont := (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const

/-- The covariance tensor is linear under a common rescaling of its two parameters. -/
theorem isoTensor_scale (a s o : ℝ) (i j k l : Fin d) :
    isoTensor d (a * s) (a * o) i j k l = isoTensor d s o i j k l * a := by
  simp only [isoTensor, lambdaS, lambdaOmega, div_eq_mul_inv]
  ring

/-- The exponential respects orthogonal conjugation. -/
theorem matrixExp_orthogonalConj {R A : Matrix (Fin d) (Fin d) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    exp (R * A * Rᵀ) = R * exp A * Rᵀ := by
  let U : (Matrix (Fin d) (Fin d) ℝ)ˣ :=
    ⟨R, Rᵀ, (Matrix.mem_orthogonalGroup_iff _ _).1 hR, (Matrix.mem_orthogonalGroup_iff' _ _).1 hR⟩
  exact Matrix.exp_units_conj U A

/-- Integrating an orthogonally invariant matrix law gives a scalar matrix. -/
theorem matrixIntegral_eq_trace_smul_one_of_orthogonal [Nonempty (Fin d)]
    {G : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hint : ∀ i j, Integrable (fun ω => G ω i j) P)
    (hinv : ∀ R ∈ Matrix.orthogonalGroup (Fin d) ℝ, IdentDistrib (fun ω => R * G ω * Rᵀ) G P P) :
    matrixIntegral P G = ((d : ℝ)⁻¹ * ∫ ω, (G ω).trace ∂P) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  let M := matrixIntegral P G
  have heq (R : Matrix (Fin d) (Fin d) ℝ) (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
      (i j : Fin d) :
      (∫ ω, (R * G ω * Rᵀ) i j ∂P) = M i j :=
    ((hinv R hR).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))).integral_eq
  have hzero (i j : Fin d) (hij : i ≠ j) : M i j = 0 := by
    let s (k : Fin d) : ℝ := if k = i then -1 else 1
    have hR : diagonal s ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal',
        ← Matrix.diagonal_one]
      congr 1
      funext k
      by_cases hk : k = i <;> simp [s, hk]
    have h := heq (diagonal s) hR i j
    simp only [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      s, ite_eq_right hij.symm, ite_true, neg_one_mul, mul_one, integral_neg] at h
    change -(M i j) = M i j at h
    linarith
  have hdiag (i j : Fin d) : M i i = M j j := by
    let σ := Equiv.swap i j
    have hR : σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
      simp
    have h := heq (σ.permMatrix ℝ) hR i i
    rw [Matrix.transpose_permMatrix] at h
    simp only [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv,
      PEquiv.toMatrix_toPEquiv_mul, Equiv.Perm.inv_def, Equiv.symm_symm, Matrix.submatrix_apply,
      id_eq, σ, Equiv.swap_apply_left] at h
    exact h.symm
  have htrace (i : Fin d) : (∫ ω, (G ω).trace ∂P) = d * M i i := by
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [integral_finsetSum _ (fun j _ => hint j j)]
    change (∑ j, M j j) = _
    simp_rw [hdiag _ i]
    simp
  ext i j
  change M i j = _
  rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst j
    rw [Matrix.one_apply_eq, mul_one, htrace, ← mul_assoc, inv_mul_cancel₀, one_mul]
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  · rw [Matrix.one_apply_ne hij, mul_zero, hzero i j hij]

/-- The covariance of each triadic field value is the isotropic tensor scaled by the kernel at zero. -/
theorem hasCov_triadicNoise_eval
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    HasCov P (fun ω => X k ω x) (isoTensor d (k₀ 0 * σS2) (k₀ 0 * σΩ2)) := by
  have hg : HasGaussianLaw (E := Fin d → Fin d → ℝ) (fun ω => X k ω x) P :=
    hasGaussianLaw_triadicNoise_eval hX k x
  refine ⟨fun i j => ⟨?_, hX.centred k x i j⟩, ?_⟩
  · exact (hg.map_of_measurable (ContinuousLinearMap.proj j ∘L ContinuousLinearMap.proj i)
        ((measurable_pi_apply j).comp (measurable_pi_apply i))).memLp_two
  · funext i j a b
    simpa only [covTensor, isoTensor_scale, sub_self, smul_zero] using hX.cov k x x i j a b

/-- Each marginal Gaussian matrix law is invariant under orthogonal conjugation. -/
theorem identDistrib_triadicNoise_conj [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (k : ℕ) (x : EuclideanSpace ℝ (Fin d))
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) :
    IdentDistrib (fun ω => R * X k ω x * Rᵀ) (fun ω => X k ω x) P P := by
  have hG := hasGaussianLaw_triadicNoise_eval hX k x
  have hCov := hasCov_triadicNoise_eval hX k x
  have hRlaw : HasGaussianLaw (fun ω => R * X k ω x * Rᵀ) P := by
    have h := hG.map_of_measurable (orthogonalConj R) (orthogonalConj R).continuous.measurable
    have he : (orthogonalConj R) ∘ (fun ω => X k ω x) = fun ω => R * X k ω x * Rᵀ := by
      funext ω
      rfl
    exact he ▸ h
  exact Gaussian.identDistrib_of_hasCov hRlaw hG (hCov.conj_isoTensor hd hR) hCov

/-- Every exponential factor of the triadic field has expectation equal to its trace mean
times the identity. -/
theorem matrixIntegral_triadicNoise_exp [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (β : ℝ) (k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    matrixIntegral P (fun ω => exp (β • X k ω x)) =
      mBeta P X β • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hG := hasGaussianLaw_triadicNoise_eval hX k x
  rw [matrixIntegral_eq_trace_smul_one_of_orthogonal
    (fun i j => (memLp_gaussianExp_entry hG β i j ENNReal.one_ne_top).integrable le_rfl)]
  · unfold mBeta
    have ht : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ => A.trace) := by
      exact continuous_finsetSum _ fun i _ => continuous_id.matrix_elem i i
    have hh := ((identDistrib_triadicNoise_eval hX k x).comp
      (ht.comp (continuous_matrixExp.comp (continuous_id.const_smul β))).measurable).integral_eq
    change (∫ ω, (exp (β • X k ω x)).trace ∂P) =
      (∫ ω, (exp (β • X 0 ω 0)).trace ∂P) at hh
    rw [hh]
  · intro R hR
    have h := (identDistrib_triadicNoise_conj hd hX k x hR).comp
      (continuous_matrixExp.comp (continuous_id.const_smul β)).measurable
    change IdentDistrib (fun ω => exp (β • (R * X k ω x * Rᵀ)))
      (fun ω => exp (β • X k ω x)) P P at h
    have he (ω : Ω) : exp (β • (R * X k ω x * Rᵀ)) = R * exp (β • X k ω x) * Rᵀ := by
      simpa only [Matrix.mul_smul, Matrix.smul_mul] using
        (matrixExp_orthogonalConj (A := β • X k ω x) hR)
    simpa only [he] using h

end MatrixChaos.Triadic
