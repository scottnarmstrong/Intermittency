module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.compSigma0Sq
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.LinearAlgebra.Matrix.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Proof of `MatrixChaos.IsIsotropicDivFreeCov.apply_zero` (`Q 0 = σ₀² Id`, `σ₀² > 0`): the origin covariance
is invariant under permutation and sign-flip matrices by isotropy, hence scalar, and it is positive because
`ψ ≡ 0` would contradict the normalization of `Dψ(0)`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter

namespace MatrixChaos.Provider

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {ψ : Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem covariance_origin_orthogonal (hiso : IsIsotropicField P ψ)
    (hcov : ∀ z i k, Q z i k = ∫ ω, ψ ω z i * ψ ω 0 k ∂P)
    (R : Matrix (Fin d) (Fin d) ℝ) (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (i k : Fin d) :
    (∫ ω, (R *ᵥ ψ ω 0) i * (R *ᵥ ψ ω 0) k ∂P) = Q 0 i k := by
  rw [hcov]
  have h := ((hiso R hR).comp
    (u := fun f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ => f 0 i * f 0 k)
    (by fun_prop)).integral_eq
  simpa only [Function.comp_apply, map_zero] using h

private theorem covariance_origin_scalar (a : Fin d) (hiso : IsIsotropicField P ψ)
    (hcov : ∀ z i k, Q z i k = ∫ ω, ψ ω z i * ψ ω 0 k ∂P) :
    Q 0 = Q 0 a a • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  classical
  ext i k
  rw [Matrix.smul_apply]
  by_cases hik : i = k
  · subst k
    simp only [Matrix.one_apply_eq, smul_eq_mul, mul_one]
    let σ := Equiv.swap a i
    have hR : σ.permMatrix ℝ ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul]
      simp
    have h := covariance_origin_orthogonal hiso hcov _ hR a a
    simpa only [Matrix.permMatrix_mulVec, Function.comp_apply, σ, Equiv.swap_apply_left, ← hcov] using h
  · simp only [Matrix.one_apply_ne hik, smul_zero]
    let s (m : Fin d) : ℝ := if m = i then -1 else 1
    have hR : Matrix.diagonal s ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal',
        ← Matrix.diagonal_one]
      congr 1
      funext m
      by_cases hm : m = i <;> simp [s, hm]
    have h := covariance_origin_orthogonal hiso hcov _ hR i k
    simp only [Matrix.mulVec_diagonal, s, ite_true, ite_eq_right (Ne.symm hik), one_mul,
      neg_mul, integral_neg, ← hcov] at h
    linarith only [h]

private theorem covariance_origin_pos (a : Fin d)
    (hg : IsGaussianProcess (fun x ω => ψ ω x) P) (hstat : IsStationaryField P ψ)
    (hs : ∀ ω, ContDiff ℝ (⊤ : ℕ∞) (ψ ω))
    (hcov : ∀ z i k, Q z i k = ∫ ω, ψ ω z i * ψ ω 0 k ∂P)
    (hnorm : ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
      ∫ ω, (jacobian (ψ ω) 0 *ᵥ e) ⬝ᵥ (jacobian (ψ ω) 0 *ᵥ e) ∂P = 1)
    (hscalar : Q 0 = Q 0 a a • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    0 < Q 0 a a := by
  classical
  have hmoment (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
      (∫ ω, ψ ω x i * ψ ω x i ∂P) = Q 0 a a := by
    have h := ((hstat x).comp
      (u := fun f : EuclideanSpace ℝ (Fin d) → Fin d → ℝ => f 0 i * f 0 i)
      (by fun_prop)).integral_eq
    simp only [Function.comp_apply, zero_add, ← hcov] at h
    rw [h, show Q 0 i i = Q 0 a a from by
      simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] using
        congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i i) hscalar]
  have hn : 0 ≤ Q 0 a a := by
    rw [← hmoment 0 a]
    exact integral_nonneg fun ω => mul_self_nonneg (ψ ω 0 a)
  refine lt_of_le_of_ne hn (fun hz => ?_)
  have hae (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ∀ᵐ ω ∂P, ψ ω x i = 0 := by
    have hL : MemLp (fun ω => ψ ω x i) 2 P :=
      ((hg.hasGaussianLaw_eval x).map (ContinuousLinearMap.proj i)).memLp_two
    have h := (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg (ψ ω x i))
      (hL.integrable_mul hL)).mp ((hmoment x i).trans hz.symm)
    exact h.mono fun ω hω => mul_self_eq_zero.mp hω
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin d))
  let : Countable S := hSc.to_subtype
  have hvanish : ∀ᵐ ω ∂P, ψ ω = 0 := by
    have hgrid : ∀ᵐ ω ∂P, ∀ x : S, ∀ i, ψ ω x i = 0 :=
      ae_all_iff.mpr fun x => ae_all_iff.mpr (hae x)
    filter_upwards [hgrid] with ω hω
    exact Continuous.ext_on hSd (hs ω).continuous continuous_const fun x hx => funext (hω ⟨x, hx⟩)
  let e : Fin d → ℝ := Pi.single a 1
  have he : e ⬝ᵥ e = 1 := by simp [e]
  have hzero :
      (fun ω => (jacobian (ψ ω) 0 *ᵥ e) ⬝ᵥ (jacobian (ψ ω) 0 *ᵥ e)) =ᵐ[P] 0 := by
    filter_upwards [hvanish] with ω hω
    have hJ : jacobian (ψ ω) 0 = 0 := by
      rw [hω]
      ext i j
      simp [jacobian]
    simp [hJ]
  have h := hnorm e he
  rw [integral_congr_ae hzero] at h
  exact zero_ne_one (by simpa only [Pi.zero_apply, integral_zero] using h)

/-- The covariance at the origin is a positive scalar multiple of the identity. -/
theorem IsIsotropicDivFreeCov.apply_zero (hd : 2 ≤ d)
    {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hQ : IsIsotropicDivFreeCov Q) :
    Q 0 = compSigma0Sq Q • (1 : Matrix (Fin d) (Fin d) ℝ) ∧ 0 < compSigma0Sq Q := by
  obtain ⟨⟨Ω, mΩ, P, ψ, _, hg, _, hstat, hiso, hs, _, hcov, hnorm⟩, _⟩ := hQ
  let a : Fin d := ⟨0, by omega⟩
  have hs₀ := covariance_origin_scalar a hiso hcov
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hc : compSigma0Sq Q = Q 0 a a := by
    have ht := congrArg Matrix.trace hs₀
    rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at ht
    rw [compSigma0Sq, ht, mul_div_cancel_right₀ _ hd₀]
  rw [hc]
  exact ⟨hs₀, covariance_origin_pos a hg hstat hs hcov hnorm hs₀⟩

end MatrixChaos.Provider
