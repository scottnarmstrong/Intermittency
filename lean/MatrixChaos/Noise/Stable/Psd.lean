module

public import MatrixChaos.Noise.CLT.CharFun
import MatrixChaos.Common.Radon.Basic

/-! # The mixture covariance `noiseCov` is positive semidefinite and `ρ_t → ∞`

`sections/10-pf-noise.tex:34–36` (Step 1). `noiseCov` is the covariance of a centred Gaussian given
`𝓕_∞`; this is the hypothesis `S ω ⪰ 0` of the stable convergence criterion. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma stable_frob_gram_nonneg (Φ B : Matrix (Fin d) (Fin d) ℝ) (hB : B.PosSemidef) :
    0 ≤ frob (Φᵀ * Φ) B := by
  have h := (hB.mul_mul_conjTranspose_same Φ).trace_nonneg
  simp only [conjTranspose_eq_transpose_of_trivial] at h
  rw [frob, transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact h

/-- `noiseCov` is positive semidefinite when `c_{γ,k₀} ≥ 0`. -/
theorem stable_posSemidef_noiseCov {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {dens : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hν : IsSymPosRadon ν dens)
    {m : ℕ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hfc : ∀ a, Continuous (f a))
    (hfs : ∀ a, HasCompactSupport (f a)) {γ : ℝ} (hγ : 0 ≤ noiseConst d γ k₀) :
    (noiseCov d γ k₀ f ν dens).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg (IsHermitian.ext fun p q => ?_) fun u => ?_
  · simp only [noiseCov, Matrix.of_apply, star_trivial]
    by_cases h : p.2.1 = q.2.1
    · simp only [h, ite_true]
      congr 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have := (hν.posSemidef x).1.apply p.2.2 q.2.2
      simp only [star_trivial] at this
      simp only [mul_comm (f q.1 x), this]
    · simp [h, Ne.symm h]
  · have := quadForm_noiseCov (k₀ := k₀) hν hfc hfs (WithLp.toLp 2 u) γ
    simp only [star_trivial] at this ⊢
    rw [this]
    exact mul_nonneg (div_nonneg hγ (Nat.cast_nonneg _)) (integral_nonneg fun x =>
      stable_frob_gram_nonneg _ _ (hν.posSemidef x))

end MatrixChaos.Noise
