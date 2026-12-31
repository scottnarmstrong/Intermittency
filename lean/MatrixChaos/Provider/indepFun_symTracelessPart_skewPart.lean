module

public import MatrixChaos.Frozen.Defs.symTracelessPart
public import MatrixChaos.Frozen.Defs.skewPart
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import MatrixChaos.Common.Gaussian.Law
import MatrixChaos.Tensor.Gaussian.LinearImage
import MatrixChaos.Tensor.Gaussian.SecondMoments

/-! Proof of `MatrixChaos.indepFun_symTracelessPart_skewPart`: `(S_G, Ω_G)` is jointly Gaussian,
centred and uncorrelated. Since `tr G = 0` almost surely, the entries of `S_G` are those of
`(G + Gᵗ)/2`, and the cross covariances cancel by the transpose symmetry of `𝖢`. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

theorem indepFun_symTracelessPart_skewPart (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (_hS : 0 ≤ σS2)
    (_hΩ : 0 ≤ σΩ2) (hG : HasGaussianLaw G P) (hcov : HasCov P G (isoTensor d σS2 σΩ2)) :
    IndepFun (fun ω => symTracelessPart (G ω)) (fun ω => skewPart (G ω)) P := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have htr := Tensor.trace_ae_eq_zero_of_hasCov_isoTensor hd hcov
  have hS' : ∀ a b, (fun ω => symTracelessPart (G ω) a b) =ᵐ[P]
      fun ω => (G ω a b + G ω b a) / 2 := fun a b => by
    filter_upwards [htr] with ω hω
    simp only [symTracelessPart, hω, zero_div, zero_smul, sub_zero, Matrix.smul_apply,
      Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  have hΩ' : ∀ a b ω, skewPart (G ω) a b = (G ω a b - G ω b a) / 2 := fun a b ω => by
    simp only [skewPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
    ring
  have hint : ∀ a b, Integrable (fun ω => G ω a b) P := fun a b =>
    (hcov.1 a b).1.integrable one_le_two
  refine Gaussian.indepFun_of_cross_cov_eq_zero
    (Tensor.hasGaussianLaw_linearMap_matrix hG
      (Tensor.symTracelessPartLinear.prod Tensor.skewPartLinear)) (fun a b => ?_)
    (fun a b => ?_) (fun a b a' b' => ?_)
  · rw [integral_congr_ae (hS' a b), integral_div, integral_add (hint a b) (hint b a),
      (hcov.1 a b).2, (hcov.1 b a).2, add_zero, zero_div]
  · simp_rw [hΩ']
    rw [integral_div, integral_sub (hint a b) (hint b a), (hcov.1 a b).2, (hcov.1 b a).2,
      sub_zero, zero_div]
  · have hprod : (fun ω => symTracelessPart (G ω) a b * skewPart (G ω) a' b') =ᵐ[P]
        fun ω => (G ω a b * G ω a' b' - G ω a b * G ω b' a'
          + (G ω b a * G ω a' b' - G ω b a * G ω b' a')) / 4 := by
      filter_upwards [hS' a b] with ω hω
      rw [hω, hΩ']
      ring
    have h2 := Tensor.integrable_entry_mul_of_hasCov hcov
    rw [integral_congr_ae hprod, integral_div,
      integral_add ((h2 a b a' b').sub' (h2 a b b' a')) ((h2 b a a' b').sub' (h2 b a b' a')),
      integral_sub (h2 a b a' b') (h2 a b b' a'), integral_sub (h2 b a a' b') (h2 b a b' a')]
    simp only [Tensor.integral_entry_mul_of_hasCov hcov, isoTensor, eq_comm]
    ring

end MatrixChaos.Provider
