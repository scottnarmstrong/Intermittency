module

public import MatrixChaos.Frozen.Defs.matrixIntegral
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import MatrixChaos.Frozen.Defs.tensorC
public import MatrixChaos.Frozen.Defs.tensorH
public import MatrixChaos.Frozen.Defs.tensorB
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Tensor.Algebra.Contract
import MatrixChaos.Tensor.Gaussian.SecondMoments

/-! Proof of `MatrixChaos.moments_of_hasCov_isoTensor` (`sections/06-pf-brownian.tex:4`): the matrix
moments are index contractions of `𝖢`, and the two vector moments are read off `E[(Ge) ⊗ (Ge)]`. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → Matrix (Fin d) (Fin d) ℝ}

theorem moments_of_hasCov_isoTensor (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (_hS : 0 ≤ σS2) (_hΩ : 0 ≤ σΩ2)
    (hcov : HasCov P G (isoTensor d σS2 σΩ2)) :
    matrixIntegral P (fun ω => G ω * G ω) = tensorH σS2 σΩ2 • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    matrixIntegral P (fun ω => (G ω)ᵀ * G ω) = tensorC σS2 σΩ2 • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    matrixIntegral P (fun ω => G ω * (G ω)ᵀ) = tensorC σS2 σΩ2 • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
    ∀ e : Fin d → ℝ, e ⬝ᵥ e = 1 →
      ∫ ω, (e ⬝ᵥ (G ω *ᵥ e)) ^ 2 ∂P = tensorB d σS2 ∧
      ∫ ω, (G ω *ᵥ e) ⬝ᵥ (G ω *ᵥ e) ∂P = tensorC σS2 σΩ2 := by
  have _ : IsProbabilityMeasure P := inferInstance
  have h0 : (d : ℝ) ≠ 0 := by positivity
  have h1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    exact sub_ne_zero.2 (by linarith)
  have h2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hsum : ∀ a b c e : Fin d → Fin d,
      ∫ ω, ∑ n, G ω (a n) (b n) * G ω (c n) (e n) ∂P =
        ∑ n, isoTensor d σS2 σΩ2 (a n) (b n) (c n) (e n) := fun a b c e => by
    rw [integral_finsetSum _ fun n _ => Tensor.integrable_entry_mul_of_hasCov hcov _ _ _ _]
    simp only [Tensor.integral_entry_mul_of_hasCov hcov]
  refine ⟨?_, ?_, ?_, fun e he => ?_⟩
  · ext i l
    refine (hsum (fun _ => i) id id (fun _ => l)).trans ?_
    simp [Tensor.sum_isoTensor_ijjl hd, Matrix.one_apply]
  · ext j l
    refine (hsum id (fun _ => j) id (fun _ => l)).trans ?_
    simp [Tensor.sum_isoTensor_ijil hd, Matrix.one_apply]
  · ext i k
    refine (hsum (fun _ => i) id (fun _ => k) id).trans ?_
    simp [Tensor.sum_isoTensor_ijkj hd, Matrix.one_apply]
  have hM := Tensor.matrixIntegral_vecMulVec_of_hasCov_isoTensor hcov e
  have hentry : ∀ i k, ∫ ω, (G ω *ᵥ e) i * (G ω *ᵥ e) k ∂P =
      (lambdaS d σS2 + lambdaOmega d σΩ2) / 2 * (if i = k then 1 else 0)
        + ((lambdaS d σS2 - lambdaOmega d σΩ2) / 2 - lambdaS d σS2 / d) * (e i * e k) := by
    intro i k
    have := congrFun (congrFun hM i) k
    simpa only [matrixIntegral, of_apply, vecMulVec_apply, he, mul_one, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] using this
  have hint : ∀ i k, Integrable (fun ω => (G ω *ᵥ e) i * (G ω *ᵥ e) k) P := fun i k =>
    (Tensor.memLp_mulVec_of_hasCov hcov e i).integrable_mul
      (Tensor.memLp_mulVec_of_hasCov hcov e k)
  have he' : ∑ i, e i * e i = 1 := he
  constructor
  · have hexp : ∀ ω, (e ⬝ᵥ (G ω *ᵥ e)) ^ 2 =
        ∑ i, ∑ k, e i * e k * ((G ω *ᵥ e) i * (G ω *ᵥ e) k) := fun ω => by
      rw [sq, dotProduct, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => (hint i k).const_mul _]
    simp_rw [integral_finsetSum _ fun k _ => (hint _ k).const_mul _, integral_const_mul, hentry]
    have hrow : ∀ i, ∑ k, e i * e k *
        ((lambdaS d σS2 + lambdaOmega d σΩ2) / 2 * (if i = k then 1 else 0)
          + ((lambdaS d σS2 - lambdaOmega d σΩ2) / 2 - lambdaS d σS2 / d) * (e i * e k)) =
        (lambdaS d σS2 - lambdaS d σS2 / d) * (e i * e i) := fun i => by
      have hterm : ∀ k, e i * e k *
          ((lambdaS d σS2 + lambdaOmega d σΩ2) / 2 * (if i = k then 1 else 0)
            + ((lambdaS d σS2 - lambdaOmega d σΩ2) / 2 - lambdaS d σS2 / d) * (e i * e k)) =
          (if i = k then (lambdaS d σS2 + lambdaOmega d σΩ2) / 2 * (e i * e i) else 0)
            + ((lambdaS d σS2 - lambdaOmega d σΩ2) / 2 - lambdaS d σS2 / d) * (e i * e i)
              * (e k * e k) := fun k => by
        split_ifs with h
        · subst h
          ring
        · ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.mul_sum, he']
      ring
    simp_rw [hrow, ← Finset.mul_sum, he', tensorB, lambdaS]
    field_simp
  · simp only [dotProduct]
    rw [integral_finsetSum _ fun i _ => hint i i]
    simp only [hentry, ite_true, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, he',
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, tensorC, lambdaS,
      lambdaOmega]
    field_simp
    ring

end MatrixChaos.Provider
