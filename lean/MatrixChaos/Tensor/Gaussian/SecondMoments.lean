module

public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import MatrixChaos.Frozen.Defs.matrixIntegral
import Mathlib.MeasureTheory.Function.L2Space
import MatrixChaos.Tensor.Algebra.Contract

/-! # Second moments of a random matrix with a given covariance

Integrability and values of the entry products of a matrix with covariance `T`
(`sections/01-statements.tex:10`). For an isotropic covariance: the trace vanishes, and the matrix
`E[(Ge) ⊗ (Ge)]`, which gives both Lemma 2.2(ii) and (e.chat.column). -/

public section

open MeasureTheory Matrix

namespace MatrixChaos.Tensor

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : Ω → Matrix (Fin d) (Fin d) ℝ} {T : Fin d → Fin d → Fin d → Fin d → ℝ}

theorem integrable_entry_mul_of_hasCov (h : HasCov P G T) (i j k l : Fin d) :
    Integrable (fun ω => G ω i j * G ω k l) P :=
  (h.1 i j).1.integrable_mul (h.1 k l).1

theorem integral_entry_mul_of_hasCov (h : HasCov P G T) (i j k l : Fin d) :
    ∫ ω, G ω i j * G ω k l ∂P = T i j k l :=
  congrFun (congrFun (congrFun (congrFun h.2 i) j) k) l

theorem memLp_mulVec_of_hasCov (h : HasCov P G T) (e : Fin d → ℝ) (i : Fin d) :
    MemLp (fun ω => (G ω *ᵥ e) i) 2 P :=
  memLp_finsetSum Finset.univ fun j _ => (h.1 i j).1.mul_const (e j)

/-- A matrix with covariance `𝖢(σ_S², σ_Ω²)` has trace zero almost surely: `E[(tr G)²]` is the
contraction `∑_{i,k} 𝖢_iikk`, which vanishes. -/
theorem trace_ae_eq_zero_of_hasCov_isoTensor (hd : 2 ≤ d) {σS2 σΩ2 : ℝ}
    (hcov : HasCov P G (isoTensor d σS2 σΩ2)) : ∀ᵐ ω ∂P, (G ω).trace = 0 := by
  have hsq : ∀ ω, (G ω).trace ^ 2 = ∑ k, ∑ i, G ω i i * G ω k k := fun ω => by
    simp only [sq, Matrix.trace, Matrix.diag_apply, Finset.sum_mul_sum]
    exact Finset.sum_comm
  have hint : ∀ k i : Fin d, Integrable (fun ω => G ω i i * G ω k k) P := fun k i =>
    integrable_entry_mul_of_hasCov hcov i i k k
  have hI : Integrable (fun ω => (G ω).trace ^ 2) P := by
    simp_rw [hsq]
    exact integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => hint k i
  have h0 : ∫ ω, (G ω).trace ^ 2 ∂P = 0 := by
    simp_rw [hsq]
    rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun i _ => hint k i]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [integral_finsetSum _ fun i _ => hint k i]
    simp_rw [integral_entry_mul_of_hasCov hcov]
    exact sum_isoTensor_iikl hd σS2 σΩ2 k k
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _) hI).1 h0] with ω hω
  exact pow_eq_zero_iff two_ne_zero |>.1 hω

/-- `E[(Ge) ⊗ (Ge)]` for a matrix with covariance `𝖢(σ_S², σ_Ω²)`. -/
theorem matrixIntegral_vecMulVec_of_hasCov_isoTensor {σS2 σΩ2 : ℝ}
    (h : HasCov P G (isoTensor d σS2 σΩ2)) (e : Fin d → ℝ) :
    matrixIntegral P (fun ω => vecMulVec (G ω *ᵥ e) (G ω *ᵥ e)) =
      ((lambdaS d σS2 + lambdaOmega d σΩ2) / 2 * (e ⬝ᵥ e)) • (1 : Matrix (Fin d) (Fin d) ℝ)
        + ((lambdaS d σS2 - lambdaOmega d σΩ2) / 2 - lambdaS d σS2 / d) • vecMulVec e e := by
  ext i k
  have hexp : ∀ ω, (G ω *ᵥ e) i * (G ω *ᵥ e) k =
      ∑ j, ∑ l, e j * e l * (G ω i j * G ω k l) := by
    intro ω
    simp only [mulVec, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have hint : ∀ j l, Integrable (fun ω => e j * e l * (G ω i j * G ω k l)) P := fun j l =>
    (integrable_entry_mul_of_hasCov h i j k l).const_mul _
  have hsum : ∫ ω, (G ω *ᵥ e) i * (G ω *ᵥ e) k ∂P =
      ∑ j, ∑ l, e j * e l * isoTensor d σS2 σΩ2 i j k l := by
    simp_rw [hexp]
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => hint j l]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun l _ => hint j l]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul, integral_entry_mul_of_hasCov h]
  change ∫ ω, (G ω *ᵥ e) i * (G ω *ᵥ e) k ∂P = _
  rw [hsum]
  simp only [isoTensor, mul_add, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.mem_univ, ite_true, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, vecMulVec_apply, smul_eq_mul, dotProduct]
  split_ifs with hik
  · subst hik
    simp only [← Finset.sum_mul]
    ring
  · ring

end MatrixChaos.Tensor
