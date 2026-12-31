module

public import MatrixChaos.Frozen.Defs.IsSlBrownian
import MatrixChaos.Brownian.Exist.Scalar
import MatrixChaos.Common.Gaussian.Isotropy
import MatrixChaos.Tensor.Algebra.Contract
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! Proof of `MatrixChaos.exists_isSlBrownian` (`sections/01-statements.tex:77`):
`G_t = ∑_a w_a(t) M_a`, where the `w_a` are independent standard Brownian motions and the `M_a` are
the columns of the positive semidefinite square root of `𝖢` viewed as a `d² × d²` matrix. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal MatrixOrder

namespace MatrixChaos.Provider

variable {d : ℕ}

/-- A covariance tensor is a finite sum of squares `∑_a M_a ⊗ M_a`. -/
private theorem exists_sum_mul_eq_of_isCovTensor {T : Fin d → Fin d → Fin d → Fin d → ℝ}
    (hT : Gaussian.IsCovTensor T) :
    ∃ M : Fin d × Fin d → Fin d → Fin d → ℝ, ∀ i j k l, ∑ a, M a i j * M a k l = T i j k l := by
  let A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ := Matrix.of fun p q => T p.1 p.2 q.1 q.2
  have hA : A.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext p q
      simp [A, hT.1 q.1 q.2]
    · refine (hT.2 (Matrix.of fun i j => x (i, j))).trans_eq ?_
      simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum, Fintype.sum_prod_type, A,
        of_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hsym : (CFC.sqrt A)ᵀ = CFC.sqrt A := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg A).posSemidef.isHermitian
  refine ⟨fun a i j => CFC.sqrt A (i, j) a, fun i j k l => ?_⟩
  have h := congrFun (congrFun (CFC.sqrt_mul_sqrt_self A hA.nonneg) (i, j)) (k, l)
  rw [mul_apply] at h
  refine (Finset.sum_congr rfl fun a _ => ?_).trans h
  rw [← congrFun (congrFun hsym a) (k, l), transpose_apply]

theorem exists_isSlBrownian (hd : 2 ≤ d) {σS2 σΩ2 : ℝ} (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (G : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ),
      IsProbabilityMeasure P ∧ IsSlBrownian P G σS2 σΩ2 := by
  obtain ⟨M, hM⟩ := exists_sum_mul_eq_of_isCovTensor (Gaussian.isCovTensor_isoTensor hd hS hΩ)
  have htr (a : Fin d × Fin d) : ∑ i, M a i i = 0 := by
    have h0 : ∑ b, (∑ i, M b i i) ^ 2 = 0 := by
      have h : ∑ b, (∑ i, M b i i) ^ 2 = ∑ k, ∑ i, ∑ b, M b i i * M b k k := by
        simp_rw [sq, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
      simp_rw [h, hM, Tensor.sum_isoTensor_iikl hd, Finset.sum_const_zero]
    exact pow_eq_zero_iff two_ne_zero |>.1 <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h0 a (Finset.mem_univ a)
  obtain ⟨Ω, mΩ, P, w, hP, hwm, hwc, hw, hw0, hwcov⟩ :=
    Brownian.exists_brownian_family (Fin d × Fin d)
  have hwL (a t) : MemLp (w a t) 2 P := (hw.hasGaussianLaw_eval (a, t)).memLp_two
  -- The process, first with values in the normed space `Fin d → Fin d → ℝ`.
  let X (t : ℝ≥0) (ω : Ω) : Fin d → Fin d → ℝ := ∑ a, w a t ω • M a
  have hX (t ω i j) : X t ω i j = ∑ a, w a t ω * M a i j := by
    simp [X, Finset.sum_apply]
  have hXg : IsGaussianProcess X P := by
    classical
    refine hw.of_isGaussianProcess fun t =>
      ⟨Finset.univ.image fun a => (a, t),
        ∑ a, (ContinuousLinearMap.proj (R := ℝ) ⟨(a, t), by simp⟩).smulRight (M a), fun ω => ?_⟩
    simp [X]
  have hXind : HasIndepIncrements X P := by
    intro n t ht
    refine hXg.hasGaussianLaw_increments.iIndepFun_of_covariance_strongDual
      fun i j hij L₁ L₂ => ?_
    wlog hlt : i < j generalizing i j L₁ L₂
    · rw [covariance_comm]
      exact this j i hij.symm L₂ L₁ (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    let Δ (a : Fin d × Fin d) (k : Fin n) (ω : Ω) := w a (t k.succ) ω - w a (t k.castSucc) ω
    have hΔ (a k) : MemLp (Δ a k) 2 P := (hwL _ _).sub (hwL _ _)
    have hL (L : StrongDual ℝ (Fin d → Fin d → ℝ)) (k : Fin n) :
        L ∘ (fun ω => X (t k.succ) ω - X (t k.castSucc) ω) =
          fun ω => ∑ a, Δ a k ω * L (M a) := by
      funext ω
      simp [X, Δ, sub_mul]
    have h₁ : t i.castSucc ≤ t i.succ := ht i.castSucc_le_succ
    have h₂ : t i.succ ≤ t j.castSucc := ht (Fin.succ_le_castSucc_iff.2 hlt)
    have h₃ : t j.castSucc ≤ t j.succ := ht j.castSucc_le_succ
    have hzero (a b) : cov[Δ a i, Δ b j; P] = 0 := by
      have hm (c k) : ∫ ω, Δ c k ω ∂P = 0 := by
        rw [integral_sub ((hwL _ _).integrable one_le_two) ((hwL _ _).integrable one_le_two),
          hw0, hw0, sub_zero]
      have hint (s u) : Integrable (fun ω => w a s ω * w b u ω) P :=
        (hwL a s).integrable_mul (hwL b u)
      have hexp : (fun ω => Δ a i ω * Δ b j ω) = fun ω =>
          (w a (t i.succ) ω * w b (t j.succ) ω - w a (t i.succ) ω * w b (t j.castSucc) ω) -
          (w a (t i.castSucc) ω * w b (t j.succ) ω -
            w a (t i.castSucc) ω * w b (t j.castSucc) ω) := by
        funext ω
        ring
      rw [covariance_eq_sub (hΔ a i) (hΔ b j), hm, zero_mul, sub_zero]
      simp only [Pi.mul_def]
      rw [hexp, integral_sub ((hint _ _).sub' (hint _ _)) ((hint _ _).sub' (hint _ _)),
        integral_sub (hint _ _) (hint _ _), integral_sub (hint _ _) (hint _ _),
        hwcov, hwcov, hwcov, hwcov, min_eq_left (h₂.trans h₃), min_eq_left h₂,
        min_eq_left (h₁.trans (h₂.trans h₃)), min_eq_left (h₁.trans h₂), sub_self, sub_self,
        sub_zero]
    rw [hL, hL, covariance_fun_sum_fun_sum (fun a => (hΔ a i).mul_const _)
      (fun a => (hΔ a j).mul_const _)]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [covariance_mul_const_left, covariance_mul_const_right, hzero, zero_mul, zero_mul]
  have hXL (t i j) : MemLp (fun ω => X t ω i j) 2 P := by
    simp_rw [hX]
    exact memLp_finsetSum _ fun a _ => (hwL a t).mul_const _
  have hXcov (t : ℝ≥0) (i j k l : Fin d) :
      ∫ ω, X t ω i j * X t ω k l ∂P = (t : ℝ) * isoTensor d σS2 σΩ2 i j k l := by
    have hexp (ω : Ω) : X t ω i j * X t ω k l =
        ∑ a, ∑ b, M a i j * M b k l * (w a t ω * w b t ω) := by
      rw [hX, hX, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hint (a b) : Integrable (fun ω => M a i j * M b k l * (w a t ω * w b t ω)) P :=
      ((hwL a t).integrable_mul (hwL b t)).const_mul _
    simp_rw [hexp]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint a b, ← hM,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hint a b]
    simp_rw [integral_const_mul, hwcov, min_self, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [mul_comm]
  have hw00 : ∀ᵐ ω ∂P, ∀ a, w a 0 ω = 0 := by
    refine ae_all_iff.2 fun a => ?_
    have h0 : ∫ ω, w a 0 ω * w a 0 ω ∂P = 0 := by simp [hwcov]
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _)
      ((hwL a 0).integrable_mul (hwL a 0))).1 h0] with ω hω
    exact mul_self_eq_zero.1 hω
  refine ⟨Ω, mΩ, P, fun t ω => Matrix.of (X t ω), hP, ?_, ?_, ?_, ?_, hXg, hXind, fun t => ?_⟩
  · intro t
    refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
    change Measurable fun ω => X t ω i j
    simp_rw [hX]
    fun_prop
  · intro ω
    refine continuous_matrix fun i j => ?_
    simp only [of_apply, hX]
    exact continuous_finsetSum _ fun a _ => (hwc a ω).mul continuous_const
  · filter_upwards [hw00] with ω hω
    ext i j
    simp [hX, hω]
  · intro t ω
    simp only [trace, diag_apply, of_apply, hX]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, htr]
  · refine ⟨fun i j => ⟨hXL t i j, ?_⟩, ?_⟩
    · simp only [of_apply, hX]
      rw [integral_finsetSum _ fun a _ => ((hwL a t).integrable one_le_two).mul_const _]
      simp [integral_mul_const, hw0]
    · funext i j k l
      exact hXcov t i j k l

end MatrixChaos.Provider
