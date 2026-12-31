module

public import MatrixChaos.Separable.Smooth.Drivers.MultiDeriv
public import MatrixChaos.Common.Euler.Defs.Driver
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.LinearAlgebra.Matrix.Reindex
import MatrixChaos.Separable.KernelEst.K2
import MatrixChaos.Separable.Smooth.Drivers.Increments
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Block drivers of derivative fields

The class of drivers of `sections/08-pf-separable.tex:20`: square matrices `Ξ` each of whose
entries is a constant multiple of an entry of some derivative field `X^μ` (`derivDriver`). Such a
matrix is an `IsEulerDriver`, with a bound on the covariance density which does not depend on the
spatial points. The class is closed under `Ξ ↦ [[Ξ, 0], [∂_e Ξ, Ξ]]` (`blockDriver`), and the
Euler product of a block driver is `[[Π, 0], [Π', Π]]` with `Π'` the derivative recursion
(`eulerProdDeriv`).
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal ENNReal

namespace MatrixChaos.Smooth

variable {d n : ℕ} {Ω : Type*}

/-! ### Block-lower-triangular drivers -/

/-- The driver `[[B, 0], [B', B]]`, reindexed to `Fin (n + n)`. -/
@[expose] noncomputable def blockDriver (B B' : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ) (t : ℝ≥0)
    (ω : Ω) : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (B t ω) 0 (B' t ω) (B t ω))

/-- The derivative of the Euler product `eulerProd B π` in the direction `B'` of the driver, by the
recursion of its first step. -/
@[expose] noncomputable def eulerProdDeriv (B B' : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ) :
    List ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ
  | a :: b :: π, ω => eulerProdDeriv B B' (b :: π) ω * (1 + (B b ω - B a ω)) +
      eulerProd B (b :: π) ω * (B' b ω - B' a ω)
  | _, _ => 0

variable (B B' : ℝ≥0 → Ω → Matrix (Fin n) (Fin n) ℝ)

/-- The Euler product of a block driver is `[[Π, 0], [Π', Π]]`. -/
theorem eulerProd_block_eq (π : List ℝ≥0) (ω : Ω) :
    eulerProd (blockDriver B B') π ω = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (eulerProd B π ω) 0 (eulerProdDeriv B B' π ω) (eulerProd B π ω)) := by
  have hone : (1 : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) =
      Matrix.reindexRingEquiv ℝ finSumFinEquiv (Matrix.fromBlocks 1 0 0 1) := by
    rw [Matrix.fromBlocks_one, map_one]
  have hstep (a b : ℝ≥0) : 1 + (blockDriver B B' b ω - blockDriver B B' a ω) =
      Matrix.reindexRingEquiv ℝ finSumFinEquiv (Matrix.fromBlocks (1 + (B b ω - B a ω)) 0
        (B' b ω - B' a ω) (1 + (B b ω - B a ω))) := by
    have h : blockDriver B B' b ω - blockDriver B B' a ω =
        Matrix.reindexRingEquiv ℝ finSumFinEquiv
          (Matrix.fromBlocks (B b ω - B a ω) 0 (B' b ω - B' a ω) (B b ω - B a ω)) := by
      change Matrix.reindexRingEquiv ℝ finSumFinEquiv _ -
        Matrix.reindexRingEquiv ℝ finSumFinEquiv _ = _
      rw [← map_sub, sub_eq_add_neg (Matrix.fromBlocks _ _ _ _), Matrix.fromBlocks_neg,
        Matrix.fromBlocks_add]
      simp only [← sub_eq_add_neg, sub_zero]
    rw [h, hone, ← map_add, Matrix.fromBlocks_add, zero_add, zero_add]
  change _ = Matrix.reindexRingEquiv ℝ finSumFinEquiv _
  induction π with
  | nil => exact hone
  | cons a π ih =>
    cases π with
    | nil => exact hone
    | cons b π =>
      rw [eulerProd_cons_cons, ih, hstep, ← map_mul, Matrix.fromBlocks_multiply]
      simp only [eulerProd_cons_cons, eulerProdDeriv, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add]


/-! ### Drivers built from derivative fields -/

/-- The driver whose `(a, b)` entry is `c_ab X^{μ_ab}_t(x_ab)_{k_ab l_ab}`. -/
@[expose] noncomputable def derivDriver
    (Xd : (Fin d → ℕ) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (c : Matrix (Fin n) (Fin n) ℝ) (μ : Matrix (Fin n) (Fin n) (Fin d → ℕ))
    (k l : Matrix (Fin n) (Fin n) (Fin d)) (x : Matrix (Fin n) (Fin n) (EuclideanSpace ℝ (Fin d)))
    (t : ℝ≥0) (ω : Ω) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b => c a b * Xd (μ a b) t ω (x a b) (k a b) (l a b)

/-- The covariance density of `derivDriver` at time `ρ`. -/
@[expose] noncomputable def derivDriverDensity (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (σS2 σΩ2 : ℝ)
    (c : Matrix (Fin n) (Fin n) ℝ) (μ : Matrix (Fin n) (Fin n) (Fin d → ℕ))
    (k l : Matrix (Fin n) (Fin n) (Fin d)) (x : Matrix (Fin n) (Fin n) (EuclideanSpace ℝ (Fin d)))
    (ρ : ℝ) (a b a' b' : Fin n) : ℝ :=
  c a b * c a' b' * isoTensor d σS2 σΩ2 (k a b) (l a b) (k a' b') (l a' b') *
    ((-1) ^ (∑ i, μ a' b' i) * Real.exp (ρ * (∑ i, (μ a b + μ a' b') i : ℕ)) *
      multiPDeriv (μ a b + μ a' b') k₀ (Real.exp ρ • (x a b - x a' b')))

/-- The block driver of `Ξ` and `∂_e Ξ` is again of the form `derivDriver`. -/
theorem blockDriver_derivDriver
    (Xd : (Fin d → ℕ) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (c : Matrix (Fin n) (Fin n) ℝ) (μ : Matrix (Fin n) (Fin n) (Fin d → ℕ))
    (k l : Matrix (Fin n) (Fin n) (Fin d)) (x : Matrix (Fin n) (Fin n) (EuclideanSpace ℝ (Fin d)))
    (e : Fin d) :
    blockDriver (derivDriver Xd c μ k l x)
        (derivDriver Xd c (Matrix.of fun a b => μ a b + Pi.single e 1) k l x) =
      derivDriver Xd
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks c 0 c c))
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks μ μ (Matrix.of fun a b => μ a b + Pi.single e 1) μ))
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks k k k k))
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks l l l l))
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks x x x x)) := by
  funext t ω
  ext a b
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
  obtain ⟨b, rfl⟩ := finSumFinEquiv.surjective b
  simp only [blockDriver, derivDriver, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.of_apply, Equiv.symm_apply_apply]
  cases a <;> cases b <;> simp

variable [MeasurableSpace Ω] {P : Measure Ω}
  {Xd : (Fin d → ℕ) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 κ₀ : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Drivers built from derivative fields are Euler drivers on `[0, Λ]`, with a bound on the
covariance density which is uniform in the spatial points. The hypotheses on `Xd` are the
conclusions of `exists_derivFields` together with `integral_derivFields_eq_zero`. -/
theorem isEulerDriver_derivDriver (hk₀ : SatisfiesK2 k₀ κ₀ φ)
    (hm : ∀ μ t x, Measurable fun ω => Xd μ t ω x)
    (hc : ∀ μ ω x, Continuous fun t => Xd μ t ω x)
    (hg : IsGaussianProcess (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fun ω => Xd p.1 p.2.1 ω p.2.2) P)
    (hcen : ∀ μ t x i j, ∫ ω, Xd μ t ω x i j ∂P = 0)
    (hcov : ∀ μ ν t t' x y i j k l, ∫ ω, Xd μ t ω x i j * Xd ν t' ω y k l ∂P =
      isoTensor d σS2 σΩ2 i j k l * ∫ s in (0 : ℝ)..(min t t' : ℝ≥0),
        (-1) ^ (∑ a, ν a) * Real.exp (s * (∑ a, (μ + ν) a : ℕ)) *
          multiPDeriv (μ + ν) k₀ (Real.exp s • (x - y)))
    (c : Matrix (Fin n) (Fin n) ℝ) (μ : Matrix (Fin n) (Fin n) (Fin d → ℕ))
    (k l : Matrix (Fin n) (Fin n) (Fin d)) (Λ : ℝ≥0) :
    ∃ C₀ : ℝ, ∀ x : Matrix (Fin n) (Fin n) (EuclideanSpace ℝ (Fin d)),
      IsEulerDriver P Λ C₀ (derivDriver Xd c μ k l x)
        (derivDriverDensity k₀ σS2 σΩ2 c μ k l x) := by
  classical
  have hprob := hg.isProbabilityMeasure
  -- a bound for the density, uniform in the points
  have hbd (q : Fin n × Fin n × Fin n × Fin n) : ∃ C : ℝ, ∀ x, ∀ ρ ∈ Set.Icc (0 : ℝ) Λ,
      |derivDriverDensity k₀ σS2 σΩ2 c μ k l x ρ q.1 q.2.1 q.2.2.1 q.2.2.2| ≤ C := by
    obtain ⟨a, b, a', b'⟩ := q
    obtain ⟨M, hM⟩ := exists_abs_multiPDeriv_k2_le hk₀ (μ a b + μ a' b')
    refine ⟨|c a b * c a' b' * isoTensor d σS2 σΩ2 (k a b) (l a b) (k a' b') (l a' b')| *
      (Real.exp (Λ * (∑ i, (μ a b + μ a' b') i : ℕ)) * M), fun x ρ hρ => ?_⟩
    rw [derivDriverDensity, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, Real.abs_exp]
    exact mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hρ.2 (Nat.cast_nonneg _)))
      (hM _) (abs_nonneg _) (Real.exp_nonneg _)
  choose C hC using hbd
  refine ⟨∑ q, |C q|, fun x => ?_⟩
  -- the driver as a continuous additive image of the fields
  let I := (Fin d → ℕ) × EuclideanSpace ℝ (Fin d)
  let L : (I → Matrix (Fin d) (Fin d) ℝ) →+ Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun f => Matrix.of fun a b => c a b * f (μ a b, x a b) (k a b) (l a b)
      map_zero' := by
        ext a b
        simp
      map_add' := fun f g => by
        ext a b
        simp [mul_add] }
  have hentry (μ' : Fin d → ℕ) (y : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
      Measurable fun f : I → Matrix (Fin d) (Fin d) ℝ => f (μ', y) i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp (measurable_pi_apply (μ', y)))
  have hL : Measurable L :=
    Measurable.of_eval fun a => Measurable.of_eval fun b => (hentry _ _ _ _).const_mul _
  have hmeas (t : ℝ≥0) : Measurable (derivDriver Xd c μ k l x t) :=
    hL.comp (Measurable.of_eval fun a : I => hm a.1 t a.2)
  have hgauss : IsGaussianProcess (E := Fin n → Fin n → ℝ)
      (fun t ω => derivDriver Xd c μ k l x t ω) P := by
    have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
        (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
          fun ω => Xd p.1 p.2.1 ω p.2.2) P := hg
    refine g.of_isGaussianProcess fun t => ?_
    let J := Finset.univ.image fun q : Fin n × Fin n => (μ q.1 q.2, t, x q.1 q.2)
    have hJ (a b : Fin n) : (μ a b, t, x a b) ∈ J :=
      Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩
    exact ⟨J, ContinuousLinearMap.pi fun a => ContinuousLinearMap.pi fun b => c a b •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) (l a b)).comp
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) (k a b)).comp
          (ContinuousLinearMap.proj ⟨_, hJ a b⟩)), fun ω => rfl⟩
  have hmem (t : ℝ≥0) (a b : Fin n) : MemLp (fun ω => derivDriver Xd c μ k l x t ω a b) 2 P :=
    (memLp_derivFields hg _ _ _ _ _).const_mul _
  have hmul (τ : ℝ≥0) (a b a' b' : Fin n) :
      ∫ ω, derivDriver Xd c μ k l x τ ω a b * derivDriver Xd c μ k l x τ ω a' b' ∂P =
        ∫ ρ in (0 : ℝ)..τ, derivDriverDensity k₀ σS2 σΩ2 c μ k l x ρ a b a' b' := by
    simp only [derivDriver, Matrix.of_apply, derivDriverDensity, mul_mul_mul_comm (c a b)]
    rw [integral_const_mul, hcov, min_self, intervalIntegral.integral_const_mul]
    simp only [mul_assoc]
  have hcont (ω : Ω) : Continuous fun t => derivDriver Xd c μ k l x t ω :=
    continuous_matrix fun a b => continuous_const.mul
      ((hc (μ a b) ω (x a b)).matrix_elem (k a b) (l a b))
  have hzero : ∀ᵐ ω ∂P, derivDriver Xd c μ k l x 0 ω = 0 := by
    have h (a b : Fin n) : ∀ᵐ ω ∂P, derivDriver Xd c μ k l x 0 ω a b = 0 := by
      have hi := (hmem 0 a b).integrable_mul (hmem 0 a b)
      have h0 := hmul 0 a b a b
      rw [NNReal.coe_zero, intervalIntegral.integral_same] at h0
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _) hi).1 h0]
        with ω hω
      exact (mul_eq_zero.1 hω).elim id id
    filter_upwards [ae_all_iff.2 fun a => ae_all_iff.2 (h a)] with ω hω
    ext a b
    exact hω a b
  have hsig (a b a' b' : Fin n) :
      Measurable fun ρ => derivDriverDensity k₀ σS2 σΩ2 c μ k l x ρ a b a' b' := by
    have h := (contDiff_multiPDeriv (Separable.contDiff_of_satisfiesK2 hk₀)
      (μ a b + μ a' b')).continuous
    refine Continuous.measurable ?_
    unfold derivDriverDensity
    fun_prop
  refine ⟨hmeas, fun ω => (hcont ω).continuousOn, hzero, hgauss.restrict (Set.Iic Λ), ?_,
    fun τ _ a b => ?_, hsig, fun ρ hρ a b a' b' => ?_, fun τ _ a b a' b' => hmul τ a b a' b'⟩
  · intro m u hu
    exact ((hasIndepIncrements_derivFields hg hcen hcov).map' (f := L) hL) m
      (fun i => (u i : ℝ≥0)) hu
  · simp only [derivDriver, Matrix.of_apply]
    rw [integral_const_mul, hcen, mul_zero]
  · exact (hC (a, b, a', b') x ρ hρ).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun q => |C q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)))

/-- The block drivers `[[Ξ, 0], [∂_e Ξ, Ξ]]` of derivative fields are Euler drivers, with a bound
on the covariance density which is uniform in the spatial points. -/
theorem isEulerDriver_block (hk₀ : SatisfiesK2 k₀ κ₀ φ)
    (hm : ∀ μ t x, Measurable fun ω => Xd μ t ω x)
    (hc : ∀ μ ω x, Continuous fun t => Xd μ t ω x)
    (hg : IsGaussianProcess (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fun ω => Xd p.1 p.2.1 ω p.2.2) P)
    (hcen : ∀ μ t x i j, ∫ ω, Xd μ t ω x i j ∂P = 0)
    (hcov : ∀ μ ν t t' x y i j k l, ∫ ω, Xd μ t ω x i j * Xd ν t' ω y k l ∂P =
      isoTensor d σS2 σΩ2 i j k l * ∫ s in (0 : ℝ)..(min t t' : ℝ≥0),
        (-1) ^ (∑ a, ν a) * Real.exp (s * (∑ a, (μ + ν) a : ℕ)) *
          multiPDeriv (μ + ν) k₀ (Real.exp s • (x - y)))
    (c : Matrix (Fin n) (Fin n) ℝ) (μ : Matrix (Fin n) (Fin n) (Fin d → ℕ))
    (k l : Matrix (Fin n) (Fin n) (Fin d)) (e : Fin d) (Λ : ℝ≥0) :
    ∃ C₀ : ℝ, ∀ x : Matrix (Fin n) (Fin n) (EuclideanSpace ℝ (Fin d)), ∃ Sig,
      IsEulerDriver P Λ C₀ (blockDriver (derivDriver Xd c μ k l x)
        (derivDriver Xd c (Matrix.of fun a b => μ a b + Pi.single e 1) k l x)) Sig := by
  obtain ⟨C₀, h⟩ := isEulerDriver_derivDriver hk₀ hm hc hg hcen hcov
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks c 0 c c))
    (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks μ μ (Matrix.of fun a b => μ a b + Pi.single e 1) μ))
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks k k k k))
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks l l l l)) Λ
  refine ⟨C₀, fun x => ?_⟩
  rw [blockDriver_derivDriver]
  exact ⟨_, h _⟩

end MatrixChaos.Smooth
