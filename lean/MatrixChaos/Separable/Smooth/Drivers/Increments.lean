module

public import MatrixChaos.Separable.Smooth.Drivers.Fields
public import MatrixChaos.Frozen.Defs.augmentedFiltration
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
import MatrixChaos.Separable.Smooth.Drivers.L2Fields
import MatrixChaos.Common.Law.NullSets
import MatrixChaos.Separable.KernelEst.K2
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! # Increments of the derivative fields

The lemmas take as hypotheses the properties of the fields `X^μ` given by `exists_derivFields`.
They prove that the fields are centred and adapted to the augmented filtration of the noise, that
their increments over disjoint time intervals are independent, and bound the second moments of
the increments and of their first and second order spatial differences
(`sections/08-pf-separable.tex:20`, the covariance densities `C`, `Ch²`, `Ch⁴`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal InnerProductSpace

namespace MatrixChaos.Smooth

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Xd : (Fin d → ℕ) → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 κ₀ : ℝ} {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- The entries of jointly Gaussian derivative fields are square integrable. -/
theorem memLp_derivFields
    (hg : IsGaussianProcess (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fun ω => Xd p.1 p.2.1 ω p.2.2) P)
    (μ : Fin d → ℕ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    MemLp (fun ω => Xd μ t ω x i j) 2 P := by
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        fun ω => Xd p.1 p.2.1 ω p.2.2) P := hg
  exact (((g.hasGaussianLaw_eval (μ, t, x)).eval i).eval j).memLp_two

private theorem gaussian_entry_sub
    (hg : IsGaussianProcess (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fun ω => Xd p.1 p.2.1 ω p.2.2) P)
    {I : Type*} (μ : I → Fin d → ℕ) (a b : I → ℝ≥0) (x : I → EuclideanSpace ℝ (Fin d))
    (i j : I → Fin d) (c : I → ℝ) :
    IsGaussianProcess (fun p ω => Xd (μ p) (b p) ω (x p) (i p) (j p) -
      c p * Xd (μ p) (a p) ω (x p) (i p) (j p)) P := by
  classical
  have g : IsGaussianProcess (E := Fin d → Fin d → ℝ)
      (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
        fun ω => Xd p.1 p.2.1 ω p.2.2) P := hg
  refine g.of_isGaussianProcess fun p => ?_
  let E : (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) (j p)).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => Fin d → ℝ) (i p))
  exact ⟨{(μ p, b p, x p), (μ p, a p, x p)},
    E.comp (ContinuousLinearMap.proj ⟨_, Finset.mem_insert_self _ _⟩) -
      c p • E.comp (ContinuousLinearMap.proj
        ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩), fun ω => rfl⟩

/-- Induction over multi-indices, one unit step at a time. -/
private theorem multiIndex_induction {motive : (Fin d → ℕ) → Prop} (zero : motive 0)
    (succ : ∀ α i, motive α → motive (α + Pi.single i 1)) (μ : Fin d → ℕ) : motive μ := by
  induction h : ∑ i, μ i generalizing μ with
  | zero =>
    have h0 : μ = 0 := funext fun i => Finset.sum_eq_zero_iff.1 h i (Finset.mem_univ _)
    rwa [h0]
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
      by_contra h'
      push Not at h'
      simp [h'] at h
    have hμ : μ = (μ - Pi.single i 1) + Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp [Pi.single_eq_of_ne hj]
    rw [hμ]
    refine succ _ i (ih _ ?_)
    rw [hμ] at h
    simp only [Pi.add_apply (f := μ - Pi.single i 1), Finset.sum_add_distrib,
      Finset.sum_pi_single', Finset.mem_univ, ite_true] at h
    omega

/-- Derivative fields of centred noise are centred. -/
theorem integral_derivFields_eq_zero (hX : IsSepNoise P X σS2 σΩ2 k₀) (h0 : Xd 0 = X)
    (hg : IsGaussianProcess (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fun ω => Xd p.1 p.2.1 ω p.2.2) P)
    (hder : ∀ μ i t x, TendstoInL2 P (fun h : ℝ => fun ω =>
        h⁻¹ • (Xd μ t ω (x + h • EuclideanSpace.single i 1) - Xd μ t ω x))
      (𝓝[≠] 0) (fun ω => Xd (μ + Pi.single i 1) t ω x))
    (μ : Fin d → ℕ) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    ∫ ω, Xd μ t ω x a b ∂P = 0 := by
  have := hX.gaussian.isProbabilityMeasure
  induction μ using multiIndex_induction generalizing x with
  | zero =>
    rw [h0]
    exact hX.centred _ _ _ _
  | succ α i ih =>
    have hd := hder α i t x
    have hq (h : ℝ) : MemLp (fun ω => (h⁻¹ • (Xd α t ω (x + h • EuclideanSpace.single i 1) -
        Xd α t ω x)) a b) 2 P :=
      ((memLp_derivFields hg _ _ _ a b).sub (memLp_derivFields hg _ _ _ a b)).const_mul h⁻¹
    have hlim := tendsto_integral_of_L1' (μ := P) (l := 𝓝[≠] 0)
      (fun ω => Xd (α + Pi.single i 1) t ω x a b)
      (.of_forall fun h => (hq h).integrable one_le_two)
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hd.2 a b)
        (fun _ => zero_le) fun _ => eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun h => ?_)
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    rw [integral_const_mul, integral_sub
      ((memLp_derivFields hg _ _ _ a b).integrable one_le_two)
      ((memLp_derivFields hg _ _ _ a b).integrable one_le_two), ih, ih, sub_zero, mul_zero]

/-- The covariance of the derivative fields in the form `derivCov`. -/
private theorem integral_derivFields_mul
    (hcov : ∀ μ ν t t' x y i j k l, ∫ ω, Xd μ t ω x i j * Xd ν t' ω y k l ∂P =
      isoTensor d σS2 σΩ2 i j k l * ∫ s in (0 : ℝ)..(min t t' : ℝ≥0),
        (-1) ^ (∑ a, ν a) * Real.exp (s * (∑ a, (μ + ν) a : ℕ)) *
          multiPDeriv (μ + ν) k₀ (Real.exp s • (x - y)))
    (μ ν : Fin d → ℕ) (t t' : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
    ∫ ω, Xd μ t ω x i j * Xd ν t' ω y k l ∂P =
      derivCov k₀ σS2 σΩ2 μ ν (min t t' : ℝ≥0) (i, j) (k, l) x y := by
  rw [hcov, derivCov, derivKernel, ← intervalIntegral.integral_const_mul
    ((-1 : ℝ) ^ (∑ a, ν a))]
  simp only [mul_assoc]

private theorem integral_derivFields_sub_mul_sub
    (hg : IsGaussianProcess (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fun ω => Xd p.1 p.2.1 ω p.2.2) P)
    (hcov : ∀ μ ν t t' x y i j k l, ∫ ω, Xd μ t ω x i j * Xd ν t' ω y k l ∂P =
      isoTensor d σS2 σΩ2 i j k l * ∫ s in (0 : ℝ)..(min t t' : ℝ≥0),
        (-1) ^ (∑ a, ν a) * Real.exp (s * (∑ a, (μ + ν) a : ℕ)) *
          multiPDeriv (μ + ν) k₀ (Real.exp s • (x - y)))
    (μ ν : Fin d → ℕ) (a b s t : ℝ≥0) (x y : EuclideanSpace ℝ (Fin d)) (i j k l : Fin d) :
    ∫ ω, (Xd μ b ω x i j - Xd μ a ω x i j) * (Xd ν t ω y k l - Xd ν s ω y k l) ∂P =
      derivCov k₀ σS2 σΩ2 μ ν (min b t : ℝ≥0) (i, j) (k, l) x y -
        derivCov k₀ σS2 σΩ2 μ ν (min b s : ℝ≥0) (i, j) (k, l) x y -
        derivCov k₀ σS2 σΩ2 μ ν (min a t : ℝ≥0) (i, j) (k, l) x y +
        derivCov k₀ σS2 σΩ2 μ ν (min a s : ℝ≥0) (i, j) (k, l) x y := by
  have hi (c e : ℝ≥0) : Integrable (fun ω => Xd μ c ω x i j * Xd ν e ω y k l) P :=
    (memLp_derivFields hg μ c x i j).integrable_mul (memLp_derivFields hg ν e y k l)
  simp only [← integral_derivFields_mul hcov]
  have h1 : Integrable (fun ω => Xd μ b ω x i j * Xd ν t ω y k l -
      Xd μ b ω x i j * Xd ν s ω y k l) P := (hi _ _).sub (hi _ _)
  have h2 : Integrable (fun ω => Xd μ b ω x i j * Xd ν t ω y k l -
      Xd μ b ω x i j * Xd ν s ω y k l - Xd μ a ω x i j * Xd ν t ω y k l) P := h1.sub (hi _ _)
  rw [← integral_sub (hi _ _) (hi _ _), ← integral_sub h1 (hi _ _), ← integral_add h2 (hi _ _)]
  congr 1 with ω
  ring


/-- The derivative fields, taken together at all points, have independent increments. -/
theorem hasIndepIncrements_derivFields
    (hg : IsGaussianProcess (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fun ω => Xd p.1 p.2.1 ω p.2.2) P)
    (hcen : ∀ μ t x i j, ∫ ω, Xd μ t ω x i j ∂P = 0)
    (hcov : ∀ μ ν t t' x y i j k l, ∫ ω, Xd μ t ω x i j * Xd ν t' ω y k l ∂P =
      isoTensor d σS2 σΩ2 i j k l * ∫ s in (0 : ℝ)..(min t t' : ℝ≥0),
        (-1) ^ (∑ a, ν a) * Real.exp (s * (∑ a, (μ + ν) a : ℕ)) *
          multiPDeriv (μ + ν) k₀ (Real.exp s • (x - y))) :
    HasIndepIncrements (fun t ω (a : (Fin d → ℕ) × EuclideanSpace ℝ (Fin d)) =>
      Xd a.1 t ω a.2) P := by
  intro n u hu
  have := hg.isProbabilityMeasure
  let S := ((Fin d → ℕ) × EuclideanSpace ℝ (Fin d)) × Fin d × Fin d
  let V (a : Fin n) (p : S) (ω : Ω) :=
    Xd p.1.1 (u a.succ) ω p.1.2 p.2.1 p.2.2 - Xd p.1.1 (u a.castSucc) ω p.1.2 p.2.1 p.2.2
  have hV : IsGaussianProcess (fun p : (a : Fin n) × S => V p.1 p.2) P := by
    refine (gaussian_entry_sub hg (fun p : (a : Fin n) × S => p.2.1.1)
      (fun p => u p.1.castSucc) (fun p => u p.1.succ) (fun p => p.2.1.2) (fun p => p.2.2.1)
      (fun p => p.2.2.2) (fun _ => 1)).congr fun p => ?_
    simp only [one_mul, V]
    exact .rfl
  have hmem (a : Fin n) (p : S) : MemLp (V a p) 2 P :=
    (memLp_derivFields hg _ _ _ _ _).sub (memLp_derivFields hg _ _ _ _ _)
  have hmean (a : Fin n) (p : S) : ∫ ω, V a p ω ∂P = 0 := by
    rw [integral_sub ((memLp_derivFields hg _ _ _ _ _).integrable one_le_two)
      ((memLp_derivFields hg _ _ _ _ _).integrable one_le_two), hcen, hcen, sub_zero]
  have hc (a b : Fin n) (hab : a < b) (p q : S) : cov[V a p, V b q; P] = 0 := by
    have h : u a.succ ≤ u b.castSucc := hu (by exact_mod_cast (show a.val + 1 ≤ b.val from hab))
    have ha : u a.castSucc ≤ u a.succ := hu (Fin.castSucc_le_succ a)
    have hb : u b.castSucc ≤ u b.succ := hu (Fin.castSucc_le_succ b)
    rw [covariance_eq_sub (hmem a p) (hmem b q), hmean, zero_mul, sub_zero]
    simp only [Pi.mul_apply, V]
    rw [integral_derivFields_sub_mul_sub hg hcov, min_eq_left (h.trans hb), min_eq_left h,
      min_eq_left (ha.trans (h.trans hb)), min_eq_left (ha.trans h)]
    ring
  have hind := hV.iIndepFun_of_covariance_eq_zero (fun a p => (hmem a p).aemeasurable)
    (fun a b hab p q => (lt_or_gt_of_ne hab).elim (fun h => hc a b h p q)
      (fun h => (covariance_comm _ _).trans (hc b a h q p)))
  exact hind.comp (fun _ f a => Matrix.of fun i j => f (a, i, j))
    (fun _ => Measurable.of_eval fun a => Measurable.of_eval fun i =>
      Measurable.of_eval fun j => measurable_pi_apply (a, i, j))



/-! ### Second moments of increments and of their spatial differences -/

/-- The increments of a derivative field have second moments bounded by a multiple of the length
of the time interval, uniformly in space. -/
theorem exists_integral_derivFields_increment_sq_le (hk₀ : SatisfiesK2 k₀ κ₀ φ)
    (hg : IsGaussianProcess (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fun ω => Xd p.1 p.2.1 ω p.2.2) P)
    (hcov : ∀ μ ν t t' x y i j k l, ∫ ω, Xd μ t ω x i j * Xd ν t' ω y k l ∂P =
      isoTensor d σS2 σΩ2 i j k l * ∫ s in (0 : ℝ)..(min t t' : ℝ≥0),
        (-1) ^ (∑ a, ν a) * Real.exp (s * (∑ a, (μ + ν) a : ℕ)) *
          multiPDeriv (μ + ν) k₀ (Real.exp s • (x - y)))
    (μ : Fin d → ℕ) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ x i j,
      ∫ ω, (Xd μ t ω x i j - Xd μ s ω x i j) ^ 2 ∂P ≤ C * (t - s) := by
  obtain ⟨M, hM0, hM⟩ := abs_derivKernel_sub_le hk₀ (μ + μ) T
  set K := ∑ p : Fin d × Fin d, |isoTensor d σS2 σΩ2 p.1 p.2 p.1 p.2|
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨K * M, mul_nonneg hK0 hM0, fun s t hst htT x i j => ?_⟩
  have hK : |isoTensor d σS2 σΩ2 i j i j| ≤ K :=
    Finset.single_le_sum (f := fun p : Fin d × Fin d => |isoTensor d σS2 σΩ2 p.1 p.2 p.1 p.2|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (i, j))
  simp only [sq]
  rw [integral_derivFields_sub_mul_sub hg hcov, min_self, min_eq_right hst, min_eq_left hst,
    min_self, sub_add_cancel]
  refine (le_abs_self _).trans ?_
  simp only [derivCov, ← mul_sub, abs_mul, abs_neg_one_pow, one_mul]
  rw [mul_assoc]
  exact mul_le_mul hK (hM s t s.coe_nonneg (NNReal.coe_le_coe.2 hst) (NNReal.coe_le_coe.2 htT) _)
    (abs_nonneg _) hK0

private theorem hasDerivAt_toLp_derivFields
    (hg : IsGaussianProcess (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fun ω => Xd p.1 p.2.1 ω p.2.2) P)
    (hder : ∀ μ i t x, TendstoInL2 P (fun h : ℝ => fun ω =>
        h⁻¹ • (Xd μ t ω (x + h • EuclideanSpace.single i 1) - Xd μ t ω x))
      (𝓝[≠] 0) (fun ω => Xd (μ + Pi.single i 1) t ω x))
    (μ : Fin d → ℕ) (e : Fin d) (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) (r : ℝ) :
    HasDerivAt (fun r : ℝ =>
        (memLp_derivFields hg μ t (x + r • EuclideanSpace.single e 1) i j).toLp _)
      ((memLp_derivFields hg (μ + Pi.single e 1) t
        (x + r • EuclideanSpace.single e 1) i j).toLp _) r := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hd := hder μ e t (x + r • EuclideanSpace.single e 1)
  have hshift (h : ℝ) : x + (r + h) • EuclideanSpace.single e (1 : ℝ) =
      x + r • EuclideanSpace.single e 1 + h • EuclideanSpace.single e 1 := by
    rw [add_smul, add_assoc]
  have hq (h : ℝ) : MemLp (fun ω => (h⁻¹ • (Xd μ t ω (x + r • EuclideanSpace.single e 1 +
      h • EuclideanSpace.single e 1) - Xd μ t ω (x + r • EuclideanSpace.single e 1))) i j) 2 P :=
    ((memLp_derivFields hg _ _ _ i j).sub (memLp_derivFields hg _ _ _ i j)).const_mul h⁻¹
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hq _ (hd.1 i j)).2 (hd.2 i j)).congr fun h => ?_
  simp only [hshift]
  rw [← MemLp.toLp_sub, ← MemLp.toLp_const_smul]
  rfl

private theorem integral_sq_eq_norm_toLp {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, f ω ^ 2 ∂P = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (hf.coeFn_toLp.mono fun ω h => ?_)
  simp only [h, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- First and second order spatial differences of the increments of a derivative field: their
second moments are `O(h² (t - s))` and, after subtracting `h` times the increment of the
derivative, `O(h⁴ (t - s))`. -/
theorem exists_integral_derivFields_space_sub_sq_le (hk₀ : SatisfiesK2 k₀ κ₀ φ)
    (hg : IsGaussianProcess (fun p : (Fin d → ℕ) × ℝ≥0 × EuclideanSpace ℝ (Fin d) =>
      fun ω => Xd p.1 p.2.1 ω p.2.2) P)
    (hcov : ∀ μ ν t t' x y i j k l, ∫ ω, Xd μ t ω x i j * Xd ν t' ω y k l ∂P =
      isoTensor d σS2 σΩ2 i j k l * ∫ s in (0 : ℝ)..(min t t' : ℝ≥0),
        (-1) ^ (∑ a, ν a) * Real.exp (s * (∑ a, (μ + ν) a : ℕ)) *
          multiPDeriv (μ + ν) k₀ (Real.exp s • (x - y)))
    (hder : ∀ μ i t x, TendstoInL2 P (fun h : ℝ => fun ω =>
        h⁻¹ • (Xd μ t ω (x + h • EuclideanSpace.single i 1) - Xd μ t ω x))
      (𝓝[≠] 0) (fun ω => Xd (μ + Pi.single i 1) t ω x))
    (μ : Fin d → ℕ) (e : Fin d) (T : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ x (h : ℝ) i j,
      ∫ ω, ((Xd μ t ω (x + h • EuclideanSpace.single e 1) i j -
            Xd μ s ω (x + h • EuclideanSpace.single e 1) i j) -
          (Xd μ t ω x i j - Xd μ s ω x i j)) ^ 2 ∂P ≤ C * h ^ 2 * (t - s) ∧
      ∫ ω, ((Xd μ t ω (x + h • EuclideanSpace.single e 1) i j -
            Xd μ s ω (x + h • EuclideanSpace.single e 1) i j) -
          (Xd μ t ω x i j - Xd μ s ω x i j) -
          h * (Xd (μ + Pi.single e 1) t ω x i j -
            Xd (μ + Pi.single e 1) s ω x i j)) ^ 2 ∂P ≤ C * h ^ 4 * (t - s) := by
  obtain ⟨C1, hC1, h1⟩ := exists_integral_derivFields_increment_sq_le hk₀ hg hcov
    (μ + Pi.single e 1) T
  obtain ⟨C2, hC2, h2⟩ := exists_integral_derivFields_increment_sq_le hk₀ hg hcov
    (μ + Pi.single e 1 + Pi.single e 1) T
  refine ⟨max C1 C2, hC1.trans (le_max_left _ _), fun s t hst htT x h i j => ?_⟩
  have hts : (0 : ℝ) ≤ t - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  set v := EuclideanSpace.single e (1 : ℝ)
  have hmem (ν : Fin d → ℕ) (y) : MemLp (fun ω => Xd ν t ω y i j - Xd ν s ω y i j) 2 P :=
    (memLp_derivFields hg _ _ _ _ _).sub (memLp_derivFields hg _ _ _ _ _)
  let u (ν : Fin d → ℕ) (y : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Lp ℝ 2 P :=
    (hmem ν (y + r • v)).toLp _
  have hu (ν : Fin d → ℕ) (y) (r : ℝ) : HasDerivAt (u ν y) (u (ν + Pi.single e 1) y r) r :=
    (hasDerivAt_toLp_derivFields hg hder ν e t y i j r).sub
      (hasDerivAt_toLp_derivFields hg hder ν e s y i j r)
  have hnorm (ν : Fin d → ℕ) (C : ℝ) (hC : 0 ≤ C)
      (hb : ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ x i j,
        ∫ ω, (Xd ν t ω x i j - Xd ν s ω x i j) ^ 2 ∂P ≤ C * (t - s)) (y) (r : ℝ) :
      ‖u ν y r‖ ≤ Real.sqrt (C * (t - s)) := by
    refine (Real.le_sqrt (norm_nonneg _) (mul_nonneg hC hts)).2 ?_
    rw [← integral_sq_eq_norm_toLp]
    exact hb s t hst htT _ i j
  have hfirst (ν : Fin d → ℕ) (C : ℝ) (hC : 0 ≤ C)
      (hb : ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ∀ x i j,
        ∫ ω, (Xd (ν + Pi.single e 1) t ω x i j - Xd (ν + Pi.single e 1) s ω x i j) ^ 2 ∂P ≤
          C * (t - s)) (r : ℝ) :
      ‖u ν x r - u ν x 0‖ ≤ Real.sqrt (C * (t - s)) * |r| := by
    have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (x := (0 : ℝ)) (y := r)
      (fun a _ => (hu ν x a).hasDerivWithinAt) (fun a _ => hnorm _ C hC hb x a)
      (Set.mem_univ _) (Set.mem_univ _)
    simpa only [sub_zero, Real.norm_eq_abs] using this
  have hsq {a C p : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) (hle : a ≤ Real.sqrt (C * (t - s)) * p)
      (hCm : C ≤ max C1 C2) : a ^ 2 ≤ max C1 C2 * p ^ 2 * (t - s) := by
    refine (pow_le_pow_left₀ ha hle 2).trans ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hC hts), mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCm (sq_nonneg _)) hts
  have hx0 : x + (0 : ℝ) • v = x := by rw [zero_smul, add_zero]
  constructor
  · have heq : ∫ ω, ((Xd μ t ω (x + h • v) i j - Xd μ s ω (x + h • v) i j) -
        (Xd μ t ω x i j - Xd μ s ω x i j)) ^ 2 ∂P = ‖u μ x h - u μ x 0‖ ^ 2 := by
      simp only [u, ← MemLp.toLp_sub]
      rw [← integral_sq_eq_norm_toLp]
      simp only [Pi.sub_apply, hx0]
    rw [heq, ← sq_abs h]
    exact hsq (norm_nonneg _) hC1 (hfirst μ C1 hC1 h1 h) (le_max_left _ _)
  · have heq : ∫ ω, ((Xd μ t ω (x + h • v) i j - Xd μ s ω (x + h • v) i j) -
        (Xd μ t ω x i j - Xd μ s ω x i j) - h * (Xd (μ + Pi.single e 1) t ω x i j -
          Xd (μ + Pi.single e 1) s ω x i j)) ^ 2 ∂P =
        ‖u μ x h - u μ x 0 - h • u (μ + Pi.single e 1) x 0‖ ^ 2 := by
      simp only [u, ← MemLp.toLp_sub, ← MemLp.toLp_const_smul]
      rw [← integral_sq_eq_norm_toLp]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx0]
    have hw (r : ℝ) : HasDerivAt (fun r => u μ x r - r • u (μ + Pi.single e 1) x 0)
        (u (μ + Pi.single e 1) x r - u (μ + Pi.single e 1) x 0) r := by
      refine (hu μ x r).sub ?_
      simpa using (hasDerivAt_id r).smul_const (u (μ + Pi.single e 1) x 0)
    have hmvt := (convex_uIcc (0 : ℝ) h).norm_image_sub_le_of_norm_hasDerivWithin_le
      (C := Real.sqrt (C2 * (t - s)) * |h|) (fun r _ => (hw r).hasDerivWithinAt)
      (fun r hr => (hfirst (μ + Pi.single e 1) C2 hC2 h2 r).trans
        (mul_le_mul_of_nonneg_left (by simpa using Set.abs_sub_left_of_mem_uIcc hr)
          (Real.sqrt_nonneg _))) Set.left_mem_uIcc Set.right_mem_uIcc
    rw [zero_smul, sub_zero, sub_zero, Real.norm_eq_abs, sub_right_comm, mul_assoc,
      ← sq, sq_abs] at hmvt
    rw [heq, show h ^ 4 = (h ^ 2) ^ 2 by ring]
    exact hsq (norm_nonneg _) hC2 hmvt (le_max_right _ _)

end MatrixChaos.Smooth
