module

public import MatrixChaos.Frozen.Defs.IsCRVField
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import MatrixChaos.Comparisons.CRVTwoPoint.Shift
import MatrixChaos.Common.Gaussian.Law
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-! # Gaussian pairs of symmetric matrices with the covariance of [CRV13]

`IsCRVPair P X Y θ s k`: `(X, Y)` is a centred jointly Gaussian pair of symmetric matrices with
covariance `s · crvCov θ` for `X` and for `Y` and cross covariance `k · crvCov θ`. Two values of a
field `IsCRVField` form such a pair. The covariances of the quadratic forms `u · X u`, `v · Y v`
and the Gaussian shift give the tilting formula `IsCRVPair.integral_exp_mul`. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Comparisons

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- `(X, Y)` is a centred jointly Gaussian pair of symmetric random matrices with
`E[X_ij X_kl] = E[Y_ij Y_kl] = s · crvCov θ i j k l` and `E[X_ij Y_kl] = k · crvCov θ i j k l` for
`i ≤ j` and `k ≤ l`. -/
structure IsCRVPair (P : Measure Ω) (X Y : Ω → Matrix (Fin d) (Fin d) ℝ) (θ s k : ℝ) : Prop where
  /-- Joint Gaussianity. -/
  gaussian : HasGaussianLaw (fun ω => (X ω, Y ω)) P
  /-- `X` is symmetric. -/
  symm_left : ∀ᵐ ω ∂P, (X ω)ᵀ = X ω
  /-- `Y` is symmetric. -/
  symm_right : ∀ᵐ ω ∂P, (Y ω)ᵀ = Y ω
  /-- `X` is centred. -/
  centred_left : ∀ i j, ∫ ω, X ω i j ∂P = 0
  /-- `Y` is centred. -/
  centred_right : ∀ i j, ∫ ω, Y ω i j ∂P = 0
  /-- The covariance of `X`. -/
  cov_left : ∀ i j a b, i ≤ j → a ≤ b → ∫ ω, X ω i j * X ω a b ∂P = crvCov θ i j a b * s
  /-- The covariance of `Y`. -/
  cov_right : ∀ i j a b, i ≤ j → a ≤ b → ∫ ω, Y ω i j * Y ω a b ∂P = crvCov θ i j a b * s
  /-- The cross covariance. -/
  cov_cross : ∀ i j a b, i ≤ j → a ≤ b → ∫ ω, X ω i j * Y ω a b ∂P = crvCov θ i j a b * k

/-- Two values of a field of [CRV13] form a pair with `s = K_ε(0)` and `k = K_ε(x - y)`. -/
theorem _root_.MatrixChaos.IsCRVField.isCRVPair
    {X : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {θ : ℝ}
    {Keps : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsCRVField P X θ Keps)
    (x y : EuclideanSpace ℝ (Fin d)) :
    IsCRVPair P (fun ω => X ω x) (fun ω => X ω y) θ (Keps 0) (Keps (x - y)) where
  gaussian := by
    have g : IsGaussianProcess (E := Fin d → Fin d → ℝ) (fun x ω => X ω x) P := h.gaussian
    exact g.hasGaussianLaw_prodMk
  symm_left := Filter.Eventually.of_forall fun ω => h.symm ω x
  symm_right := Filter.Eventually.of_forall fun ω => h.symm ω y
  centred_left := h.centred x
  centred_right := h.centred y
  cov_left i j a b hij hab := by simpa using h.cov x x i j a b hij hab
  cov_right i j a b hij hab := by simpa using h.cov y y i j a b hij hab
  cov_cross i j a b hij hab := h.cov x y i j a b hij hab

/-- The covariance of [CRV13] on all pairs of entries of a symmetric matrix. -/
@[expose] noncomputable def crvTensor (θ : ℝ) (i j a b : Fin d) : ℝ :=
  (1 + θ) / 2 * ((if i = a then 1 else 0) * (if j = b then 1 else 0) +
    (if i = b then 1 else 0) * (if j = a then 1 else 0)) -
    θ * ((if i = j then 1 else 0) * (if a = b then 1 else 0))

theorem crvCov_eq_crvTensor (θ : ℝ) {i j a b : Fin d} (hij : i ≤ j) (hab : a ≤ b) :
    crvCov θ i j a b = crvTensor θ i j a b := by
  unfold crvCov crvTensor
  by_cases h1 : i = j
  · subst h1
    by_cases h2 : a = b
    · subst h2
      by_cases h3 : i = a
      · simp only [h3, and_self, ite_true]; ring
      · simp [h3]
    · have h4 : ¬(i = a ∧ i = b) := fun h => h2 (h.1.symm.trans h.2)
      by_cases h3 : i = a
      · subst h3; simp [h2]
      · by_cases h5 : i = b <;> simp [h2, h3]
  · by_cases h2 : i = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := h2
      simp [h1]
    · have h3 : ¬(i = b ∧ j = a) := by
        rintro ⟨rfl, rfl⟩
        exact h1 (le_antisymm hij hab)
      have e (p q : Prop) [Decidable p] [Decidable q] (h : ¬(p ∧ q)) :
          (if p then (1 : ℝ) else 0) * (if q then 1 else 0) = 0 := by
        by_cases hp : p
        · rw [ite_eq_right fun hq => h ⟨hp, hq⟩, mul_zero]
        · rw [ite_eq_right hp, zero_mul]
      rw [e _ _ h2, e _ _ h3, ite_eq_right fun h => h1 h.1, ite_eq_right h2, ite_eq_right h1]
      ring

private theorem delta_comm (i j : Fin d) :
    (if i = j then (1 : ℝ) else 0) = if j = i then 1 else 0 := by
  simp only [eq_comm]

theorem crvTensor_swap_left (θ : ℝ) (i j a b : Fin d) :
    crvTensor θ j i a b = crvTensor θ i j a b := by
  unfold crvTensor
  rw [delta_comm j i]
  ring

theorem crvTensor_comm (θ : ℝ) (i j a b : Fin d) :
    crvTensor θ i j a b = crvTensor θ a b i j := by
  unfold crvTensor
  rw [delta_comm i a, delta_comm j b, delta_comm i b, delta_comm j a]
  ring

theorem crvTensor_swap_right (θ : ℝ) (i j a b : Fin d) :
    crvTensor θ i j b a = crvTensor θ i j a b := by
  rw [crvTensor_comm, crvTensor_swap_left, crvTensor_comm]

/-- The covariances on and above the diagonal determine all the covariances of symmetric
matrices. -/
private theorem cov_full {X Y : Ω → Matrix (Fin d) (Fin d) ℝ} {θ c : ℝ}
    (hX : ∀ᵐ ω ∂P, (X ω)ᵀ = X ω) (hY : ∀ᵐ ω ∂P, (Y ω)ᵀ = Y ω)
    (h : ∀ i j a b, i ≤ j → a ≤ b → ∫ ω, X ω i j * Y ω a b ∂P = crvCov θ i j a b * c)
    (i j a b : Fin d) : ∫ ω, X ω i j * Y ω a b ∂P = crvTensor θ i j a b * c := by
  have hs1 (i j a b : Fin d) : ∫ ω, X ω j i * Y ω a b ∂P = ∫ ω, X ω i j * Y ω a b ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hX] with ω hω
    rw [← congrFun (congrFun hω i) j, transpose_apply]
  have hs2 (i j a b : Fin d) : ∫ ω, X ω i j * Y ω b a ∂P = ∫ ω, X ω i j * Y ω a b ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hY] with ω hω
    rw [← congrFun (congrFun hω a) b, transpose_apply]
  have h1 (i j a b : Fin d) (hij : i ≤ j) :
      ∫ ω, X ω i j * Y ω a b ∂P = crvTensor θ i j a b * c := by
    rcases le_total a b with hab | hab
    · rw [h i j a b hij hab, crvCov_eq_crvTensor θ hij hab]
    · rw [hs2, h i j b a hij hab, crvCov_eq_crvTensor θ hij hab, crvTensor_swap_right]
  rcases le_total i j with hij | hij
  · exact h1 i j a b hij
  · rw [hs1, h1 j i a b hij, crvTensor_swap_left]

/-- The matrix `(1 + θ) u uᵀ - θ |u|² Id`, the covariance of `u · X u` with `X` for `s = 1`. -/
@[expose] noncomputable def crvA (θ : ℝ) (u : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 + θ) • vecMulVec u u - (θ * (u ⬝ᵥ u)) • 1

theorem crvA_quad (θ : ℝ) (u v : Fin d → ℝ) :
    v ⬝ᵥ crvA θ u *ᵥ v = (1 + θ) * (v ⬝ᵥ u) ^ 2 - θ * (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  rw [crvA, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul]
  simp only [dotProduct_smul, smul_eq_mul, op_smul_eq_smul, dotProduct_comm u v]
  ring

theorem crvA_transpose (θ : ℝ) (u : Fin d → ℝ) : (crvA θ u)ᵀ = crvA θ u := by
  ext i j
  simp only [crvA, transpose_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
    one_apply, eq_comm (a := i) (b := j), mul_comm (u i) (u j)]

@[simp] theorem crvA_zero (θ : ℝ) : crvA θ (0 : Fin d → ℝ) = 0 := by
  simp [crvA]

private theorem sum_crvTensor (θ : ℝ) (u : Fin d → ℝ) (a b : Fin d) :
    ∑ i, ∑ j, u i * u j * crvTensor θ i j a b = crvA θ u a b := by
  have e (i j : Fin d) : u i * u j * crvTensor θ i j a b =
      (1 + θ) / 2 * ((u i * if i = a then 1 else 0) * (u j * if j = b then 1 else 0)) +
      (1 + θ) / 2 * ((u i * if i = b then 1 else 0) * (u j * if j = a then 1 else 0)) -
      θ * (if a = b then 1 else 0) * (u i * (u j * if i = j then 1 else 0)) := by
    unfold crvTensor; ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [crvA, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, one_apply, smul_eq_mul,
    dotProduct]
  split_ifs <;> ring

private theorem quad_eq_sum (M : Matrix (Fin d) (Fin d) ℝ) (u : Fin d → ℝ) :
    u ⬝ᵥ M *ᵥ u = ∑ i, ∑ j, u i * u j * M i j := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The covariance of a quadratic form of `X` with an entry of `Y`. -/
private theorem integral_quad_mul {X Y : Ω → Matrix (Fin d) (Fin d) ℝ} {θ c : ℝ}
    (hXY : ∀ i j a b, Integrable (fun ω => X ω i j * Y ω a b) P)
    (h : ∀ i j a b, ∫ ω, X ω i j * Y ω a b ∂P = crvTensor θ i j a b * c)
    (u : Fin d → ℝ) (a b : Fin d) :
    Integrable (fun ω => (u ⬝ᵥ X ω *ᵥ u) * Y ω a b) P ∧
      ∫ ω, (u ⬝ᵥ X ω *ᵥ u) * Y ω a b ∂P = c * crvA θ u a b := by
  have e : (fun ω => (u ⬝ᵥ X ω *ᵥ u) * Y ω a b) =
      fun ω => ∑ i, ∑ j, u i * u j * (X ω i j * Y ω a b) := by
    funext ω
    simp only [quad_eq_sum, Finset.sum_mul, mul_assoc]
  have hi (i : Fin d) : Integrable (fun ω => ∑ j, u i * u j * (X ω i j * Y ω a b)) P :=
    integrable_finsetSum _ fun j _ => (hXY i j a b).const_mul _
  rw [e]
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i, ← sum_crvTensor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hXY i j a b).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, h]
  ring

/-- The covariance of a quadratic form of `X` with a quadratic form of `Y`. -/
private theorem integral_quad_mul_quad {X Y : Ω → Matrix (Fin d) (Fin d) ℝ} {θ c : ℝ}
    (hXY : ∀ i j a b, Integrable (fun ω => X ω i j * Y ω a b) P)
    (h : ∀ i j a b, ∫ ω, X ω i j * Y ω a b ∂P = crvTensor θ i j a b * c)
    (u v : Fin d → ℝ) :
    Integrable (fun ω => (u ⬝ᵥ X ω *ᵥ u) * (v ⬝ᵥ Y ω *ᵥ v)) P ∧
      ∫ ω, (u ⬝ᵥ X ω *ᵥ u) * (v ⬝ᵥ Y ω *ᵥ v) ∂P = c * (v ⬝ᵥ crvA θ u *ᵥ v) := by
  have hq := integral_quad_mul hXY h u
  have e : (fun ω => (u ⬝ᵥ X ω *ᵥ u) * (v ⬝ᵥ Y ω *ᵥ v)) =
      fun ω => ∑ a, ∑ b, v a * v b * ((u ⬝ᵥ X ω *ᵥ u) * Y ω a b) := by
    funext ω
    rw [quad_eq_sum (Y ω), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hi (a : Fin d) : Integrable
      (fun ω => ∑ b, v a * v b * ((u ⬝ᵥ X ω *ᵥ u) * Y ω a b)) P :=
    integrable_finsetSum _ fun b _ => (hq a b).1.const_mul _
  rw [e]
  refine ⟨integrable_finsetSum _ fun a _ => hi a, ?_⟩
  rw [integral_finsetSum _ fun a _ => hi a, quad_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (hq a b).1.const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, (hq a b).2]
  ring

namespace IsCRVPair

variable {X Y : Ω → Matrix (Fin d) (Fin d) ℝ} {θ s k : ℝ}

/-- The pair `(Y, X)`. -/
theorem swap (h : IsCRVPair P X Y θ s k) : IsCRVPair P Y X θ s k where
  gaussian := by
    have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
    exact h.gaussian.map_of_measurable
      ((ContinuousLinearMap.snd ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _)) measurable_swap
  symm_left := h.symm_right
  symm_right := h.symm_left
  centred_left := h.centred_right
  centred_right := h.centred_left
  cov_left := h.cov_right
  cov_right := h.cov_left
  cov_cross i j a b hij hab := by
    simp only [mul_comm (Y _ i j)]
    rw [h.cov_cross a b i j hab hij, crvCov_eq_crvTensor θ hab hij, crvCov_eq_crvTensor θ hij hab,
      crvTensor_comm]

/-- The pair `(X, X)`. -/
theorem diag (h : IsCRVPair P X Y θ s k) : IsCRVPair P X X θ s s where
  gaussian := by
    have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
      inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
    exact h.gaussian.map_of_measurable
      ((ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.fst ℝ _ _))
      (measurable_fst.prodMk measurable_fst)
  symm_left := h.symm_left
  symm_right := h.symm_left
  centred_left := h.centred_left
  centred_right := h.centred_left
  cov_left := h.cov_left
  cov_right := h.cov_left
  cov_cross := h.cov_left

theorem memLp_left (h : IsCRVPair P X Y θ s k) (i j : Fin d) :
    MemLp (fun ω => X ω i j) 2 P := by
  have g : HasGaussianLaw (E := (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ))
    (fun ω => (X ω, Y ω)) P := h.gaussian
  exact ((g.fst.eval i).eval j).memLp_two

theorem integral_left_mul_left (h : IsCRVPair P X Y θ s k) (i j a b : Fin d) :
    ∫ ω, X ω i j * X ω a b ∂P = crvTensor θ i j a b * s :=
  cov_full h.symm_left h.symm_left h.cov_left i j a b

theorem integral_left_mul_right (h : IsCRVPair P X Y θ s k) (i j a b : Fin d) :
    ∫ ω, X ω i j * Y ω a b ∂P = crvTensor θ i j a b * k :=
  cov_full h.symm_left h.symm_right h.cov_cross i j a b

/-- `|k| ≤ s`, by the Cauchy–Schwarz inequality. -/
theorem abs_le (h : IsCRVPair P X Y θ s k) (hd : 0 < d) : |k| ≤ s := by
  let i : Fin d := ⟨0, hd⟩
  have h1 : crvTensor θ i i i i = 1 := by simp [crvTensor]; ring
  have hX := h.memLp_left i i
  have hY := h.swap.memLp_left i i
  have e1 := h.integral_left_mul_left i i i i
  have e2 := h.swap.integral_left_mul_left i i i i
  have e3 := h.integral_left_mul_right i i i i
  rw [h1, one_mul] at e1 e2 e3
  have iX : Integrable (fun ω => X ω i i * X ω i i) P := hX.integrable_mul hX
  have iY : Integrable (fun ω => Y ω i i * Y ω i i) P := hY.integrable_mul hY
  have iXY : Integrable (fun ω => X ω i i * Y ω i i) P := hX.integrable_mul hY
  have key (c : ℝ) (hc : c ^ 2 = 1) : 0 ≤ s + s + 2 * c * k := by
    have h2 : 0 ≤ ∫ ω, (X ω i i + c * Y ω i i) ^ 2 ∂P := integral_nonneg fun ω => sq_nonneg _
    have e : (fun ω => (X ω i i + c * Y ω i i) ^ 2) = fun ω =>
        (X ω i i * X ω i i + Y ω i i * Y ω i i) + 2 * c * (X ω i i * Y ω i i) := by
      funext ω
      linear_combination (Y ω i i) ^ 2 * hc
    have iS : Integrable (fun ω => X ω i i * X ω i i + Y ω i i * Y ω i i) P := iX.add iY
    rwa [e, integral_add iS (iXY.const_mul _), integral_add iX iY, integral_const_mul,
      e1, e2, e3] at h2
  have h3 := key 1 (by norm_num)
  have h4 := key (-1) (by norm_num)
  exact _root_.abs_le.2 ⟨by linarith, by linarith⟩

/-- **Tilting formula**: weighting by `exp (u · X u + v · Y v)` shifts `(X, Y)` by
`(s a_u + k a_v, k a_u + s a_v)`, where `a_u = crvA θ u`. -/
theorem integral_exp_mul (h : IsCRVPair P X Y θ s k) (u v : Fin d → ℝ)
    {g : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → ℝ} (hg : Measurable g) :
    ∫ ω, Real.exp (u ⬝ᵥ X ω *ᵥ u + v ⬝ᵥ Y ω *ᵥ v) * g (X ω, Y ω) ∂P =
      Real.exp ((s * (u ⬝ᵥ u) ^ 2 + s * (v ⬝ᵥ v) ^ 2) / 2 +
        k * ((1 + θ) * (u ⬝ᵥ v) ^ 2 - θ * (u ⬝ᵥ u) * (v ⬝ᵥ v))) *
      ∫ ω, g (X ω + s • crvA θ u + k • crvA θ v, Y ω + k • crvA θ u + s • crvA θ v) ∂P := by
  let Z (p : Bool × Fin d × Fin d) (ω : Ω) : ℝ := bif p.1 then X ω p.2.1 p.2.2 else Y ω p.2.1 p.2.2
  let L : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ →L[ℝ]
      ℝ × (Bool × Fin d × Fin d → ℝ) :=
    { toFun := fun M => (u ⬝ᵥ M.1 *ᵥ u + v ⬝ᵥ M.2 *ᵥ v,
        fun p => bif p.1 then M.1 p.2.1 p.2.2 else M.2 p.2.1 p.2.2)
      map_add' := fun M N => by
        ext p
        · simp only [Prod.fst_add, Prod.snd_add, add_mulVec, dotProduct_add]; ring
        · rcases p with ⟨_ | _, i, j⟩ <;> rfl
      map_smul' := fun c M => by
        ext p
        · simp only [Prod.smul_fst, Prod.smul_snd, smul_mulVec, dotProduct_smul, smul_eq_mul,
            RingHom.id_apply]; ring
        · rcases p with ⟨_ | _, i, j⟩ <;> rfl
      cont := by
        refine Continuous.prodMk ?_ (continuous_pi fun p => ?_)
        · fun_prop
        · rcases p with ⟨_ | _, i, j⟩
          · exact continuous_snd.matrix_elem i j
          · exact continuous_fst.matrix_elem i j }
  have hsec : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have hG : HasGaussianLaw
      (fun ω => (u ⬝ᵥ X ω *ᵥ u + v ⬝ᵥ Y ω *ᵥ v, fun p => Z p ω)) P :=
    h.gaussian.map_of_measurable L L.continuous.measurable
  have hX := h.memLp_left
  have hY := h.swap.memLp_left
  have iXX (i j a b) : Integrable (fun ω => X ω i j * X ω a b) P := (hX i j).integrable_mul (hX a b)
  have iYY (i j a b) : Integrable (fun ω => Y ω i j * Y ω a b) P := (hY i j).integrable_mul (hY a b)
  have iXY (i j a b) : Integrable (fun ω => X ω i j * Y ω a b) P := (hX i j).integrable_mul (hY a b)
  have iYX (i j a b) : Integrable (fun ω => Y ω i j * X ω a b) P := (hY i j).integrable_mul (hX a b)
  have hP := h.gaussian.isProbabilityMeasure
  have hquad0 {W : Ω → Matrix (Fin d) (Fin d) ℝ} (hW : ∀ i j, MemLp (fun ω => W ω i j) 2 P)
      (hW0 : ∀ i j, ∫ ω, W ω i j ∂P = 0) (u : Fin d → ℝ) :
      Integrable (fun ω => u ⬝ᵥ W ω *ᵥ u) P ∧ ∫ ω, u ⬝ᵥ W ω *ᵥ u ∂P = 0 := by
    have hi (i j : Fin d) : Integrable (fun ω => u i * u j * W ω i j) P :=
      ((hW i j).integrable one_le_two).const_mul _
    simp only [quad_eq_sum]
    refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, ?_⟩
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hi i j]
    exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul, hW0, mul_zero]
  have hXq := hquad0 hX h.centred_left u
  have hYq := hquad0 hY h.centred_right v
  have hof (b : Bool) : Measurable fun z : Bool × Fin d × Fin d → ℝ =>
      (Matrix.of fun i j => z (b, i, j) : Matrix (Fin d) (Fin d) ℝ) :=
    show Measurable fun z : Bool × Fin d × Fin d → ℝ =>
      (fun i j => z (b, i, j) : Fin d → Fin d → ℝ) from
    Measurable.of_eval fun i => Measurable.of_eval fun j => measurable_pi_apply (b, i, j)
  have hG' : Measurable fun z : Bool × Fin d × Fin d → ℝ =>
      g (Matrix.of fun i j => z (true, i, j), Matrix.of fun i j => z (false, i, j)) :=
    hg.comp ((hof true).prodMk (hof false))
  have hshift := integral_exp_mul_gaussian_shift
    (v := s * (u ⬝ᵥ u) ^ 2 + s * (v ⬝ᵥ v) ^ 2 +
      2 * (k * ((1 + θ) * (u ⬝ᵥ v) ^ 2 - θ * (u ⬝ᵥ u) * (v ⬝ᵥ v))))
    (m := fun p => bif p.1 then (s • crvA θ u + k • crvA θ v) p.2.1 p.2.2
      else (k • crvA θ u + s • crvA θ v) p.2.1 p.2.2) hG
    (by rw [integral_add hXq.1 hYq.1, hXq.2, hYq.2, add_zero])
    ?_ (fun p => ?_) hG'
  · refine Eq.trans ?_ (hshift.trans ?_)
    · rfl
    · congr 1
      · congr 1; ring
      · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => congrArg g ?_)
        refine Prod.ext ?_ ?_
        · ext i j; simp [Z, add_assoc]
        · ext i j; simp [Z, add_assoc]
  · have q1 := integral_quad_mul_quad iXX h.integral_left_mul_left u u
    have q2 := integral_quad_mul_quad iYY h.swap.integral_left_mul_left v v
    have q3 := integral_quad_mul_quad iXY h.integral_left_mul_right u v
    have e : (fun ω => (u ⬝ᵥ X ω *ᵥ u + v ⬝ᵥ Y ω *ᵥ v) * (u ⬝ᵥ X ω *ᵥ u + v ⬝ᵥ Y ω *ᵥ v)) =
        fun ω => ((u ⬝ᵥ X ω *ᵥ u) * (u ⬝ᵥ X ω *ᵥ u) + (v ⬝ᵥ Y ω *ᵥ v) * (v ⬝ᵥ Y ω *ᵥ v)) +
          2 * ((u ⬝ᵥ X ω *ᵥ u) * (v ⬝ᵥ Y ω *ᵥ v)) := by
      funext ω; ring
    have iS : Integrable (fun ω => (u ⬝ᵥ X ω *ᵥ u) * (u ⬝ᵥ X ω *ᵥ u) +
        (v ⬝ᵥ Y ω *ᵥ v) * (v ⬝ᵥ Y ω *ᵥ v)) P := q1.1.add q2.1
    rw [e, integral_add iS (q3.1.const_mul _), integral_add q1.1 q2.1,
      integral_const_mul, q1.2, q2.2, q3.2]
    simp only [crvA_quad, dotProduct_comm v u]
    ring
  · rcases p with ⟨_ | _, i, j⟩
    · have q1 := integral_quad_mul iXY h.integral_left_mul_right u i j
      have q2 := integral_quad_mul iYY h.swap.integral_left_mul_left v i j
      simp only [Z, Bool.cond_false, add_mul]
      rw [integral_add q1.1 q2.1, q1.2, q2.2]
      rfl
    · have q1 := integral_quad_mul iXX h.integral_left_mul_left u i j
      have q2 := integral_quad_mul iYX h.swap.integral_left_mul_right v i j
      simp only [Z, Bool.cond_true, add_mul]
      rw [integral_add q1.1 q2.1, q1.2, q2.2]
      rfl

end IsCRVPair

end MatrixChaos.Comparisons
