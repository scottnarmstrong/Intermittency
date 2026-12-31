module

public import MatrixChaos.Composition.Double.Coupling2.Backward
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.jacobian
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Composition.NvJacobian.Entry

/-! # The transposed Jacobian of the backward scheme against the Euler product at the frozen position

Summing `E|𝒥_N e_i - 𝒩_N e_i|² ≤ C γ` over `i` (`IsCompNoise.exists_coupleBack_vec`): the entries of
the Euler product of the transposed Jacobians of `W` at `x` are `(𝒩_N e_i)_j`, and those of the
transposed Jacobian of the backward scheme are `(𝒥_N e_i)_j` (`sections/07-pf-composition.tex:3, 68`). The
constant depends only on `d`, `Q` and `Λ`: not on the probability space, `W`, the horizon `u`, `N`, `γ`, `g`
or `x`.
-/

public section

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

omit [MeasurableSpace Ω] in
/-- The rows of the matrix of the frozen-position products are the products of the rows. -/
private theorem couple_nvec_matrix (V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 → ℝ≥0 → ℝ) (τ : ℕ → ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) (ω : Ω) (k : ℕ) :
    Matrix.of (fun i j => coupleNVec V b τ x (EuclideanSpace.single i 1) k ω j) =
      ((List.range k).map fun m => 1 + b (τ m) (τ (m + 1)) •
        (jacobian (fun y => ((V (τ (m + 1)) ω y - V (τ m) ω y : EuclideanSpace ℝ (Fin d)) :
          Fin d → ℝ)) x)ᵀ).prod := by
  induction k with
  | zero =>
    ext i j
    simp [coupleNVec, Matrix.one_apply, eq_comm]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ← ih]
    ext i j
    set n := coupleNVec V b τ x (EuclideanSpace.single i 1) k ω
    have hn : n = ∑ l, n l • EuclideanSpace.single l (1 : ℝ) := by
      simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
        ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr n).symm
    have hD : (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x n) j =
        ∑ l, n l * fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x (EuclideanSpace.single l 1) j := by
      conv_lhs => rw [hn]
      simp
    have e : coupleNVec V b τ x (EuclideanSpace.single i 1) (k + 1) ω j =
        n j + b (τ k) (τ (k + 1)) * (fderiv ℝ (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) x n) j := rfl
    simp only [List.map_singleton, List.prod_singleton, Matrix.mul_apply, Matrix.of_apply,
      Matrix.add_apply, Matrix.smul_apply, nvJac_apply_fderiv, smul_eq_mul, mul_add, sum_add_distrib,
      Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [e, hD, mul_sum]
    simp only [sum_ite_eq', mem_univ, ite_true]
    exact congrArg _ (sum_congr rfl fun l _ => (mul_left_comm _ _ _).symm)

private theorem couple_rev_range {α : Type*} (N : ℕ) (f : ℕ → α) :
    (List.range N).reverse.map f = (List.range N).map fun m => f (N - 1 - m) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getElem_reverse]

/-- The Jacobian of the backward scheme against the Euler product at the frozen position, with
weights `g`: `E|(𝒥_N)ᵗ - ∏_j (1 + g(jh)^{1/2} Δ_jᵗ)|_F² ≤ C γ`, mesh `h = u / N ≤ 1`, `∑ g(jh) h ≤ Λ`. -/
theorem IsCompNoise.integral_frobNorm_jacobian_compEulerBack_sub_le_gen_uniform (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (Λ : ℝ) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ u : ℝ≥0, ∀ γ : ℝ, 0 < γ → ∀ g : ℝ≥0 → ℝ, (∀ r, 0 ≤ g r ∧ g r ≤ γ) →
      ∀ N : ℕ, 0 < N → (u : ℝ) ≤ N → ∑ j ∈ range N, g (j * u / N) * ((u : ℝ) / N) ≤ Λ →
      ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => frobNorm ((jacobian (fun y => (compEulerBack W g 0 u N ω y : Fin d → ℝ)) x)ᵀ -
        ((List.range N).reverse.map fun j : ℕ => 1 + Real.sqrt (g ((j : ℝ≥0) * u / N)) •
          meshIncrement (fun r ω => (jacobian (fun y => (W r ω y : Fin d → ℝ)) x)ᵀ) u N j ω).prod) ^ 2) P ∧
      ∫ ω, frobNorm ((jacobian (fun y => (compEulerBack W g 0 u N ω y : Fin d → ℝ)) x)ᵀ -
        ((List.range N).reverse.map fun j : ℕ => 1 + Real.sqrt (g ((j : ℝ≥0) * u / N)) •
          meshIncrement (fun r ω => (jacobian (fun y => (W r ω y : Fin d → ℝ)) x)ᵀ) u N j ω).prod) ^ 2
        ∂P ≤ C * γ := by
  obtain ⟨C, hC, hvec⟩ := IsCompNoise.exists_coupleBack_vec hd hQ Λ
  refine ⟨d * C, fun {Ω} _ P _ W hW u γ hγ g hg N hN hu1 hΛ x => ?_⟩
  have hv i := hvec P W hW u γ hγ g hg N hN hu1 hΛ x (EuclideanSpace.single i 1) (by simp)
  set τ : ℕ → ℝ≥0 := fun k => (k : ℝ≥0) * u / N
  have hP (ω : Ω) : ((List.range N).reverse.map fun j : ℕ => 1 + Real.sqrt (g ((j : ℝ≥0) * u / N)) •
      meshIncrement (fun r ω => (jacobian (fun y => (W r ω y : Fin d → ℝ)) x)ᵀ) u N j ω).prod =
      Matrix.of (fun i j => coupleNVec (revNoise W u) (fun _ a' => Real.sqrt (g (u - a'))) τ x
        (EuclideanSpace.single i 1) N ω j) := by
    rw [couple_nvec_matrix, couple_rev_range]
    refine congrArg List.prod (List.map_congr_left fun m hm => ?_)
    obtain ⟨e1, e2⟩ := couple_back_time (u := u) (List.mem_range.1 hm)
    have hf (a : ℝ≥0) : DifferentiableAt ℝ (W a ω) x := (hW.smooth a ω).differentiable (by simp) x
    simp only [couple_back_incr]
    show _ = 1 + Real.sqrt (g (u - ((m + 1 : ℕ) : ℝ≥0) * u / N)) • _
    rw [e1, e2]
    congr 3
    ext p q
    simp only [meshIncrement, Matrix.sub_apply, nvJac_apply_fderiv]
    rw [fderiv_fun_sub (hf _) (hf _)]
    rfl
  have hpt (ω : Ω) : frobNorm ((jacobian (fun y => (compEulerBack W g 0 u N ω y : Fin d → ℝ)) x)ᵀ -
      ((List.range N).reverse.map fun j : ℕ => 1 + Real.sqrt (g ((j : ℝ≥0) * u / N)) •
        meshIncrement (fun r ω => (jacobian (fun y => (W r ω y : Fin d → ℝ)) x)ᵀ) u N j ω).prod) ^ 2 =
      ∑ i, ‖fderiv ℝ (compEulerBack W g 0 u N ω) x (EuclideanSpace.single i 1) -
        coupleNVec (revNoise W u) (fun _ a' => Real.sqrt (g (u - a'))) τ x
          (EuclideanSpace.single i 1) N ω‖ ^ 2 := by
    rw [hP, frobNorm_sq_eq_sum_entries]
    refine sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Matrix.sub_apply, nvJac_apply_fderiv, Matrix.of_apply, Real.norm_eq_abs, sq_abs,
      PiLp.sub_apply]
  simp only [hpt]
  have hi i := (hv i).1.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
  refine ⟨integrable_finsetSum _ fun i _ => hi i, ?_⟩
  rw [integral_finsetSum _ fun i _ => hi i]
  refine (sum_le_sum fun i _ => (hv i).2).trans (le_of_eq ?_)
  simp
  ring

/-- **The inequality for the backward Euler scheme** (`sections/07-pf-composition.tex:60-69`): with `g ≡ γ`,
`u ≤ Λ / γ` and mesh `u / N ≤ 1`, the transposed Jacobian of the `N`-th backward scheme at `x` is within `C γ`
in `L²` of the Euler product of the transposed Jacobians of `W` at `x`; `C` does not depend on `N`, `γ`, `x`. -/
theorem IsCompNoise.integral_frobNorm_jacobian_compEulerBack_sub_le_uniform (hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (Λ : ℝ) :
    ∃ C : ℝ, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), IsCompNoise P W Q →
      ∀ γ : ℝ, 0 < γ → ∀ u : ℝ≥0, (u : ℝ) ≤ Λ / γ → ∀ N : ℕ, 0 < N → (u : ℝ) ≤ N →
      ∀ x : EuclideanSpace ℝ (Fin d),
      Integrable (fun ω => frobNorm ((jacobian (fun y =>
        (compEulerBack W (fun _ => γ) 0 u N ω y : Fin d → ℝ)) x)ᵀ -
        eulerProduct (fun r ω => (jacobian (fun y => (W r ω y : Fin d → ℝ)) x)ᵀ) (Real.sqrt γ) u N ω) ^ 2) P ∧
      ∫ ω, frobNorm ((jacobian (fun y => (compEulerBack W (fun _ => γ) 0 u N ω y : Fin d → ℝ)) x)ᵀ -
        eulerProduct (fun r ω => (jacobian (fun y => (W r ω y : Fin d → ℝ)) x)ᵀ) (Real.sqrt γ) u N ω) ^ 2
        ∂P ≤ C * γ := by
  obtain ⟨C, hC⟩ := IsCompNoise.integral_frobNorm_jacobian_compEulerBack_sub_le_gen_uniform hd hQ Λ
  refine ⟨C, fun {Ω} _ P _ W hW γ hγ u hu N hN hu1 x =>
    hC P W hW u γ hγ (fun _ => γ) (fun _ => ⟨hγ.le, le_rfl⟩) N hN hu1 ?_ x⟩
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [sum_const, card_range, nsmul_eq_mul]
  calc (N : ℝ) * (γ * ((u : ℝ) / N)) = u * γ := by field_simp
    _ ≤ Λ := (le_div_iff₀ hγ).1 hu

end MatrixChaos
