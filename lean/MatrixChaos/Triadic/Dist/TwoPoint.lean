module

public import MatrixChaos.Triadic.Mart.Field
public import MatrixChaos.Triadic.Mart.Correlation
public import MatrixChaos.Frozen.Defs.frob
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import MatrixChaos.Triadic.Mart.TwoPoint
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! # Two-point moments of the triadic product

The scalar two-point kernel `T_N(x - y) = d⁻¹ E[E_N(x) : E_N(y)]` of the triadic product, the
two-point moment of an increment `E_m - E_n` (martingale orthogonality), and the convergence of
`T_N(z)` as `N → ∞` for `z ≠ 0` (Proposition 4.10(i)). -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal

namespace MatrixChaos.Triadic

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {β : ℝ}

/-- The two-point kernel `∏_{k ≤ N} τ(k₀(3^k z) / k₀(0))` of the triadic product. -/
@[expose] noncomputable def triadicDistKernel (P : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (k₀ : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ) (N : ℕ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ k ∈ Finset.range (N + 1), triadicTau (P := P) (X := X) β (k₀ ((3 : ℝ) ^ k • z) / k₀ 0)

private theorem integrable_triadicE_mul [IsProbabilityMeasure P]
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hm : mBeta P X β ≠ 0) (m n : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    Integrable (fun ω => triadicE P X β m ω x i j * triadicE P X β n ω y i j) P :=
  (memLp_triadicE_section hX hm m x i j (p := 2) (by norm_num)).integrable_mul
    (memLp_triadicE_section hX hm n y i j (p := 2) (by norm_num))

/-- The expected Frobenius pairing of two values of the triadic product, entry by entry. -/
theorem integral_frob_triadicE_eq_sum [IsProbabilityMeasure P]
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hm : mBeta P X β ≠ 0) (m n : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω => frob (triadicE P X β m ω x) (triadicE P X β n ω y)) P ∧
      (∫ ω, frob (triadicE P X β m ω x) (triadicE P X β n ω y) ∂P) =
        ∑ i, ∑ j, ∫ ω, triadicE P X β m ω x i j * triadicE P X β n ω y i j ∂P := by
  simp only [frob_eq_sum_entries]
  have h (i j : Fin d) := integrable_triadicE_mul hX hm m n x y i j
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h i j

/-- `E[E_N(x) : E_N(y)] = d T_N(x - y)`. -/
theorem integral_frob_triadicE_pair [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : ∀ k, Measurable (X k)) (hk : SatisfiesK1 k₀)
    (hm : mBeta P X β ≠ 0) (n : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, frob (triadicE P X β n ω x) (triadicE P X β n ω y) ∂P) =
      d * triadicDistKernel P X k₀ β n (x - y) := by
  rw [(integral_frob_triadicE_eq_sum hX hm n n x y).2]
  have h (i : Fin d) : (∑ j, ∫ ω, triadicE P X β n ω x i j * triadicE P X β n ω y i j ∂P) =
      triadicDistKernel P X k₀ β n (x - y) := by
    have hpair := congrFun (congrFun (matrixIntegral_triadicE_pair hd hX hXm hk hm n x y) i) i
    change (∫ ω, (triadicE P X β n ω x * (triadicE P X β n ω y)ᵀ) i i ∂P) =
      triadicDistKernel P X k₀ β n (x - y) * (1 : Matrix (Fin d) (Fin d) ℝ) i i at hpair
    rw [Matrix.one_apply_eq, mul_one] at hpair
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at hpair
    rwa [integral_finsetSum _ fun j _ => integrable_triadicE_mul hX hm n n x y i j] at hpair
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Martingale orthogonality: for `n ≤ m`, `E[E_m(x) : E_n(y)] = E[E_n(x) : E_n(y)]`. -/
private theorem integral_frob_triadicE_cross [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : ∀ k, Measurable (X k))
    (hm : mBeta P X β ≠ 0) {n m : ℕ} (hnm : n ≤ m) (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, frob (triadicE P X β m ω x) (triadicE P X β n ω y) ∂P) =
      ∫ ω, frob (triadicE P X β n ω x) (triadicE P X β n ω y) ∂P := by
  rw [(integral_frob_triadicE_eq_sum hX hm m n x y).2,
    (integral_frob_triadicE_eq_sum hX hm n n x y).2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hx := martingale_triadicE_section hd hX hXm hm x i j
  have hy := (martingale_triadicE_section hd hX hXm hm y i j).stronglyAdapted n
  have hpull := condExp_mul_of_stronglyMeasurable_right (μ := P) hy
    (integrable_triadicE_mul hX hm m n x y i j)
    ((memLp_triadicE_section hX hm m x i j (p := 2) (by norm_num)).integrable (by norm_num))
  rw [← integral_condExp ((fieldFiltration P X hXm).le n)]
  refine integral_congr_ae (hpull.trans ?_)
  filter_upwards [hx.condExp_ae_eq hnm] with ω hω
  rw [Pi.mul_apply, hω]

/-- The two-point moment of an increment: for `n ≤ m`,
`E[(E_m - E_n)(x) : (E_m - E_n)(y)] = d (T_m - T_n)(x - y)`. -/
theorem integral_frob_triadicE_sub [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : ∀ k, Measurable (X k)) (hk : SatisfiesK1 k₀)
    (hm : mBeta P X β ≠ 0) {n m : ℕ} (hnm : n ≤ m) (x y : EuclideanSpace ℝ (Fin d)) :
    (∫ ω, frob (triadicE P X β m ω x - triadicE P X β n ω x)
        (triadicE P X β m ω y - triadicE P X β n ω y) ∂P) =
      d * (triadicDistKernel P X k₀ β m (x - y) - triadicDistKernel P X k₀ β n (x - y)) := by
  have hexp (ω : Ω) : frob (triadicE P X β m ω x - triadicE P X β n ω x)
        (triadicE P X β m ω y - triadicE P X β n ω y) =
      frob (triadicE P X β m ω x) (triadicE P X β m ω y) -
        frob (triadicE P X β m ω x) (triadicE P X β n ω y) -
        frob (triadicE P X β m ω y) (triadicE P X β n ω x) +
        frob (triadicE P X β n ω x) (triadicE P X β n ω y) := by
    simp only [frob_eq_sum_entries, Matrix.sub_apply, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h (a b : ℕ) (u v : EuclideanSpace ℝ (Fin d)) :=
    (integral_frob_triadicE_eq_sum (P := P) hX hm a b u v).1
  have hsym : (∫ ω, frob (triadicE P X β n ω y) (triadicE P X β n ω x) ∂P) =
      ∫ ω, frob (triadicE P X β n ω x) (triadicE P X β n ω y) ∂P := by
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [frob_eq_sum_entries, mul_comm]
  have h₁ : Integrable (fun ω => frob (triadicE P X β m ω x) (triadicE P X β m ω y) -
      frob (triadicE P X β m ω x) (triadicE P X β n ω y)) P := (h m m x y).sub (h m n x y)
  have h₂ : Integrable (fun ω => frob (triadicE P X β m ω x) (triadicE P X β m ω y) -
      frob (triadicE P X β m ω x) (triadicE P X β n ω y) -
      frob (triadicE P X β m ω y) (triadicE P X β n ω x)) P := h₁.sub (h m n y x)
  simp_rw [hexp]
  rw [integral_add h₂ (h n n x y), integral_sub h₁ (h m n y x),
    integral_sub (h m m x y) (h m n x y),
    integral_frob_triadicE_cross hd hX hXm hm hnm x y,
    integral_frob_triadicE_cross hd hX hXm hm hnm y x, hsym,
    integral_frob_triadicE_pair hd hX hXm hk hm m, integral_frob_triadicE_pair hd hX hXm hk hm n]
  ring

/-- Away from the origin the two-point kernel converges as `N → ∞` (an absolutely convergent
infinite product). -/
theorem exists_tendsto_triadicDistKernel [IsProbabilityMeasure P] (hd : 2 ≤ d)
    (hX : IsTriadicNoise P X σS2 σΩ2 k₀) (hXm : Measurable (fun ω => X 0 ω 0))
    (hk : SatisfiesK1 k₀) (hm : mBeta P X β ≠ 0) {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    ∃ T, Tendsto (fun N => triadicDistKernel P X k₀ β N z) atTop (𝓝 T) := by
  obtain ⟨L, hL0, hL⟩ := abs_triadicTau_sub_one_le hd hX hXm hm
  have hκ : 0 < k₀ 0 := hk.2.2.2.1
  have hpos := hk.2.2.1
  obtain ⟨_, α, _, C₁, _, hα, _, hC₁, _, hfar⟩ := hk.2.2.2.2
  let f (k : ℕ) := triadicTau (P := P) (X := X) β (k₀ ((3 : ℝ) ^ k • z) / k₀ 0) - 1
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hq : (3 : ℝ) ^ (-α) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hf : Summable fun k => ‖f k‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((summable_geometric_of_lt_one (by positivity) hq).mul_left
        (L * (C₁ * ‖z‖ ^ (-α) / k₀ 0)))
    have hρ : |k₀ ((3 : ℝ) ^ k • z) / k₀ 0| ≤ 1 := by
      rw [abs_div, abs_of_pos hκ, div_le_one hκ]
      exact abs_kernel_le_at_zero hpos _
    have hdecay : |k₀ ((3 : ℝ) ^ k • z)| ≤ C₁ * ‖z‖ ^ (-α) * ((3 : ℝ) ^ (-α)) ^ k := by
      refine (hfar _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc,
        Real.rpow_pow_comm (by norm_num), mul_comm (‖z‖ ^ (-α)),
        ← Real.mul_rpow (by positivity) hz'.le]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith) (by linarith)) hC₁.le
    refine (hL _ hρ).trans ?_
    rw [abs_div, abs_of_pos hκ]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdecay hκ.le) hL0).trans_eq ?_
    ring
  have hmul := (multipliable_one_add_of_summable hf).tendsto_prod_tprod_nat
  refine ⟨_, (hmul.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_⟩
  exact Finset.prod_congr rfl fun k _ => add_sub_cancel _ _

end MatrixChaos.Triadic
