module

public import MatrixChaos.Frozen.Defs.IsJointVersion
public import MatrixChaos.Frozen.Defs.SatisfiesK1
public import MatrixChaos.Frozen.Defs.muI
public import MatrixChaos.Frozen.Defs.muOmega
public import MatrixChaos.Frozen.Defs.muS
public import MatrixChaos.Frozen.Defs.tensorC
import MatrixChaos.Frozen.matrixIntegral_sepChaos_mul_transpose
import MatrixChaos.Separable.Mart.Moments
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The two-point function of `J : E_t(x)` for a skew matrix `J`

Source: *Matrix multiplicative chaos*, (e.pf.cmp.twopt) and the positivity of `g`,
`sections/11-pf-comparisons.tex:40-45`.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos.Comparisons

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀} {β : ℝ}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

/-- The function `r ↦ (d + 2) / (2d) · g(r)` of (e.pf.cmp.twopt). -/
@[expose] noncomputable def skewProfile (d : ℕ) (σS2 σΩ2 r : ℝ) : ℝ :=
  Real.exp (muI σS2 σΩ2 * r) / d + Real.exp (muOmega d σS2 σΩ2 * r) / 2 -
    Real.exp (muS d σS2 σΩ2 * r) * (1 / 2 + 1 / d)

/-- `g(0) = 0`. -/
theorem skewProfile_zero : skewProfile d σS2 σΩ2 0 = 0 := by
  simp only [skewProfile, mul_zero, Real.exp_zero]
  ring

/-- `g > 0` on `(0, ∞)`, by the convexity of the exponential. -/
theorem skewProfile_pos (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    {r : ℝ} (hr : 0 < r) : 0 < skewProfile d σS2 σΩ2 r := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  set w₁ : ℝ := 2 / (d + 2) with hw₁
  set w₂ : ℝ := d / (d + 2) with hw₂
  have hw₁0 : 0 < w₁ := by positivity
  have hw₂0 : 0 < w₂ := by positivity
  have hw : w₁ + w₂ = 1 := by
    rw [hw₁, hw₂]
    field_simp
    ring
  set a := muI σS2 σΩ2 * r with ha
  set c := muOmega d σS2 σΩ2 * r with hc
  have hmean : w₁ * a + w₂ * c =
      muS d σS2 σΩ2 * r + 4 * d * σΩ2 / ((d - 1) * (d + 2)) * r := by
    rw [ha, hc, hw₁, hw₂, muI, muOmega, muS]
    field_simp
    ring
  have key : Real.exp (muS d σS2 σΩ2 * r) < w₁ * Real.exp a + w₂ * Real.exp c := by
    rcases hΩ.eq_or_lt with h0 | hpos
    · have hSpos : 0 < σS2 := hS.lt_of_ne fun h => hne (by rw [← h, ← h0])
      have hac : a ≠ c := by
        have : c < a := by
          rw [ha, hc, muI, muOmega, ← h0]
          refine mul_lt_mul_of_pos_right ?_ hr
          rw [add_zero, zero_sub]
          exact (div_neg_of_neg_of_pos (neg_lt_zero.2 hSpos) hd1).trans hSpos
        exact this.ne'
      have h := strictConvexOn_exp.2 (Set.mem_univ a) (Set.mem_univ c) hac hw₁0 hw₂0 hw
      simp only [smul_eq_mul] at h
      rw [hmean, ← h0] at h
      rw [← h0]
      simpa only [mul_zero, zero_div, zero_mul, add_zero] using h
    · have h := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ c) hw₁0.le hw₂0.le hw
      simp only [smul_eq_mul] at h
      rw [hmean] at h
      refine lt_of_lt_of_le (Real.exp_lt_exp.2 (lt_add_of_pos_right _ ?_)) h
      positivity
  have heq : skewProfile d σS2 σΩ2 r =
      (d + 2) / (2 * d) * (w₁ * Real.exp a + w₂ * Real.exp c - Real.exp (muS d σS2 σΩ2 * r)) := by
    rw [skewProfile, ← ha, ← hc, hw₁, hw₂]
    field_simp
  rw [heq]
  exact mul_pos (by positivity) (sub_pos.2 key)

/-- `J : E_t(x)` is square integrable. -/
theorem memLp_skew_entrySum (hE' : IsJointVersion hX β E') (J : Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun ω => ∑ i, ∑ j, J i j * E' t ω x i j) 2 P :=
  memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ =>
    (Separable.sepMart_memLp_entry hE' t x i j).const_mul (J i j)

/-- (e.pf.cmp.twopt): the two-point function of `J : E_t` for skew `J`. -/
theorem integral_skew_entrySum_mul (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2)
    (hne : (σS2, σΩ2) ≠ (0, 0)) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsJointVersion hX β E') {J : Matrix (Fin d) (Fin d) ℝ} (hJ : Jᵀ = -J) (t : ℝ≥0)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (∑ i, ∑ j, J i j * E' t ω x i j) * (∑ k, ∑ l, J k l * E' t ω y k l) ∂P =
      (∑ i, ∑ j, J i j ^ 2) * skewProfile d σS2 σΩ2 (β ^ 2 * kernelK k₀ t x y) := by
  have hJ' (i j : Fin d) : J j i = -J i j := congrFun (congrFun hJ i) j
  have hdiag (i : Fin d) : J i i = 0 := by linarith [hJ' i i]
  have hmem (z : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
      MemLp (fun ω => J i j * E' t ω z i j) 2 P :=
    (Separable.sepMart_memLp_entry hE' t z i j).const_mul (J i j)
  have hrow (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
      MemLp (fun ω => ∑ j, J i j * E' t ω z i j) 2 P :=
    memLp_finsetSum _ fun j _ => hmem z i j
  have hint (i k : Fin d) : Integrable (fun ω =>
      (∑ j, J i j * E' t ω x i j) * (∑ l, J k l * E' t ω y k l)) P :=
    (hrow x i).integrable_mul (hrow y k)
  set a := Real.exp (β ^ 2 * muI σS2 σΩ2 * kernelK k₀ t x y) with ha
  set b := Real.exp (β ^ 2 * muS d σS2 σΩ2 * kernelK k₀ t x y) with hb
  set c := Real.exp (β ^ 2 * muOmega d σS2 σΩ2 * kernelK k₀ t x y) with hc
  have htwo (i k : Fin d) :
      ∫ ω, (∑ j, J i j * E' t ω x i j) * (∑ l, J k l * E' t ω y k l) ∂P =
        (∑ j, J i j * J k j) / d * a * (1 : Matrix (Fin d) (Fin d) ℝ) i k +
          b * (-(J i k ^ 2) / 2 - (∑ j, J i j * J k j) / d * (1 : Matrix (Fin d) (Fin d) ℝ) i k) +
          c * (J i k ^ 2 / 2) := by
    have h := (matrixIntegral_sepChaos_mul_transpose hd hS hΩ hne hk₀ hk₀1 hX β t x y
      (vecMulVec (J i) (J k))).2
    have h' := congrFun (congrFun h i) k
    have htr : (vecMulVec (J i) (J k)).trace = ∑ j, J i j * J k j := rfl
    simp only [matrixIntegral, of_apply, Matrix.add_apply, Matrix.smul_apply, symTracelessPart,
      skewPart, Matrix.sub_apply, transpose_apply, vecMulVec_apply, smul_eq_mul, htr, ← ha, ← hb,
      ← hc] at h'
    rw [hdiag i, hJ' i k] at h'
    have hval : ∫ ω, (∑ j, J i j * E' t ω x i j) * (∑ l, J k l * E' t ω y k l) ∂P =
        ∫ ω, (sepChaos hX β t x ω * vecMulVec (J i) (J k) * (sepChaos hX β t y ω)ᵀ) i k ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hE'.2 t x, hE'.2 t y] with ω hx hy
      rw [← hx, ← hy, mul_vecMulVec, vecMulVec_mul, vecMulVec_apply, vecMul_transpose]
      simp only [mulVec, dotProduct, mul_comm (J i _), mul_comm (J k _)]
    rw [hval, h']
    ring
  have hexp (μ : ℝ) :
      Real.exp (μ * (β ^ 2 * kernelK k₀ t x y)) = Real.exp (β ^ 2 * μ * kernelK k₀ t x y) := by
    ring_nf
  have hsum : ∫ ω, (∑ i, ∑ j, J i j * E' t ω x i j) * (∑ k, ∑ l, J k l * E' t ω y k l) ∂P =
      ∑ i, ∑ k, ∫ ω, (∑ j, J i j * E' t ω x i j) * (∑ l, J k l * E' t ω y k l) ∂P := by
    simp_rw [Finset.sum_mul_sum (s := Finset.univ) (t := Finset.univ)
      (f := fun i => ∑ j, J i j * E' t _ x i j) (g := fun k => ∑ l, J k l * E' t _ y k l)]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint i k]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun k _ => hint i k
  have htr : ∑ i, ∑ k, (∑ j, J i j * J k j) * (1 : Matrix (Fin d) (Fin d) ℝ) i k =
      ∑ i, ∑ j, J i j ^ 2 := by
    simp [Matrix.one_apply, pow_two]
  have hsplit (i k : Fin d) :
      (∑ j, J i j * J k j) / d * a * (1 : Matrix (Fin d) (Fin d) ℝ) i k +
          b * (-(J i k ^ 2) / 2 - (∑ j, J i j * J k j) / d * (1 : Matrix (Fin d) (Fin d) ℝ) i k) +
          c * (J i k ^ 2 / 2) =
        (a / d - b / d) * ((∑ j, J i j * J k j) * (1 : Matrix (Fin d) (Fin d) ℝ) i k) +
          (c / 2 - b / 2) * J i k ^ 2 := by
    ring
  rw [hsum]
  simp only [htwo, hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [htr, skewProfile, hexp, hexp, hexp, ← ha, ← hb, ← hc]
  ring

end MatrixChaos.Comparisons
