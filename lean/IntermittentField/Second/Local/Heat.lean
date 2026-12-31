module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Gaussian Fourier integrals and the time integrals of Lemma 13.3

`soloc_G ι t v = ∫ ∏_r p_{ι r} e^{i p·v - t|p|²} dp` is the derivative of order `n` of the heat
kernel. It decays like a Gaussian, and integrating in `t` gives the decay of the convolutions with the
homogeneous kernels, `sections/10-second.tex:122-124` (`soloc_far`).
-/

public section

open MeasureTheory Real Complex Set Matrix
open scoped Nat

namespace IntermittentField

variable {d n : ℕ}

private theorem soloc_int_pow (n : ℕ) : Integrable fun q : ℝ ↦ |q| ^ n * Real.exp (-q ^ 2) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (n : ℝ))
    (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  refine h.norm.congr (Filter.Eventually.of_forall fun q ↦ ?_)
  simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private noncomputable def soloc_F (n : ℕ) (x : ℝ) : ℂ :=
  ∫ q : ℝ, (q : ℂ) ^ n * cexp (-(q : ℂ) ^ 2 + I * x * q)

private theorem soloc_F_norm (n : ℕ) (x q : ℝ) :
    ‖(q : ℂ) ^ n * cexp (-(q : ℂ) ^ 2 + I * x * q)‖ = |q| ^ n * Real.exp (-q ^ 2) := by
  have h : -(q : ℂ) ^ 2 + I * x * q = ((-q ^ 2 : ℝ) : ℂ) + ((x * q : ℝ) : ℂ) * I := by
    push_cast; ring
  have h1 : ((-q ^ 2 : ℝ) : ℂ).re = -q ^ 2 := Complex.ofReal_re _
  rw [h, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, add_re,
    h1, re_ofReal_mul, I_re, mul_zero, add_zero]

private theorem soloc_F_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (soloc_F n) (I * soloc_F (n + 1) x) x := by
  have hm : ∀ (m : ℕ) (y : ℝ), AEStronglyMeasurable
      (fun q : ℝ ↦ (q : ℂ) ^ m * cexp (-(q : ℂ) ^ 2 + I * y * q)) volume := fun m y ↦
    (by fun_prop : Continuous _).aestronglyMeasurable
  have hi : ∀ (m : ℕ) (y : ℝ), Integrable
      (fun q : ℝ ↦ (q : ℂ) ^ m * cexp (-(q : ℂ) ^ 2 + I * y * q)) := fun m y ↦
    (soloc_int_pow m).mono' (hm m y)
      (Filter.Eventually.of_forall fun q ↦ (soloc_F_norm m y q).le)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
    (F := fun y q ↦ (q : ℂ) ^ n * cexp (-(q : ℂ) ^ 2 + I * y * q))
    (F' := fun y q ↦ I * ((q : ℂ) ^ (n + 1) * cexp (-(q : ℂ) ^ 2 + I * y * q)))
    (bound := fun q ↦ |q| ^ (n + 1) * Real.exp (-q ^ 2)) (x₀ := x) Filter.univ_mem
    (Filter.Eventually.of_forall fun y ↦ hm n y) (hi n x)
    ((hm (n + 1) x).const_mul I)
    (Filter.Eventually.of_forall fun q y _ ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, soloc_F_norm])
    (soloc_int_pow (n + 1))
    (Filter.Eventually.of_forall fun q y _ ↦ by
      have h1 : HasDerivAt (fun y : ℝ ↦ -(q : ℂ) ^ 2 + I * y * q) (I * q) y := by
        simpa using ((((hasDerivAt_id y).ofReal_comp).const_mul I).mul_const (q : ℂ)).const_add
          (-(q : ℂ) ^ 2)
      refine (h1.cexp.const_mul ((q : ℂ) ^ n)).congr_deriv ?_
      ring)).2
  rw [integral_const_mul] at h
  exact h

private theorem soloc_F_zero (x : ℝ) :
    soloc_F 0 x = (π : ℂ) ^ (1 / 2 : ℂ) * cexp (-(x : ℂ) ^ 2 / 4) := by
  have h := integral_cexp_quadratic (b := -1) (by simp) (I * x) 0
  simp only [soloc_F, pow_zero, one_mul]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)) (h.trans ?_)
  · simp
  · rw [neg_neg, div_one, zero_sub, mul_pow, I_sq]
    congr 2
    ring

private theorem soloc_F_poly (n : ℕ) : ∃ P : Polynomial ℂ, ∀ x : ℝ,
    soloc_F n x = P.eval (x : ℂ) * cexp (-(x : ℂ) ^ 2 / 4) := by
  induction n with
  | zero => exact ⟨.C ((π : ℂ) ^ (1 / 2 : ℂ)), fun x ↦ by rw [soloc_F_zero, Polynomial.eval_C]⟩
  | succ n ih =>
    obtain ⟨P, hP⟩ := ih
    refine ⟨.C (-I) * (P.derivative - .C (1 / 2) * .X * P), fun x ↦ ?_⟩
    have h1 : HasDerivAt (fun z : ℂ ↦ P.eval z * cexp (-z ^ 2 / 4))
        (P.derivative.eval (x : ℂ) * cexp (-(x : ℂ) ^ 2 / 4) + P.eval (x : ℂ) *
          (cexp (-(x : ℂ) ^ 2 / 4) * (-(2 * (x : ℂ)) / 4))) (x : ℂ) := by
      refine (P.hasDerivAt _).mul (HasDerivAt.cexp ?_)
      simpa using ((hasDerivAt_pow 2 (x : ℂ)).neg).div_const 4
    have h2 := (soloc_F_deriv n x).unique
      (h1.comp_ofReal.congr_of_eventuallyEq (Filter.Eventually.of_forall hP))
    have h3 : soloc_F (n + 1) x = -I * (I * soloc_F (n + 1) x) := by
      rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
    rw [h3, h2]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    ring

private theorem soloc_F_le (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ,
    ‖soloc_F n x‖ ≤ C * Real.exp (-x ^ 2 / 8) := by
  obtain ⟨P, hP⟩ := soloc_F_poly n
  refine ⟨∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * (1 + 8 ^ i * i !),
    Finset.sum_nonneg fun i _ ↦ by positivity, fun x ↦ ?_⟩
  have hexp : ‖cexp (-(x : ℂ) ^ 2 / 4)‖ = Real.exp (-x ^ 2 / 8) * Real.exp (-x ^ 2 / 8) := by
    rw [show (-(x : ℂ) ^ 2 / 4) = ((-x ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal, ← Real.exp_add]
    congr 1
    ring
  have hmono : ∀ i : ℕ, |x| ^ i * Real.exp (-x ^ 2 / 8) ≤ 1 + 8 ^ i * i ! := by
    intro i
    have h1 : |x| ^ i ≤ 1 + (x ^ 2) ^ i := by
      rw [← sq_abs, ← pow_mul]
      rcases le_total |x| 1 with h | h
      · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ h (by omega)).trans (le_add_of_nonneg_left zero_le_one)
    have h2 : (x ^ 2) ^ i ≤ 8 ^ i * i ! * Real.exp (x ^ 2 / 8) := by
      have := Real.pow_div_factorial_le_exp (x ^ 2 / 8) (by positivity) i
      rw [div_le_iff₀ (by positivity), div_pow, div_le_iff₀ (by positivity)] at this
      linarith
    have h3 : Real.exp (x ^ 2 / 8) * Real.exp (-x ^ 2 / 8) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have h4 : Real.exp (-x ^ 2 / 8) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
    calc |x| ^ i * Real.exp (-x ^ 2 / 8)
        ≤ (1 + 8 ^ i * i ! * Real.exp (x ^ 2 / 8)) * Real.exp (-x ^ 2 / 8) := by
          gcongr; exact h1.trans (by gcongr)
      _ = Real.exp (-x ^ 2 / 8) + 8 ^ i * i ! := by
          rw [add_mul, one_mul, mul_assoc, h3, mul_one]
      _ ≤ 1 + 8 ^ i * i ! := by gcongr
  rw [hP, norm_mul, hexp, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Polynomial.eval_eq_sum_range]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (Real.exp_pos _).le).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hmono i) (norm_nonneg _)

/-- `∫ ∏_r p_{ι r} e^{i p·v - t|p|²} dp`. -/
@[expose] noncomputable def soloc_G (ι : Fin n → Fin d) (t : ℝ) (v : Fin d → ℝ) : ℂ :=
  ∫ p : Fin d → ℝ, (∏ r, (p (ι r) : ℂ)) * cexp (I * (p ⬝ᵥ v : ℝ) - t * (p ⬝ᵥ p : ℝ))

private theorem soloc_G_one_prod (ι : Fin n → Fin d) (y : Fin d → ℝ) :
    soloc_G ι 1 y = ∏ i, soloc_F (Finset.univ.filter fun r ↦ ι r = i).card (y i) := by
  unfold soloc_G soloc_F
  rw [← integral_fintype_prod_volume_eq_prod
    (f := fun (i : Fin d) (q : ℝ) ↦ (q : ℂ) ^ (Finset.univ.filter fun r ↦ ι r = i).card *
      cexp (-(q : ℂ) ^ 2 + I * (y i) * q))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  have h1 : ∏ r, (p (ι r) : ℂ) =
      ∏ i, (p i : ℂ) ^ (Finset.univ.filter fun r ↦ ι r = i).card := by
    rw [← Finset.prod_fiberwise Finset.univ ι fun r ↦ (p (ι r) : ℂ)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.1 hr).2], Finset.prod_const]
  have h2 : I * (p ⬝ᵥ y : ℝ) - ((1 : ℝ) : ℂ) * (p ⬝ᵥ p : ℝ) =
      ∑ i, (-(p i : ℂ) ^ 2 + I * (y i) * (p i)) := by
    simp only [dotProduct]
    push_cast
    rw [one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp only [h1, h2, Complex.exp_sum, ← Finset.prod_mul_distrib]

private theorem soloc_G_scale (ι : Fin n → Fin d) {t : ℝ} (ht : 0 < t) (v : Fin d → ℝ) :
    soloc_G ι t v = ((((√t) ^ (d + n))⁻¹ : ℝ) : ℂ) * soloc_G ι 1 ((√t)⁻¹ • v) := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have h := Measure.integral_comp_smul (μ := (volume : Measure (Fin d → ℝ)))
    (fun q : Fin d → ℝ ↦ (∏ r, (q (ι r) : ℂ)) *
      cexp (I * (q ⬝ᵥ ((√t)⁻¹ • v) : ℝ) - ((1 : ℝ) : ℂ) * (q ⬝ᵥ q : ℝ))) (√t)
  have e : ∀ p : Fin d → ℝ, (∏ r, (((√t) • p) (ι r) : ℂ)) *
      cexp (I * (((√t) • p) ⬝ᵥ ((√t)⁻¹ • v) : ℝ) -
        ((1 : ℝ) : ℂ) * (((√t) • p) ⬝ᵥ ((√t) • p) : ℝ)) =
      ((√t : ℂ) ^ n) * ((∏ r, (p (ι r) : ℂ)) *
        cexp (I * (p ⬝ᵥ v : ℝ) - t * (p ⬝ᵥ p : ℝ))) := by
    intro p
    have h1 : ((√t) • p) ⬝ᵥ ((√t)⁻¹ • v) = p ⬝ᵥ v := by
      rw [smul_dotProduct, dotProduct_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have h2 : ((√t) • p) ⬝ᵥ ((√t) • p) = t * (p ⬝ᵥ p) := by
      rw [smul_dotProduct, dotProduct_smul, smul_smul, Real.mul_self_sqrt ht.le, smul_eq_mul]
    rw [h1, h2]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Complex.ofReal_one, one_mul, mul_assoc]
  simp only [e, Module.finrank_fin_fun] at h
  rw [integral_const_mul, abs_of_pos (inv_pos.2 (pow_pos hs d)), Complex.real_smul] at h
  have hn : (√t : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast hs.ne')
  refine mul_left_cancel₀ hn (h.trans ?_)
  rw [soloc_G, pow_add, mul_inv]
  push_cast
  field_simp

/-- Gaussian decay of the derivatives of the heat kernel. -/
theorem soloc_G_le (ι : Fin n → Fin d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → ∀ v : Fin d → ℝ,
    ‖soloc_G ι t v‖ ≤ C * t ^ (-((d + n : ℕ) : ℝ) / 2) * Real.exp (-(v ⬝ᵥ v) / (8 * t)) := by
  choose C hC0 hC using fun m ↦ soloc_F_le m
  refine ⟨∏ i, C (Finset.univ.filter fun r ↦ ι r = i).card,
    Finset.prod_nonneg fun i _ ↦ hC0 _, fun t ht v ↦ ?_⟩
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hpow : ((√t) ^ (d + n))⁻¹ = t ^ (-((d + n : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
    congr 1
    ring
  rw [soloc_G_scale ι ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    hpow, soloc_G_one_prod]
  rw [mul_comm (∏ i, C _) (t ^ _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hC _ _).trans_eq ?_
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  have e : ∀ i, -((√t)⁻¹ • v) i ^ 2 / 8 = -(v i * v i) / (8 * t) := fun i ↦ by
    rw [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt ht.le]
    field_simp
  simp only [e, dotProduct, ← Finset.sum_div, Finset.sum_neg_distrib]

/-- The first derivative of the heat kernel. -/
theorem soloc_G_single (k : Fin d) {t : ℝ} (ht : 0 < t) (v : Fin d → ℝ) :
    soloc_G (fun _ : Fin 1 ↦ k) t v = I * ((π ^ ((d : ℝ) / 2) * (v k / 2) *
      t ^ (-(d : ℝ) / 2 - 1) * Real.exp (-(v ⬝ᵥ v) / (4 * t)) : ℝ) : ℂ) := by
  have h1 : ∀ x : ℝ, soloc_F 1 x =
      I * (x / 2) * (π : ℂ) ^ (1 / 2 : ℂ) * cexp (-(x : ℂ) ^ 2 / 4) := by
    intro x
    have h2 : HasDerivAt (fun z : ℂ ↦ (π : ℂ) ^ (1 / 2 : ℂ) * cexp (-z ^ 2 / 4))
        ((π : ℂ) ^ (1 / 2 : ℂ) * (cexp (-(x : ℂ) ^ 2 / 4) * (-(2 * (x : ℂ)) / 4))) (x : ℂ) := by
      refine (HasDerivAt.cexp ?_).const_mul _
      simpa using ((hasDerivAt_pow 2 (x : ℂ)).neg).div_const 4
    have h3 := (soloc_F_deriv 0 x).unique
      (h2.comp_ofReal.congr_of_eventuallyEq (Filter.Eventually.of_forall soloc_F_zero))
    have h4 : soloc_F 1 x = -I * (I * soloc_F (0 + 1) x) := by
      rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
    rw [h4, h3]
    ring
  have hm : ∀ i, (Finset.univ.filter fun _ : Fin 1 ↦ k = i).card = if i = k then 1 else 0 := by
    intro i
    by_cases h : i = k
    · simp [h]
    · simp [h, Ne.symm h]
  have h5 : ∀ y : Fin d → ℝ, soloc_G (fun _ : Fin 1 ↦ k) 1 y =
      I * (y k / 2) * (((π : ℂ) ^ (1 / 2 : ℂ)) ^ d * cexp (∑ i, -(y i : ℂ) ^ 2 / 4)) := by
    intro y
    have e : ∀ i, soloc_F (Finset.univ.filter fun _ : Fin 1 ↦ k = i).card (y i) =
        (if i = k then I * (y i / 2) else 1) *
          ((π : ℂ) ^ (1 / 2 : ℂ) * cexp (-(y i : ℂ) ^ 2 / 4)) := by
      intro i
      rw [hm]
      split_ifs
      · rw [h1]; ring
      · rw [soloc_F_zero, one_mul]
    rw [soloc_G_one_prod, Finset.prod_congr rfl fun i _ ↦ e i, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ k, ← Finset.pow_card_mul_prod]
    simp [Complex.exp_sum]
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hπ : ((π : ℂ) ^ (1 / 2 : ℂ)) ^ d = ((π ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow Real.pi_nonneg,
      ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_nonneg]
    congr 2
    ring
  have hexp : cexp (∑ i, -((((√t)⁻¹ • v) i : ℝ) : ℂ) ^ 2 / 4) =
      ((Real.exp (-(v ⬝ᵥ v) / (4 * t)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    have e : ∀ i, -((((√t)⁻¹ • v) i : ℝ) : ℂ) ^ 2 / 4 = ((-(v i * v i) / (4 * t) : ℝ) : ℂ) := by
      intro i
      have : -(((√t)⁻¹ • v) i) ^ 2 / 4 = -(v i * v i) / (4 * t) := by
        rw [Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt ht.le]
        field_simp
      rw [← this]
      push_cast
      ring
    simp only [e, dotProduct, ← Complex.ofReal_sum, ← Finset.sum_div, Finset.sum_neg_distrib]
  have hpow : ((√t) ^ (d + 1))⁻¹ * (√t)⁻¹ = t ^ (-(d : ℝ) / 2 - 1) := by
    rw [← mul_inv, ← pow_succ, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
      ← Real.rpow_neg ht.le]
    congr 1
    push_cast
    ring
  rw [soloc_G_scale _ ht, h5, hπ, hexp, ← hpow]
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- `∫_0^∞ t^{-a} e^{-b/t} dt = b^{1-a} Γ(a-1)`. -/
theorem soloc_time {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-a) * Real.exp (-b / t)) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ (-a) * Real.exp (-b / t) = (1 / b) ^ (a - 1) * Real.Gamma (a - 1) := by
  have h := integral_comp_rpow_Ioi (fun u : ℝ ↦ u ^ (a - 1 - 1) * Real.exp (-(b * u)))
    (p := -1) (by norm_num)
  have e : EqOn (fun x : ℝ ↦ (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) •
      ((x ^ (-1 : ℝ)) ^ (a - 1 - 1) * Real.exp (-(b * x ^ (-1 : ℝ)))))
      (fun t ↦ t ^ (-a) * Real.exp (-b / t)) (Ioi 0) := by
    intro x (hx : 0 < x)
    simp only [abs_neg, abs_one, one_mul, smul_eq_mul]
    rw [← Real.rpow_mul hx.le, ← mul_assoc, ← Real.rpow_add hx, Real.rpow_neg_one]
    congr 2
    · ring
    · ring
  rw [setIntegral_congr_fun measurableSet_Ioi e,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith) hb] at h
  have h0 : 0 < (1 / b) ^ (a - 1) * Real.Gamma (a - 1) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos (by linarith))
  refine ⟨?_, h⟩
  by_contra hc
  exact h0.ne' (h.symm.trans (integral_undef hc))

/-- **The far field.** The multiplier `∏_r p_{ι r} / |p|^{2k+2}` is the transform of a kernel which is
homogeneous of degree `2k + 2 - d - n` off the origin: its convolution with `g` decays accordingly
away from the support of `g`. -/
theorem soloc_far (ι : Fin n → Fin d) (k : ℕ) (hk : 2 * (k + 1) < d + n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : (Fin d → ℝ) → ℝ, Continuous g → HasCompactSupport g →
      Integrable (fun p : Fin d → ℝ ↦ |∏ r, p (ι r)| / (p ⬝ᵥ p) ^ (k + 1) *
        ‖∫ w, cexp (-((p ⬝ᵥ w : ℝ) : ℂ) * I) * (g w : ℂ)‖) →
      ∀ z : Fin d → ℝ, 0 < z ⬝ᵥ z → (∀ w, g w ≠ 0 → z ⬝ᵥ z / 4 ≤ (z - w) ⬝ᵥ (z - w)) →
        ‖∫ p : Fin d → ℝ, cexp (I * (p ⬝ᵥ z : ℝ)) *
            (((∏ r, p (ι r)) / (p ⬝ᵥ p) ^ (k + 1) : ℝ) : ℂ) *
            ∫ w, cexp (-((p ⬝ᵥ w : ℝ) : ℂ) * I) * (g w : ℂ)‖ ≤
          C * (z ⬝ᵥ z) ^ ((k : ℝ) + 1 - ((d + n : ℕ) : ℝ) / 2) * ∫ w, |g w| := by
  obtain ⟨C, hC0, hC⟩ := soloc_G_le ι
  set a : ℝ := ((d + n : ℕ) : ℝ) / 2 - k with ha
  have ha1 : 1 < a := by
    have : (2 * (k + 1) : ℝ) < ((d + n : ℕ) : ℝ) := by exact_mod_cast hk
    rw [ha]; linarith
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h
      rcases Nat.eq_zero_or_pos n with h' | h'
      · omega
      · exact (ι ⟨0, h'⟩).elim0
    · exact h
  refine ⟨C * 32 ^ (a - 1) * Real.Gamma (a - 1) / k !, ?_, fun g hg hgc hI z hz hfar ↦ ?_⟩
  · have := (Real.Gamma_pos_of_pos (by linarith : 0 < a - 1)).le
    positivity
  have : NeZero d := ⟨hd.ne'⟩
  set gh : (Fin d → ℝ) → ℂ := fun p ↦ ∫ w, cexp (-((p ⬝ᵥ w : ℝ) : ℂ) * I) * (g w : ℂ) with hgh
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgc
  have hghc : Continuous gh := by
    refine continuous_of_dominated (bound := fun w ↦ |g w|) (fun p ↦ ?_) (fun p ↦ ?_) hgi.abs
      (Filter.Eventually.of_forall fun w ↦ ?_)
    · exact (by unfold dotProduct; fun_prop : Continuous _).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun w ↦ ?_
      rw [norm_mul, ← ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    · unfold dotProduct; fun_prop
  have hdot : Continuous fun p : Fin d → ℝ ↦ p ⬝ᵥ p := by unfold dotProduct; fun_prop
  have hdot0 : ∀ p : Fin d → ℝ, 0 ≤ p ⬝ᵥ p := fun p ↦
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  set m : (Fin d → ℝ) → ℝ := fun p ↦ ∏ r, p (ι r) with hm
  have hmc : Continuous m := by fun_prop
  set F : (Fin d → ℝ) → ℝ → ℂ := fun p t ↦
    cexp (I * (p ⬝ᵥ z : ℝ)) * (m p : ℂ) * gh p * ((t ^ k * Real.exp (-t * (p ⬝ᵥ p)) : ℝ) : ℂ)
    with hF
  have htime : ∀ p : Fin d → ℝ, p ≠ 0 →
      IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-t * (p ⬝ᵥ p))) (Ioi 0) ∧
      ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-t * (p ⬝ᵥ p)) = k ! / (p ⬝ᵥ p) ^ (k + 1) := by
    intro p hp
    have hr : 0 < p ⬝ᵥ p :=
      (hdot0 p).lt_of_ne' fun h ↦ hp (dotProduct_self_eq_zero.1 h)
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (by positivity) hr
    have e : ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-t * (p ⬝ᵥ p)) = k ! / (p ⬝ᵥ p) ^ (k + 1) := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring] at h
      rw [Real.rpow_natCast, one_div, inv_pow, Nat.cast_add_one, Real.Gamma_nat_eq_factorial,
        inv_mul_eq_div] at h
      rw [← h]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp only [add_sub_cancel_right, Real.rpow_natCast]
      ring_nf
    refine ⟨?_, e⟩
    by_contra hc
    exact (show (0 : ℝ) < k ! / (p ⬝ᵥ p) ^ (k + 1) by positivity).ne'
      (e.symm.trans (integral_undef hc))
  have hae : ∀ᵐ p : Fin d → ℝ, p ≠ 0 := by simp [ae_iff, measure_singleton]
  have hFc : Continuous (Function.uncurry F) := by
    have h1 : Continuous fun q : (Fin d → ℝ) × ℝ ↦ q.1 ⬝ᵥ z := by unfold dotProduct; fun_prop
    have h2 : Continuous fun q : (Fin d → ℝ) × ℝ ↦ q.1 ⬝ᵥ q.1 := hdot.comp continuous_fst
    have h3 := hmc.comp (continuous_fst : Continuous (Prod.fst : (Fin d → ℝ) × ℝ → _))
    have h4 := hghc.comp (continuous_fst : Continuous (Prod.fst : (Fin d → ℝ) × ℝ → _))
    simp only [Function.comp_def] at h3 h4
    change Continuous fun q : (Fin d → ℝ) × ℝ ↦ F q.1 q.2
    simp only [hF]
    fun_prop
  have hFn : ∀ p : Fin d → ℝ, ∀ t ∈ Ioi (0 : ℝ),
      ‖F p t‖ = |m p| * ‖gh p‖ * (t ^ k * Real.exp (-t * (p ⬝ᵥ p))) := by
    intro p t (ht : 0 < t)
    simp only [hF, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm I,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [abs_of_pos (pow_pos ht k), abs_of_pos (Real.exp_pos _)]
  have hFi : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine (integrable_prod_iff hFc.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · filter_upwards [hae] with p hp
      refine ((htime p hp).1.const_mul (|m p| * ‖gh p‖)).mono'
        (hFc.comp (by fun_prop : Continuous fun t : ℝ ↦ (p, t))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hFn p t ht).le
    · refine (hI.const_mul (k ! : ℝ)).congr ?_
      filter_upwards [hae] with p hp
      rw [show (∫ t in Ioi (0 : ℝ), ‖Function.uncurry F (p, t)‖) =
          |m p| * ‖gh p‖ * (k ! / (p ⬝ᵥ p) ^ (k + 1)) by
        rw [← (htime p hp).2, ← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hFn p t ht]
      simp only [hm, hgh]
      ring
  have hLHS : ∫ p, ∫ t in Ioi (0 : ℝ), F p t = (k ! : ℂ) *
      ∫ p : Fin d → ℝ, cexp (I * (p ⬝ᵥ z : ℝ)) * ((m p / (p ⬝ᵥ p) ^ (k + 1) : ℝ) : ℂ) * gh p := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with p hp
    simp only [hF]
    rw [integral_const_mul, integral_complex_ofReal, (htime p hp).2]
    push_cast
    ring
  have hinner : ∀ t ∈ Ioi (0 : ℝ), ‖∫ p, F p t‖ ≤
      C * (∫ w, |g w|) * (t ^ (-a) * Real.exp (-(z ⬝ᵥ z / 32) / t)) := by
    intro t (ht : 0 < t)
    set H : (Fin d → ℝ) → (Fin d → ℝ) → ℂ := fun p w ↦ (g w : ℂ) *
      ((m p : ℂ) * cexp (I * (p ⬝ᵥ (z - w) : ℝ) - t * (p ⬝ᵥ p : ℝ))) with hH
    have hgauss : Integrable fun p : Fin d → ℝ ↦ |m p| * Real.exp (-t * (p ⬝ᵥ p)) := by
      have h1 : ∀ i : Fin d, Integrable fun q : ℝ ↦
          |q| ^ (Finset.univ.filter fun r ↦ ι r = i).card * Real.exp (-t * q ^ 2) := by
        intro i
        have h := integrable_rpow_mul_exp_neg_mul_sq ht
          (s := ((Finset.univ.filter fun r ↦ ι r = i).card : ℝ))
          (by have := Nat.cast_nonneg (α := ℝ) (Finset.univ.filter fun r ↦ ι r = i).card; linarith)
        refine h.norm.congr (Filter.Eventually.of_forall fun q ↦ ?_)
        simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine (Integrable.fintype_prod h1).congr (Filter.Eventually.of_forall fun p ↦ ?_)
      have h2 : |m p| = ∏ i, |p i| ^ (Finset.univ.filter fun r ↦ ι r = i).card := by
        simp only [hm, Finset.abs_prod]
        rw [← Finset.prod_fiberwise Finset.univ ι fun r ↦ |p (ι r)|]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.prod_congr rfl fun r hr ↦ by rw [(Finset.mem_filter.1 hr).2], Finset.prod_const]
      have h3 : Real.exp (-t * (p ⬝ᵥ p)) = ∏ i, Real.exp (-t * p i ^ 2) := by
        rw [← Real.exp_sum, dotProduct, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by ring)
      simp only [Finset.prod_mul_distrib, h2, h3]
    have hHc : Continuous (Function.uncurry H) := by
      have h1 : Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ q.1 ⬝ᵥ (z - q.2) := by
        unfold dotProduct; fun_prop
      have h2 : Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ q.1 ⬝ᵥ q.1 :=
        hdot.comp continuous_fst
      have h3 : Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ m q.1 := hmc.comp continuous_fst
      change Continuous fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ H q.1 q.2
      simp only [hH]
      fun_prop
    have hHi : Integrable (Function.uncurry H) (volume.prod volume) := by
      refine (hgauss.mul_prod hgi.abs).mono' hHc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun q ↦ le_of_eq ?_)
      have e : I * (q.1 ⬝ᵥ (z - q.2) : ℝ) - t * (q.1 ⬝ᵥ q.1 : ℝ) =
          ((-t * (q.1 ⬝ᵥ q.1) : ℝ) : ℂ) + ((q.1 ⬝ᵥ (z - q.2) : ℝ) : ℂ) * I := by
        push_cast; ring
      simp only [Function.uncurry, hH, norm_mul, Complex.norm_real, Real.norm_eq_abs, e,
        Complex.norm_exp, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
        sub_zero, add_zero]
      ring
    have e1 : ∫ p, F p t = ((t ^ k : ℝ) : ℂ) * ∫ p, ∫ w, H p w := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      have e2 : ∫ w, H p w = cexp (I * (p ⬝ᵥ z : ℝ)) * (m p : ℂ) *
          ((Real.exp (-t * (p ⬝ᵥ p)) : ℝ) : ℂ) * gh p := by
        rw [hgh]
        simp only
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
        have e3 : cexp (I * (p ⬝ᵥ (z - w) : ℝ) - t * (p ⬝ᵥ p : ℝ)) =
            cexp (I * (p ⬝ᵥ z : ℝ)) * ((Real.exp (-t * (p ⬝ᵥ p)) : ℝ) : ℂ) *
              cexp (-((p ⬝ᵥ w : ℝ) : ℂ) * I) := by
          rw [ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, dotProduct_sub]
          congr 1
          push_cast
          ring
        simp only [hH, e3]
        ring
      simp only [hF, e2]
      push_cast
      ring
    have e4 : ∫ p, ∫ w, H p w = ∫ w, (g w : ℂ) * soloc_G ι t (z - w) := by
      rw [integral_integral_swap hHi]
      refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
      simp only [hH, soloc_G, integral_const_mul, hm, ofReal_prod]
    have e5 : ‖∫ w, (g w : ℂ) * soloc_G ι t (z - w)‖ ≤
        (∫ w, |g w|) * (C * t ^ (-((d + n : ℕ) : ℝ) / 2) * Real.exp (-(z ⬝ᵥ z / 32) / t)) := by
      rw [← integral_mul_const]
      refine norm_integral_le_of_norm_le (hgi.abs.mul_const _)
        (Filter.Eventually.of_forall fun w ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rcases eq_or_ne (g w) 0 with h | h
      · simp [h]
      refine mul_le_mul_of_nonneg_left ((hC t ht _).trans ?_) (abs_nonneg _)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
        (mul_nonneg hC0 (Real.rpow_nonneg ht.le _))
      have := hfar w h
      rw [neg_div, neg_div, neg_le_neg_iff,
        show z ⬝ᵥ z / 32 / t = (z ⬝ᵥ z / 4) / (8 * t) by ring]
      gcongr
    rw [e1, e4, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht.le k)]
    refine (mul_le_mul_of_nonneg_left e5 (pow_nonneg ht.le k)).trans_eq ?_
    have e6 : t ^ k * t ^ (-((d + n : ℕ) : ℝ) / 2) = t ^ (-a) := by
      rw [← Real.rpow_natCast t k, ← Real.rpow_add ht, ha]
      congr 1
      ring
    rw [← e6]
    ring
  have hT := soloc_time ha1 (show 0 < z ⬝ᵥ z / 32 by positivity)
  have hfin : ‖∫ p, ∫ t in Ioi (0 : ℝ), F p t‖ ≤ C * (∫ w, |g w|) *
      ((1 / (z ⬝ᵥ z / 32)) ^ (a - 1) * Real.Gamma (a - 1)) := by
    rw [integral_integral_swap hFi, ← hT.2, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hT.1.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hinner t ht
  rw [hLHS, norm_mul, Complex.norm_natCast] at hfin
  have hk0 : (0 : ℝ) < k ! := by positivity
  rw [mul_comm, ← le_div_iff₀ hk0] at hfin
  refine hfin.trans_eq ?_
  have e : (1 / (z ⬝ᵥ z / 32)) ^ (a - 1) =
      32 ^ (a - 1) * (z ⬝ᵥ z) ^ ((k : ℝ) + 1 - ((d + n : ℕ) : ℝ) / 2) := by
    rw [one_div_div, Real.div_rpow (by norm_num) hz.le, div_eq_mul_inv, ← Real.rpow_neg hz.le]
    congr 2
    rw [ha]
    ring
  rw [e]
  ring

end IntermittentField
