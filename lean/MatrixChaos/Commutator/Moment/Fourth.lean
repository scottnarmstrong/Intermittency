module

public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.Independence.Basic
import MatrixChaos.Tensor.Algebra.Contract
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Independence.Integration

/-! # Fourth moments of two independent matrices in `𝔭`

For independent `X₁`, `X₀` with covariance `κ₀ 𝖢(σ_S², 0)`, the values of `E[tr(X₁² X₀²)]` and
`E[tr(X₁ X₀ X₁ X₀)]` (`sections/11-pf-comparisons.tex:28`). By independence each entry product
factors into two covariances, so both are contractions of the isotropic tensor. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Commutator

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X₀ X₁ : Ω → Matrix (Fin d) (Fin d) ℝ} {T₀ T₁ : Fin d → Fin d → Fin d → Fin d → ℝ}

/-- A finite sum of products of two entries of `X₁` and two entries of an independent `X₀`
integrates term by term to products of covariances. -/
private lemma integral_sum_entry_four (h₀ : HasCov P X₀ T₀) (h₁ : HasCov P X₁ T₁)
    (hind : IndepFun X₀ X₁ P) {ι : Type*} [Fintype ι] (a b c e p q r s : ι → Fin d) :
    Integrable (fun ω => ∑ x, X₁ ω (a x) (b x) * X₁ ω (c x) (e x) *
        (X₀ ω (p x) (q x) * X₀ ω (r x) (s x))) P ∧
      ∫ ω, ∑ x, X₁ ω (a x) (b x) * X₁ ω (c x) (e x) *
        (X₀ ω (p x) (q x) * X₀ ω (r x) (s x)) ∂P =
      ∑ x, T₁ (a x) (b x) (c x) (e x) * T₀ (p x) (q x) (r x) (s x) := by
  have hm : ∀ i j k l : Fin d,
      Measurable fun M : Matrix (Fin d) (Fin d) ℝ => M i j * M k l := fun i j k l => by
    have he : ∀ i j : Fin d, Measurable fun M : Matrix (Fin d) (Fin d) ℝ => M i j := fun i j =>
      (measurable_pi_apply j).comp (measurable_pi_apply i)
    exact (he i j).mul (he k l)
  have hi : ∀ x, IndepFun (fun ω => X₁ ω (a x) (b x) * X₁ ω (c x) (e x))
      (fun ω => X₀ ω (p x) (q x) * X₀ ω (r x) (s x)) P := fun x =>
    hind.symm.comp (hm _ _ _ _) (hm _ _ _ _)
  have hint₁ : ∀ i j k l, Integrable (fun ω => X₁ ω i j * X₁ ω k l) P := fun i j k l =>
    (h₁.1 i j).1.integrable_mul (h₁.1 k l).1
  have hint₀ : ∀ i j k l, Integrable (fun ω => X₀ ω i j * X₀ ω k l) P := fun i j k l =>
    (h₀.1 i j).1.integrable_mul (h₀.1 k l).1
  have hint : ∀ x, Integrable (fun ω => X₁ ω (a x) (b x) * X₁ ω (c x) (e x) *
      (X₀ ω (p x) (q x) * X₀ ω (r x) (s x))) P := fun x =>
    (hi x).integrable_mul (hint₁ _ _ _ _) (hint₀ _ _ _ _)
  refine ⟨integrable_finsetSum _ fun x _ => hint x, ?_⟩
  rw [integral_finsetSum _ fun x _ => hint x]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [(hi x).integral_fun_mul_eq_mul_integral (hint₁ _ _ _ _).aestronglyMeasurable
    (hint₀ _ _ _ _).aestronglyMeasurable, ← h₁.2, ← h₀.2]
  rfl

/-- `E[X B X] = κ λ_S (1/2 - 1/d) B` for `B ∈ 𝔭`, at the level of the covariance tensor. -/
private lemma sum_isoTensor_zero_mul {σS2 : ℝ} {M : Fin d → Fin d → ℝ}
    (hsymm : ∀ i j, M i j = M j i) (htr : ∑ i, M i i = 0) (i l : Fin d) :
    ∑ j, ∑ k, isoTensor d σS2 0 i j k l * M j k = lambdaS d σS2 * (1 / 2 - 1 / d) * M i l := by
  simp only [isoTensor, lambdaOmega, mul_zero, zero_div, add_zero, sub_zero, add_mul, sub_mul,
    mul_ite, ite_mul, mul_one, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.mem_univ, ite_true]
  rw [← Finset.mul_sum, htr, hsymm l i]
  simp only [mul_zero, ite_self]
  ring

variable {σS2 κ₀ : ℝ}

/-- `E[tr(X₁² X₀²)] = d κ₀² σ_S⁴`. -/
theorem integral_trace_sq_mul_sq (hd : 2 ≤ d)
    (h₀ : HasCov P X₀ (κ₀ • isoTensor d σS2 0)) (h₁ : HasCov P X₁ (κ₀ • isoTensor d σS2 0))
    (hind : IndepFun X₀ X₁ P) :
    Integrable (fun ω => (X₁ ω * X₁ ω * (X₀ ω * X₀ ω)).trace) P ∧
      ∫ ω, (X₁ ω * X₁ ω * (X₀ ω * X₀ ω)).trace ∂P = d * κ₀ ^ 2 * σS2 ^ 2 := by
  have hexp : (fun ω => (X₁ ω * X₁ ω * (X₀ ω * X₀ ω)).trace) = fun ω =>
      ∑ x : Fin d × Fin d × Fin d × Fin d, X₁ ω x.1 x.2.2.1 * X₁ ω x.2.2.1 x.2.1 *
        (X₀ ω x.2.1 x.2.2.2 * X₀ ω x.2.2.2 x.1) := by
    funext ω
    simp only [Fintype.sum_prod_type, trace, diag_apply, mul_apply (M := X₁ ω * X₁ ω),
      mul_apply (M := X₁ ω), mul_apply (M := X₀ ω), Finset.sum_mul_sum]
  have h := integral_sum_entry_four h₀ h₁ hind (ι := Fin d × Fin d × Fin d × Fin d)
    (·.1) (·.2.2.1) (·.2.2.1) (·.2.1) (·.2.1) (·.2.2.2) (·.2.2.2) (·.1)
  rw [hexp]
  refine ⟨h.1, h.2.trans ?_⟩
  have hc : ∀ i k : Fin d, ∑ j, (κ₀ • isoTensor d σS2 0) i j j k =
      κ₀ * σS2 * (if i = k then 1 else 0) := fun i k => by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      Tensor.sum_isoTensor_ijjl hd, tensorH, sub_zero, mul_assoc]
  simp only [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hc]
  simp
  ring

/-- `E[tr(X₁ X₀ X₁ X₀)] = d κ₀² σ_S⁴ (d - 2) / ((d - 1)(d + 2))`. -/
theorem integral_trace_mul_mul_self (hd : 2 ≤ d)
    (h₀ : HasCov P X₀ (κ₀ • isoTensor d σS2 0)) (h₁ : HasCov P X₁ (κ₀ • isoTensor d σS2 0))
    (hind : IndepFun X₀ X₁ P) :
    Integrable (fun ω => (X₁ ω * X₀ ω * (X₁ ω * X₀ ω)).trace) P ∧
      ∫ ω, (X₁ ω * X₀ ω * (X₁ ω * X₀ ω)).trace ∂P =
        d * κ₀ ^ 2 * σS2 ^ 2 * (d - 2) / (((d : ℝ) - 1) * (d + 2)) := by
  have hexp : (fun ω => (X₁ ω * X₀ ω * (X₁ ω * X₀ ω)).trace) = fun ω =>
      ∑ x : Fin d × Fin d × Fin d × Fin d, X₁ ω x.1 x.2.2.1 * X₁ ω x.2.1 x.2.2.2 *
        (X₀ ω x.2.2.1 x.2.1 * X₀ ω x.2.2.2 x.1) := by
    funext ω
    simp only [Fintype.sum_prod_type, trace, diag_apply, mul_apply (M := X₁ ω * X₀ ω),
      mul_apply (M := X₁ ω), Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have h := integral_sum_entry_four h₀ h₁ hind (ι := Fin d × Fin d × Fin d × Fin d)
    (·.1) (·.2.2.1) (·.2.1) (·.2.2.2) (·.2.2.1) (·.2.1) (·.2.2.2) (·.1)
  rw [hexp]
  refine ⟨h.1, h.2.trans ?_⟩
  -- contract first the two inner indices, against the second covariance
  have hin : ∀ i l : Fin d,
      ∑ j, ∑ k, (κ₀ • isoTensor d σS2 0) i j k l * (κ₀ • isoTensor d σS2 0) j k l i =
        κ₀ ^ 2 * (lambdaS d σS2 * (1 / 2 - 1 / d)) * isoTensor d σS2 0 i l l i := fun i l => by
    have hsymm : ∀ j k : Fin d, isoTensor d σS2 0 j k l i = isoTensor d σS2 0 k j l i :=
      fun j k => by
        simp only [isoTensor, lambdaOmega, mul_zero, zero_div, add_zero, sub_zero,
          eq_comm (a := j) (b := k)]
        ring
    simp only [Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm κ₀, ← Finset.mul_sum]
    rw [sum_isoTensor_zero_mul (M := fun j k => isoTensor d σS2 0 j k l i) hsymm
      (Tensor.sum_isoTensor_iikl hd σS2 0 l i)]
    ring
  have hreorder : ∀ f : Fin d → Fin d → Fin d → ℝ,
      ∑ k, ∑ j, ∑ l, f k j l = ∑ l, ∑ j, ∑ k, f k j l := fun f => by
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun i _ => hreorder _]
  simp only [hin, ← Finset.mul_sum, Tensor.sum_isoTensor_ijjl hd, tensorH, sub_zero, ite_true,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have h0 : (d : ℝ) ≠ 0 := by positivity
  have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (d : ℝ) + 2 ≠ 0 := by positivity
  rw [lambdaS]
  field_simp

end MatrixChaos.Commutator
