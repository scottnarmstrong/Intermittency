module

public import SpontaneousStochasticity.Interfaces.Blocksetup
import Algsuperdiff.Section5.Provider.DivergenceContraction

/-! # Divergence of the product of a cutoff and a skew field -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Interfaces.Blocksetup
open Algsuperdiff.Section5.Support Algsuperdiff.Section5.Provider
open scoped Matrix.Norms.Elementwise

private theorem reinsertion_scalar_product_difference {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) (u v : E) :
    ‖a • u - b • v‖ ≤ ‖a‖ * ‖u - v‖ + ‖a - b‖ * ‖v‖ := by
  calc
    _ = ‖a • (u - v) + (a - b) • v‖ := by rw [smul_sub, sub_smul]; abel_nf
    _ ≤ _ := by simpa only [norm_smul] using norm_add_le (a • (u - v)) ((a - b) • v)

private theorem reinsertion_norm_smulRight_le {d : ℕ} (a : Vec d →L[ℝ] ℝ) (u : Mat d) :
    ‖a.smulRight u‖ ≤ ‖a‖ * ‖u‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  change ‖a x • u‖ ≤ _
  rw [norm_smul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (a.le_opNorm x) (norm_nonneg _)

private theorem reinsertion_smulRight_difference {d : ℕ}
    (a b : Vec d →L[ℝ] ℝ) (u v : Mat d) :
    ‖a.smulRight u - b.smulRight v‖ ≤ ‖a‖ * ‖u - v‖ + ‖a - b‖ * ‖v‖ := by
  calc
    _ = ‖a.smulRight (u - v) + (a - b).smulRight v‖ := by
      congr 1
      ext x i j
      simp only [add_apply, sub_apply,
        ContinuousLinearMap.smulRight_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    _ ≤ _ := by
      exact (norm_add_le _ _).trans (add_le_add
        (reinsertion_norm_smulRight_le _ _) (reinsertion_norm_smulRight_le _ _))

/-- The cutoff contributes one derivative in the supremum bound and two in
the Lipschitz bound, including the two mixed products. -/
theorem reinsertion_cutoff_divergence_bounds {d : ℕ} {U : Set (Vec d)}
    (hU : Convex ℝ U) (χ : Vec d → ℝ) (K : CoeffField d)
    (hχ : ContDiff ℝ 2 χ) (hK : ContDiff ℝ 2 K)
    (χ₀ χ₁ χ₂ K₀ K₁ K₂ : ℝ)
    (hχ₀ : ∀ x ∈ U, ‖χ x‖ ≤ χ₀)
    (hχ₁ : ∀ x ∈ U, ‖fderiv ℝ χ x‖ ≤ χ₁)
    (hχ₂ : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ χ) x‖ ≤ χ₂)
    (hK₀ : ∀ x ∈ U, ‖K x‖ ≤ K₀)
    (hK₁ : ∀ x ∈ U, ‖fderiv ℝ K x‖ ≤ K₁)
    (hK₂ : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ K) x‖ ≤ K₂) :
    let D := blockColumnDivergence (fun x => χ x • K x)
    (∀ x ∈ U, ‖D x‖ ≤ (d : ℝ) * (χ₀ * K₁ + χ₁ * K₀)) ∧
    (∀ x ∈ U, ∀ y ∈ U,
      ‖D x - D y‖ ≤ (d : ℝ) * (χ₀ * K₂ + 2 * χ₁ * K₁ + χ₂ * K₀) * ‖x - y‖) := by
  intro D
  have hdχ (x : Vec d) : HasFDerivAt χ (fderiv ℝ χ x) x :=
    (hχ.differentiable (by norm_num) x).hasFDerivAt
  have hdK (x : Vec d) : HasFDerivAt K (fderiv ℝ K x) x :=
    (hK.differentiable (by norm_num) x).hasFDerivAt
  have hddχ (x : Vec d) : HasFDerivAt (fderiv ℝ χ) (fderiv ℝ (fderiv ℝ χ) x) x :=
    ((hχ.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      (by norm_num) x).hasFDerivAt
  have hddK (x : Vec d) : HasFDerivAt (fderiv ℝ K) (fderiv ℝ (fderiv ℝ K) x) x :=
    ((hK.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable
      (by norm_num) x).hasFDerivAt
  have hp (x : Vec d) : HasFDerivAt (fun y => χ y • K y)
      (χ x • fderiv ℝ K x + (fderiv ℝ χ x).smulRight (K x)) x :=
    (hdχ x).smul (hdK x)
  constructor
  · intro x hx
    change ‖matFieldDiv _ x‖ ≤ _
    refine (norm_matFieldDiv_le (hp x)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    exact add_le_add (mul_le_mul (hχ₀ x hx) (hK₁ x hx) (norm_nonneg _) ((norm_nonneg _).trans (hχ₀ x hx)))
      ((reinsertion_norm_smulRight_le _ _).trans
        (mul_le_mul (hχ₁ x hx) (hK₀ x hx) (norm_nonneg _) ((norm_nonneg _).trans (hχ₁ x hx))))
  · intro x hx y hy
    change ‖matFieldDiv _ x - matFieldDiv _ y‖ ≤ _
    have hlχ := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hdχ z).hasFDerivWithinAt) hχ₁ hy hx
    have hlK := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hdK z).hasFDerivWithinAt) hK₁ hy hx
    have hldχ := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hddχ z).hasFDerivWithinAt) hχ₂ hy hx
    have hldK := hU.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z _ => (hddK z).hasFDerivWithinAt) hK₂ hy hx
    have h₀ : 0 ≤ χ₀ := (norm_nonneg _).trans (hχ₀ x hx)
    have h₁ : 0 ≤ χ₁ := (norm_nonneg _).trans (hχ₁ x hx)
    rw [mul_assoc]
    refine (norm_matFieldDiv_sub_le (hp x) (hp y)).trans
      (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    rw [add_sub_add_comm]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (reinsertion_scalar_product_difference _ _ _ _)
      (reinsertion_smulRight_difference _ _ _ _)).trans ?_
    calc
      _ ≤ (χ₀ * (K₂ * ‖x - y‖) + (χ₁ * ‖x - y‖) * K₁) +
          (χ₁ * (K₁ * ‖x - y‖) + (χ₂ * ‖x - y‖) * K₀) :=
        add_le_add (add_le_add (mul_le_mul (hχ₀ x hx) hldK (norm_nonneg _) h₀)
          (mul_le_mul hlχ (hK₁ y hy) (norm_nonneg _) (by positivity)))
          (add_le_add (mul_le_mul (hχ₁ x hx) hlK (norm_nonneg _) h₁)
            (mul_le_mul hldχ (hK₀ y hy) (norm_nonneg _)
              ((norm_nonneg _).trans hldχ)))
      _ = _ := by ring

/-- The derivative of the localized stream is the sum of the localized
divergence and the term from differentiating the cutoff. -/
theorem reinsertion_cutoff_divergence_apply {d : ℕ} (χ : Vec d → ℝ) (K : CoeffField d)
    (hχ : Differentiable ℝ χ) (hK : Differentiable ℝ K) (x : Vec d) :
    blockColumnDivergence (fun y => χ y • K y) x =
      χ x • blockColumnDivergence K x +
        matVecMul (K x).transpose (fun i => (fderiv ℝ χ x) (basisVec i)) := by
  change matFieldDiv (fun y => χ y • K y) x = _
  have hp : HasFDerivAt (fun y => χ y • K y)
      (χ x • fderiv ℝ K x + (fderiv ℝ χ x).smulRight (K x)) x :=
    (hχ x).hasFDerivAt.smul (hK x).hasFDerivAt
  rw [matFieldDiv_eq_sum_apply hp]
  funext j
  change (∑ i : Fin d, (χ x • fderiv ℝ K x + (fderiv ℝ χ x).smulRight (K x))
    (basisVec i) i j) = χ x * matFieldDiv K x j +
      ∑ i : Fin d, K x i j * fderiv ℝ χ x (basisVec i)
  rw [matFieldDiv_eq_sum_apply (hK x).hasFDerivAt, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [mul_comm (fderiv ℝ χ x (basisVec i))]

end SpontaneousStochasticity.Reinsert
