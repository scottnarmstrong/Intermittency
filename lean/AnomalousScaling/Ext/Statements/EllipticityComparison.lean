module

public import Homogenization.Book.Ch02.MultiscaleEllipticity
import AnomalousScaling.Ext.Statements.EllipticityExponents
import AnomalousScaling.Ext.Statements.GeometricNorm
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Public

/-!
# The ellipticity constants with the exponents one and two

`Λ_{s,2} ≤ 2 Λ_{s,1}` and `λ_{s,1} ≤ 2 λ_{s,2}`, at the same order `s`, with a constant which does not
depend on `s`. For general sequences the passage from the exponent one to the exponent two costs a
factor `s⁻¹`; here the maxima of the coarse-grained matrices grow as the scale decreases, and the
comparison (2.52) of ABK26 with the maxima at one scale removes it.
-/

public section

open Homogenization hiding MultiscaleExponent LambdaSq lambdaSq geometricWeight geometricDiscount
open Homogenization.Book.Ch02

namespace AnomalousScaling

variable {d : ℕ}

private theorem geometricNorm_one_le {t A C : ℝ} (ht : 0 < t) {H : ℕ → ℝ} (h0 : ∀ l, 0 ≤ H l)
    (hC : ∀ l, H l ≤ C) (hA : geometricNorm (2 * t) (.finite (1 / 2)) H = A)
    (hH : ∀ l : ℕ, H l ≤ (3 : ℝ) ^ (2 * t * l) * A) :
    geometricNorm (2 * t) (.finite 1) H ≤ 2 * A := by
  set r : ℝ := (3 : ℝ) ^ (-t) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h3 : ∀ l : ℕ, (3 : ℝ) ^ (-t * l) = r ^ l := fun l ↦ by
    rw [hr, ← Real.rpow_mul_natCast (by norm_num)]
  have hw1 : ∀ l : ℕ, geometricWeight (2 * t) (1 / 2) l = (1 - r) * r ^ l := fun l ↦ by
    rw [geometricWeight, geometricDiscount, Real.rpow_eq_pow, Real.rpow_eq_pow,
      show -(2 * t) * (1 / 2) = -t by ring, h3]
  have hw2 : ∀ l : ℕ, geometricWeight (2 * t) 1 l = (1 - r ^ 2) * (r ^ l) ^ 2 := fun l ↦ by
    rw [geometricWeight, geometricDiscount, Real.rpow_eq_pow, Real.rpow_eq_pow,
      show -(2 * t) * 1 = -t * (2 : ℕ) by push_cast; ring, h3, mul_right_comm,
      Real.rpow_mul (by norm_num), h3]
    norm_num
  have hs1 := summable_geometricWeight_mul_rpow (s := 2 * t) (q := 1 / 2) (by positivity)
    (by norm_num) h0 hC
  have hs2 := summable_geometricWeight_mul_rpow (s := 2 * t) (q := 1) (by positivity)
    one_pos h0 hC
  set T := ∑' l : ℕ, geometricWeight (2 * t) (1 / 2) l * H l ^ (1 / 2 : ℝ) with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun l ↦ by
    rw [hw1]
    have := h0 l
    have := sub_pos.2 hr1
    positivity
  have hAT : A = T ^ 2 := by
    rw [← hA, geometricNorm_finite, ← hT, one_div_one_div]
    exact Real.rpow_two T
  have hroot : ∀ l : ℕ, r ^ l * H l ^ (1 / 2 : ℝ) ≤ T := fun l ↦ by
    have h4 : (3 : ℝ) ^ (2 * t * l) * (r ^ l) ^ 2 = 1 := by
      rw [← h3, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      push_cast
      rw [show 2 * t * l + -t * l * 2 = 0 by ring, Real.rpow_zero]
    refine (sq_le_sq₀ (by have := h0 l; positivity) hT0).1 ?_
    rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt (h0 l), ← hAT]
    calc (r ^ l) ^ 2 * H l ≤ (r ^ l) ^ 2 * ((3 : ℝ) ^ (2 * t * l) * A) :=
          mul_le_mul_of_nonneg_left (hH l) (by positivity)
      _ = ((3 : ℝ) ^ (2 * t * l) * (r ^ l) ^ 2) * A := by ring
      _ = A := by rw [h4, one_mul]
  rw [geometricNorm_finite, one_div_one, Real.rpow_one, hAT]
  have hterm : ∀ l : ℕ, geometricWeight (2 * t) 1 l * H l ^ (1 : ℝ) ≤
      (1 + r) * T * (geometricWeight (2 * t) (1 / 2) l * H l ^ (1 / 2 : ℝ)) := fun l ↦ by
    have h5 : H l = H l ^ (1 / 2 : ℝ) * H l ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (h0 l)]
    have h6 : 0 ≤ (1 - r ^ 2) * (r ^ l * H l ^ (1 / 2 : ℝ)) := by
      have := h0 l
      have : 0 ≤ 1 - r ^ 2 := by nlinarith
      positivity
    rw [hw1, hw2, Real.rpow_one]
    calc (1 - r ^ 2) * (r ^ l) ^ 2 * H l =
          (1 - r ^ 2) * (r ^ l * H l ^ (1 / 2 : ℝ)) * (r ^ l * H l ^ (1 / 2 : ℝ)) := by
          conv_lhs => rw [h5]
          ring
      _ ≤ (1 - r ^ 2) * (r ^ l * H l ^ (1 / 2 : ℝ)) * T :=
          mul_le_mul_of_nonneg_left (hroot l) h6
      _ = _ := by ring
  refine (hs2.tsum_le_tsum hterm (hs1.mul_left _)).trans ?_
  rw [tsum_mul_left, ← hT]
  nlinarith [mul_nonneg hT0 hT0]

private theorem weight_eq (Q : TriadicCube d) (t : ℝ) (l : ℕ) :
    multiscaleDescendantWeight Q (Q.scale - l) t = (3 : ℝ) ^ (2 * t * l) := by
  rw [multiscaleDescendantWeight, Real.rpow_eq_pow, sub_sub_cancel, Int.cast_natCast]

variable [NeZero d]

/-- `Λ_{t,2}(Q) ≤ 2 Λ_{t,1}(Q)`. -/
theorem LambdaSq_two_le_two_mul_one (Q : TriadicCube d) (F : TriadicCoeffFamily d) {t : ℝ}
    (ht : 0 < t) : LambdaSq Q t (.finite 2) F ≤ 2 * LambdaSq Q t (.finite 1) F := by
  obtain ⟨C, hC⟩ := exists_maxNorms_le Q F
  have h1adm : (Homogenization.Book.Ch02.MultiscaleExponent.finite 1).IsAdmissible := le_refl (1 : ℝ)
  have hk : ∀ l : ℕ, Q.scale - (l : ℤ) ≤ Q.scale := fun l ↦ sub_le_self _ (by positivity)
  have hT := multiscaleEllipticityBasicTheory Q F
  rw [LambdaSq_eq_geometricNorm Q F t (.finite 2)]
  simp only [halfExponent]
  norm_num only
  refine geometricNorm_one_le ht
    (fun l ↦ maxDescendantBMatrixNormAtScale_nonneg Q (hk l) F) (fun l ↦ (hC l).1)
    (LambdaSq_eq_geometricNorm Q F t (.finite 1)).symm fun l ↦ ?_
  refine ((hT.maxDescendant_b_le_maxDescendant_LambdaSq (hk l) ht h1adm).trans
    (hT.maxDescendant_LambdaSq_le (hk l) ht h1adm)).trans_eq (congrArg (· * _) ?_)
  exact weight_eq Q t l

/-- `λ_{t,1}(Q) ≤ 2 λ_{t,2}(Q)`. -/
theorem lambdaSq_one_le_two_mul_two (Q : TriadicCube d) (F : TriadicCoeffFamily d) {t : ℝ}
    (ht : 0 < t) : lambdaSq Q t (.finite 1) F ≤ 2 * lambdaSq Q t (.finite 2) F := by
  obtain ⟨C, hC⟩ := exists_maxNorms_le Q F
  have h1adm : (Homogenization.Book.Ch02.MultiscaleExponent.finite 1).IsAdmissible := le_refl (1 : ℝ)
  have h2adm : (Homogenization.Book.Ch02.MultiscaleExponent.finite 2).IsAdmissible := one_le_two (α := ℝ)
  have hk : ∀ l : ℕ, Q.scale - (l : ℤ) ≤ Q.scale := fun l ↦ sub_le_self _ (by positivity)
  have hT := multiscaleEllipticityBasicTheory Q F
  have h1 := hT.lambdaSq_pos ht h1adm
  have h2 := hT.lambdaSq_pos ht h2adm
  have h : (lambdaSq Q t (.finite 2) F)⁻¹ ≤ 2 * (lambdaSq Q t (.finite 1) F)⁻¹ := by
    rw [lambdaSq_inv_eq_geometricNorm Q F ht h2adm]
    simp only [halfExponent]
    norm_num only
    refine geometricNorm_one_le ht
      (fun l ↦ maxDescendantSigmaStarInvMatrixNormAtScale_nonneg Q (hk l) F) (fun l ↦ (hC l).2)
      (lambdaSq_inv_eq_geometricNorm Q F ht h1adm).symm fun l ↦ ?_
    refine ((hT.maxDescendant_sigmaStarInv_le_maxDescendant_lambdaSq_inv (hk l) ht h1adm).trans
      (hT.maxDescendant_lambdaSq_inv_le (hk l) ht h1adm)).trans_eq (congrArg (· * _) ?_)
    exact weight_eq Q t l
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ h2 h1, one_mul] at h
  exact h

end AnomalousScaling
