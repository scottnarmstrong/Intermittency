module

public import Homogenization.Book.Ch02.MultiscaleEllipticity
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties

/-! # Ellipticity index comparisons for fractional Caccioppoli -/

public section

namespace SpontaneousStochasticity.FractionalCaccioppoli

open Homogenization Homogenization.Book.Ch02

/-- On the contraction good cell the (q=1) indices are compared at fixed
summation exponent, from (1/32) to (3/16). -/
theorem caccEllipticity_threeSixteenths_le_oneThirtySecond_one
    {d : ℕ} [NeZero d] (Q : TriadicCube d) (a : TriadicCoeffFamily d) :
    LambdaS Q (3 / 16) a ≤ LambdaSq Q (1 / 32) (.finite 1) a ∧
      (lambdaS Q (3 / 16) a)⁻¹ ≤ (lambdaSq Q (1 / 32) (.finite 1) a)⁻¹ := by
  have ht : (0 : ℝ) < 1 / 32 := by norm_num
  have hts : (1 / 32 : ℝ) < 3 / 16 := by norm_num
  have hq : (1 : ℝ) ≤ 1 := le_rfl
  refine ⟨LambdaSq_finite_antitone Q a ht hts hq, ?_⟩
  exact (inv_le_inv₀ (lambdaSq_finite_pos Q a (ht.trans hts) hq)
    (lambdaSq_finite_pos Q a ht hq)).mpr (lambdaSq_finite_mono Q a ht hts hq)

private theorem caccEllipticity_weight_one_eq_two (s : ℝ) (n : ℕ) :
    Book.Ch02.geometricWeight s 1 n = Book.Ch02.geometricWeight (s / 2) 2 n := by
  unfold Book.Ch02.geometricWeight Book.Ch02.geometricDiscount
  rw [show -s * (1 : ℝ) = -(s / 2) * 2 by ring]

private theorem caccEllipticity_one_le_half_two
    {d : ℕ} [NeZero d] (Q : TriadicCube d) (a : TriadicCoeffFamily d)
    {s : ℝ} (hs : 0 < s) :
    LambdaS Q s a ≤ LambdaSq Q (s / 2) (.finite 2) a ∧
      (lambdaS Q s a)⁻¹ ≤ (lambdaSq Q (s / 2) (.finite 2) a)⁻¹ := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hq : (0 : ℝ) < 2 := by norm_num
  have hsq : 0 ≤ s / 2 * (2 : ℝ) := mul_nonneg hs2.le hq.le
  constructor
  · have hJ := LambdaSq_finite_one_le_tsum_weighted_maxDescendantBMatrixNormAtScale Q a hs
    have hseries := LambdaSqFinite_rpow_q_div_two_eq_tsum Q (s / 2) 2 a hq hsq
    simp only [caccEllipticity_weight_one_eq_two] at hJ
    have hh : LambdaSq Q (s / 2) (.finite 2) a =
        ∑' n : ℕ, Book.Ch02.geometricWeight (s / 2) 2 n *
          maxDescendantBMatrixNormAtScale Q (Q.scale - (n : ℤ)) a := by
      simpa only [show (2 / 2 : ℝ) = 1 by norm_num,
        show ∀ y : ℝ, Real.rpow y 1 = y from Real.rpow_one] using hseries
    rw [hh]
    exact hJ
  · have hJ := lambdaSq_finite_one_inv_le_tsum_weighted_maxDescendantSigmaStarInvMatrixNormAtScale Q a hs
    have hseries := lambdaSqFinite_rpow_neg_q_div_two_eq_tsum Q (s / 2) 2 a hq hsq
    simp only [caccEllipticity_weight_one_eq_two] at hJ
    have hh : (lambdaSq Q (s / 2) (.finite 2) a)⁻¹ =
        ∑' n : ℕ, Book.Ch02.geometricWeight (s / 2) 2 n *
          maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (n : ℤ)) a := by
      simpa only [show (-2 / 2 : ℝ) = -1 by norm_num, show (2 / 2 : ℝ) = 1 by norm_num,
        show ∀ y : ℝ, Real.rpow y (-1) = y⁻¹ from Real.rpow_neg_one,
        show ∀ y : ℝ, Real.rpow y 1 = y from Real.rpow_one] using hseries
    rwa [hh]

/-- On the rate good block, the two (q=1) factors at (3/16) are
dominated by the (q=2) tests at (1/32). -/
theorem caccEllipticity_threeSixteenths_le_oneThirtySecond_two
    {d : ℕ} [NeZero d] (Q : TriadicCube d) (a : TriadicCoeffFamily d) :
    LambdaS Q (3 / 16) a ≤ LambdaSq Q (1 / 32) (.finite 2) a ∧
      (lambdaS Q (3 / 16) a)⁻¹ ≤ (lambdaSq Q (1 / 32) (.finite 2) a)⁻¹ := by
  obtain ⟨hU, hL⟩ := caccEllipticity_one_le_half_two Q a (s := 3 / 16) (by norm_num)
  have ht : (0 : ℝ) < 1 / 32 := by norm_num
  have hts : (1 / 32 : ℝ) < (3 / 16) / 2 := by norm_num
  have hq : (1 : ℝ) ≤ 2 := by norm_num
  refine ⟨hU.trans (LambdaSq_finite_antitone Q a ht hts hq), hL.trans ?_⟩
  exact (inv_le_inv₀ (lambdaSq_finite_pos Q a (ht.trans hts) hq)
    (lambdaSq_finite_pos Q a ht hq)).mpr (lambdaSq_finite_mono Q a ht hts hq)

end SpontaneousStochasticity.FractionalCaccioppoli
