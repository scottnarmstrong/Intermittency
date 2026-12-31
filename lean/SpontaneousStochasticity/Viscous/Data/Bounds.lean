module

public import SpontaneousStochasticity.Viscous.Data.Series
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import SpontaneousStochasticity.Viscous.Data.DyadicBounds
import Algsuperdiff.Section5.Provider.DivergenceContraction
import Algsuperdiff.Section5.Support.VecGauge
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Local logarithmic bounds, growth, and the Hölder modulus -/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Section5.Support DivergenceFormProcess.Decay
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma)

private theorem operatorNorm_le_entrywise (M : Mat d) :
    matrixOperatorNorm M ≤ (d : ℝ) ^ 2 * ‖M‖ := by
  calc
    matrixOperatorNorm M ≤ ∑ i, ∑ k, |M i k| := by
      simpa only [matrixOperatorNorm_zero, Matrix.zero_apply, sub_zero, zero_add] using
        matrixOperatorNorm_le_matrixOperatorNorm_add_sum_abs_sub_entries M 0
    _ ≤ ∑ _i : Fin d, ∑ _k : Fin d, ‖M‖ :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => by
        simpa only [Real.norm_eq_abs] using Matrix.norm_entry_le_entrywise_sup_norm M
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two]
      ring

private theorem dyadic_radius {R : ℝ} (hR : 1 ≤ R) :
    ∃ k : ℕ, R ≤ (2 : ℝ) ^ k ∧
      Real.sqrt (1 + (k : ℝ)) ≤
        Real.sqrt (2 + (Real.log 2)⁻¹) * Real.sqrt (1 + Real.log R) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hlog : 0 ≤ Real.log R := Real.log_nonneg hR
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let t := Real.logb 2 R
  let k := ⌈t⌉₊
  have ht : 0 ≤ t := div_nonneg hlog hl2.le
  refine ⟨k, ?_, ?_⟩
  · rw [← Real.rpow_natCast]
    exact (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hR0).1 (Nat.le_ceil t)
  · rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have hc : (k : ℝ) < t + 1 := Nat.ceil_lt_add_one ht
    have hp : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr hl2.le
    change (k : ℝ) < Real.log R / Real.log 2 + 1 at hc
    rw [div_eq_mul_inv] at hc
    linarith only [hc, hp, hlog, show
      (2 + (Real.log 2)⁻¹) * (1 + Real.log R) =
        2 + Real.log R * (Real.log 2)⁻¹ + (Real.log 2)⁻¹ + 2 * Real.log R by ring]

private theorem sqrt_log_mul_quarter {R : ℝ} (hR : 1 ≤ R) :
    Real.sqrt (1 + Real.log R) * R ^ (1 / 4 : ℝ) ≤ Real.sqrt 3 * Real.sqrt R := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hrp : 1 ≤ R ^ (1 / 2 : ℝ) := Real.one_le_rpow hR (by norm_num)
  have hl := Real.log_le_rpow_div hR0 (by norm_num : (0 : ℝ) < 1 / 2)
  have hl' : 1 + Real.log R ≤ 3 * R ^ (1 / 2 : ℝ) := by linarith only [hl, hrp]
  calc
    _ ≤ Real.sqrt (3 * R ^ (1 / 2 : ℝ)) * R ^ (1 / 4 : ℝ) := by gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_eq_rpow (R ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul hR0, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num,
        mul_assoc, ← Real.rpow_add (zero_lt_one.trans_le hR),
        show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

include hgamma in
private theorem div_le_deriv {x : Vec d} :
    vecNorm (skewFieldDiv (anchoredStream_smooth j) x) ≤
      (Real.sqrt d * d) * ‖∑' m : ℕ, (j.1 ((m : ℤ) + 1)).deriv x‖ := by
  refine (vecNorm_le_sqrt_dim_mul_norm _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  exact Algsuperdiff.Section5.Provider.norm_matFieldDiv_le
    (anchoredStream_smooth_hasFDerivAt hgamma j x)

/-- One constant controls the rough stream, the smooth divergence, the full stream's
growth, and its local Hölder modulus. -/
theorem anchoredStream_split_bounds :
    ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, 1 ≤ R →
        (∀ x : Vec d, vecNorm x < R →
          matrixOperatorNorm (anchoredStream_rough j x) ≤ C * Real.sqrt (1 + Real.log R) ∧
          vecNorm (skewFieldDiv (anchoredStream_smooth j) x) ≤ C * Real.sqrt (1 + Real.log R) ∧
          matrixOperatorNorm (anchoredStream hgamma j x) ≤ C * Real.sqrt R) ∧
        ∀ x y : Vec d, vecNorm x < R → vecNorm y < R → vecNorm (x - y) ≤ 1 / 2 →
          matrixOperatorNorm (anchoredStream hgamma j x - anchoredStream hgamma j y) ≤
            C * Real.sqrt (1 + Real.log R) * Real.rpow (vecNorm (x - y)) (gamma / 2) := by
  obtain ⟨A, hA, h⟩ := anchoredStream_dyadic_bounds hgamma j
  let L := Real.sqrt (2 + (Real.log 2)⁻¹)
  let B := max ((d : ℝ) ^ 2) (Real.sqrt d * d)
  let M := B * A * L
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hB : 0 ≤ B := (sq_nonneg _).trans (le_max_left _ _)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  let C := 1 + M + 2 * Real.sqrt 3 * M
  have hM3 : 0 ≤ 2 * Real.sqrt 3 * M := by positivity
  have hMC : M ≤ C := by
    dsimp only [C]
    linarith only [hM3]
  have hGC : 2 * Real.sqrt 3 * M ≤ C := by dsimp only [C]; linarith only [hM]
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun R hR => ?_⟩
  obtain ⟨k, hk, hW⟩ := dyadic_radius hR
  let W := Real.sqrt (1 + (k : ℝ))
  let Z := Real.sqrt (1 + Real.log R)
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hZ : 0 ≤ Z := Real.sqrt_nonneg _
  have htransfer {q u b : ℝ} (hbB : b ≤ B)
      (hq : q ≤ b * u) (hu : 0 ≤ u) (huw : u ≤ A * W) : q ≤ M * Z := by
    refine hq.trans ((mul_le_mul hbB huw hu hB).trans ?_)
    change W ≤ L * Z at hW
    calc
      B * (A * W) ≤ B * (A * (L * Z)) := by gcongr
      _ = M * Z := by dsimp only [M]; ring
  constructor
  · intro x hx
    obtain ⟨hs, hd, hg⟩ := (h k).1 x (hx.trans_le hk)
    refine ⟨(htransfer (le_max_left _ _) (operatorNorm_le_entrywise _)
        (norm_nonneg _) hs).trans (by gcongr),
      (htransfer (le_max_right _ _) (div_le_deriv hgamma j)
        (norm_nonneg _) hd).trans (by gcongr), ?_⟩
    have hRpow : 1 ≤ R ^ (1 / 4 : ℝ) := Real.one_le_rpow hR (by norm_num)
    have hxp : vecNorm x ^ (1 / 4 : ℝ) ≤ R ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (vecNorm_nonneg _) hx.le (by norm_num)
    have hnorm : ‖anchoredStream hgamma j x‖ ≤ 2 * A * W * R ^ (1 / 4 : ℝ) := by
      rw [anchoredStream_eq_rough_add_smooth]
      refine (norm_add_le _ _).trans ((add_le_add hs hg).trans ?_)
      calc
        A * W + A * W * vecNorm x ^ (1 / 4 : ℝ) ≤ A * W * R ^ (1 / 4 : ℝ) +
            A * W * R ^ (1 / 4 : ℝ) := by
          exact add_le_add (le_mul_of_one_le_right (by positivity) hRpow)
            (mul_le_mul_of_nonneg_left hxp (by positivity))
        _ = _ := by ring
    refine (operatorNorm_le_entrywise _).trans ?_
    calc
      (d : ℝ) ^ 2 * ‖anchoredStream hgamma j x‖ ≤ B * (2 * A * (L * Z) * R ^ (1 / 4 : ℝ)) := by
        refine mul_le_mul (le_max_left _ _) (hnorm.trans ?_) (norm_nonneg _) hB
        gcongr
      _ = 2 * M * (Z * R ^ (1 / 4 : ℝ)) := by dsimp only [M]; ring
      _ ≤ 2 * M * (Real.sqrt 3 * Real.sqrt R) := by
        exact mul_le_mul_of_nonneg_left (sqrt_log_mul_quarter hR) (by positivity)
      _ = (2 * Real.sqrt 3 * M) * Real.sqrt R := by ring
      _ ≤ _ := by gcongr
  · intro x y hx hy hxy
    have hi := (h k).2 x y (hx.trans_le hk) (hy.trans_le hk)
      (hxy.trans (by norm_num))
    let P := vecNorm (x - y) ^ (gamma / 2)
    have hP : 0 ≤ P := Real.rpow_nonneg (vecNorm_nonneg _) _
    refine (operatorNorm_le_entrywise _).trans ?_
    calc
      (d : ℝ) ^ 2 * ‖anchoredStream hgamma j x - anchoredStream hgamma j y‖ ≤
          B * (A * (L * Z) * P) := by
        refine mul_le_mul (le_max_left _ _) (hi.trans ?_) (norm_nonneg _) hB
        gcongr
      _ = M * Z * P := by dsimp only [M]; ring
      _ ≤ C * Z * P := by gcongr

end SpontaneousStochasticity.Viscous
