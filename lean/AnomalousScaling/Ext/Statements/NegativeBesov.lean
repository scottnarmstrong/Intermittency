module

public import Homogenization.Besov.Basic
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Homogenization.Besov.Negative
import Homogenization.Geometry.TriadicPartition
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# The negative Besov seminorm of a vector field, for all finite exponents

Display (C.4) of ABK26 for vector fields: the `ℓ^q` sum over the scales of the `ℓ^p` means of the
Euclidean norms of the means over the disjoint triadic subcubes. The module also compares the
exponents `p` at one scale.
-/

public section

open Homogenization
open Homogenization.Book.Ch02 (vecNorm vecNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- The normalized `ℓ^p` mean of `|(F)_R|` over the depth-`k` descendants `R` of `Q`. -/
@[expose] noncomputable def cubeMeansNorm (Q : TriadicCube d) (p : ℝ) (F : Vec d → Vec d) (k : ℕ) :
    ℝ :=
  descendantsAverage Q k (fun R ↦ vecNorm (cubeAverageVec R F) ^ p) ^ (1 / p)

/-- The seminorm `[F]_{B^{-s}_{p,q}(Q)}` of ABK26, (C.4), for finite `p` and `q`. For `Q` of side
`3^m` the index `k` stands for the scale `n = m - k`. -/
@[expose] noncomputable def negBesovESeminorm (Q : TriadicCube d) (s p q : ℝ) (F : Vec d → Vec d) :
    ℝ≥0∞ :=
  (∑' k : ℕ, ENNReal.ofReal ((cubeScaleFactor Q / 3 ^ k) ^ s * cubeMeansNorm Q p F k) ^ q) ^ (1 / q)

theorem cubeMeansNorm_nonneg (Q : TriadicCube d) (p : ℝ) (F : Vec d → Vec d) (k : ℕ) :
    0 ≤ cubeMeansNorm Q p F k :=
  Real.rpow_nonneg (descendantsAverage_nonneg Q k _ fun _ _ ↦
    Real.rpow_nonneg (vecNorm_nonneg _) _) _

theorem cubeMeansNorm_rpow (Q : TriadicCube d) {p : ℝ} (hp : 0 < p) (F : Vec d → Vec d) (k : ℕ) :
    cubeMeansNorm Q p F k ^ p = descendantsAverage Q k fun R ↦ vecNorm (cubeAverageVec R F) ^ p := by
  rw [cubeMeansNorm, ← Real.rpow_mul (descendantsAverage_nonneg Q k _ fun _ _ ↦
    Real.rpow_nonneg (vecNorm_nonneg _) _), one_div_mul_cancel hp.ne', Real.rpow_one]

theorem negBesovESeminorm_one (Q : TriadicCube d) (s p : ℝ) (F : Vec d → Vec d) :
    negBesovESeminorm Q s p 1 F =
      ∑' k : ℕ, ENNReal.ofReal ((cubeScaleFactor Q / 3 ^ k) ^ s * cubeMeansNorm Q p F k) := by
  simp only [negBesovESeminorm, ENNReal.rpow_one, div_one]

/-- The comparison of the exponents at one scale: there are `3^{dk}` cubes, so passing from `ℓ^p`
to `ℓ^q` costs at most `3^{θk}` when `d(1/p - 1/q) ≤ θ` and `0 ≤ θ`. -/
theorem cubeMeansNorm_le_mul {p q θ : ℝ} (hp : 0 < p) (hq : 0 < q) (hθ : 0 ≤ θ)
    (h : d * (1 / p - 1 / q) ≤ θ) (Q : TriadicCube d) (F : Vec d → Vec d) (k : ℕ) :
    cubeMeansNorm Q q F k ≤ ((3 : ℝ) ^ k) ^ θ * cubeMeansNorm Q p F k := by
  set D := descendantsAtDepth Q k with hD
  set a : TriadicCube d → ℝ := fun R ↦ vecNorm (cubeAverageVec R F)
  have ha : ∀ R, 0 ≤ a R := fun R ↦ vecNorm_nonneg _
  have hcard : (D.card : ℝ) = ((3 : ℝ) ^ k) ^ (d : ℝ) := by
    rw [hD, descendantsAtDepth_card, Real.rpow_natCast]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hK : (0 : ℝ) < D.card := by rw [hcard]; positivity
  have hsum : ∀ r : ℝ, 0 ≤ ∑ R ∈ D, a R ^ r := fun r ↦
    Finset.sum_nonneg fun R _ ↦ Real.rpow_nonneg (ha R) _
  have h3 : (1 : ℝ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
  have hmean : ∀ r : ℝ, 0 < r → cubeMeansNorm Q r F k =
      (D.card : ℝ) ^ (-(1 / r)) * (∑ R ∈ D, a R ^ r) ^ (1 / r) := by
    intro r _
    rw [cubeMeansNorm, descendantsAverage, Real.mul_rpow (inv_nonneg.2 hK.le) (hsum r),
      Real.inv_rpow hK.le, ← Real.rpow_neg hK.le]
  rcases le_total p q with hpq | hqp
  · set N := (∑ R ∈ D, a R ^ p) ^ (1 / p) with hN
    have hN0 : 0 ≤ N := Real.rpow_nonneg (hsum p) _
    have hNp : N ^ p = ∑ R ∈ D, a R ^ p := by
      rw [hN, ← Real.rpow_mul (hsum p), one_div, inv_mul_cancel₀ hp.ne', Real.rpow_one]
    have hle : ∀ R ∈ D, a R ≤ N := by
      intro R hR
      have h1 : a R ^ p ≤ N ^ p := hNp ▸
        Finset.single_le_sum (f := fun R ↦ a R ^ p) (fun R _ ↦ Real.rpow_nonneg (ha R) _) hR
      exact (Real.rpow_le_rpow_iff (ha R) hN0 hp).1 h1
    have hq' : ∑ R ∈ D, a R ^ q ≤ N ^ q := by
      have h1 : ∀ x : ℝ, 0 ≤ x → x ^ q = x ^ (q - p) * x ^ p := fun x hx ↦ by
        rw [← Real.rpow_add_of_nonneg hx (sub_nonneg.2 hpq) hp.le, sub_add_cancel]
      rw [h1 N hN0, hNp, Finset.mul_sum]
      refine Finset.sum_le_sum fun R hR ↦ ?_
      rw [h1 _ (ha R)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (ha R) (hle R hR) (sub_nonneg.2 hpq))
        (Real.rpow_nonneg (ha R) _)
    have hroot : (∑ R ∈ D, a R ^ q) ^ (1 / q) ≤ N := by
      refine (Real.rpow_le_rpow (hsum q) hq' (by positivity)).trans_eq ?_
      rw [← Real.rpow_mul hN0, mul_one_div_cancel hq.ne', Real.rpow_one]
    rw [hmean q hq, hmean p hp, ← hN, ← mul_assoc]
    refine mul_le_mul ?_ hroot (Real.rpow_nonneg (hsum q) _) (by positivity)
    have h1 : (D.card : ℝ) ^ (-(1 / q)) =
        ((3 : ℝ) ^ k) ^ (d * (1 / p - 1 / q)) * (D.card : ℝ) ^ (-(1 / p)) := by
      rw [hcard, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by positivity)]
      congr 1
      ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h3 h) (by positivity)
  · have hle : cubeMeansNorm Q q F k ≤ cubeMeansNorm Q p F k := by
      have hw : ∑ _R ∈ D, (D.card : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hK.ne']
      have hj := Real.rpow_arith_mean_le_arith_mean_rpow D (fun _ ↦ (D.card : ℝ)⁻¹)
        (fun R ↦ a R ^ q) (fun _ _ ↦ inv_nonneg.2 hK.le) hw
        (fun R _ ↦ Real.rpow_nonneg (ha R) _) ((one_le_div hq).2 hqp)
      simp only [← Real.rpow_mul (ha _), mul_div_cancel₀ _ hq.ne', ← Finset.mul_sum] at hj
      have h0 : 0 ≤ (D.card : ℝ)⁻¹ * ∑ R ∈ D, a R ^ q := mul_nonneg (inv_nonneg.2 hK.le) (hsum q)
      have h := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hj (show 0 ≤ 1 / p by positivity)
      rw [← Real.rpow_mul h0, div_mul_div_comm, mul_one, mul_comm q p, ← div_div,
        div_self hp.ne'] at h
      exact h
    exact hle.trans (le_mul_of_one_le_left (cubeMeansNorm_nonneg Q p F k)
      (Real.one_le_rpow h3 hθ))

/-- With `L` the side of `Q`: `[F]_{B^{-1}_{q,1}(Q)} ≤ L^{1-s} [F]_{B^{-s}_{p,1}(Q)}` if `s ≤ 1` and
`d(1/p - 1/q) ≤ 1 - s`. -/
theorem negBesovESeminorm_one_le {s p q : ℝ} (hs : s ≤ 1) (hp : 0 < p) (hq : 0 < q)
    (h : d * (1 / p - 1 / q) ≤ 1 - s) (Q : TriadicCube d) (F : Vec d → Vec d) :
    negBesovESeminorm Q 1 q 1 F ≤
      ENNReal.ofReal (cubeScaleFactor Q ^ (1 - s)) * negBesovESeminorm Q s p 1 F := by
  have hL : 0 < cubeScaleFactor Q := zpow_pos (by norm_num) _
  rw [negBesovESeminorm_one, negBesovESeminorm_one, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k ↦ ?_
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hw : 0 < cubeScaleFactor Q / 3 ^ k := by positivity
  refine (mul_le_mul_of_nonneg_left (cubeMeansNorm_le_mul hp hq (sub_nonneg.2 hs) h Q F k)
    (Real.rpow_nonneg hw.le _)).trans (le_of_eq ?_)
  have h1 : (cubeScaleFactor Q / 3 ^ k) ^ (1 : ℝ) =
      (cubeScaleFactor Q / 3 ^ k) ^ s * (cubeScaleFactor Q / 3 ^ k) ^ (1 - s) := by
    rw [← Real.rpow_add hw, add_sub_cancel]
  have h3 : (0 : ℝ) < ((3 : ℝ) ^ k) ^ (1 - s) := by positivity
  rw [h1, Real.div_rpow hL.le (by positivity) (1 - s)]
  field_simp

end AnomalousScaling
