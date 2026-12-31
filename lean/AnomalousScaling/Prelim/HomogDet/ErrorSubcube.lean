module

public import Homogenization.Book.Ch02.HomogenizationError
import Algsuperdiff.Section3.Provider.ErrorComparison.Monotonicity
import Homogenization.Book.Ch02.Theorems.HomogenizationError

/-!
# The homogenization error on subcubes, and in the exponent `q`

Two elementary properties of ABK26's `𝓔_{s,∞,q}`: it is controlled on a descendant of a cube by
the cube, and the `q = 1` quantity at `s` is at most the `q = 2` quantity at `s/2`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book
open Algsuperdiff.Section3.Provider.ErrorComparison

namespace AnomalousScaling

variable {d : ℕ} [NeZero d]

private theorem geometricWeight_nonneg_aux {s q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ q) (n : ℕ) :
    0 ≤ Ch02.geometricWeight s q n := by
  refine mul_nonneg (sub_nonneg.2 ?_) (Real.rpow_nonneg three_pos.le _)
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (by nlinarith only [mul_nonneg hs hq])

/-- `𝓔_{s,∞,q}(P) ≤ 3^{sj} 𝓔_{s,∞,q}(Q)` for a descendant `P` of `Q`, `j` generations down. -/
theorem homogenizationErrorOnCube_le_of_mem_descendants (F : Ch02.TriadicCoeffFamily d)
    {Q P : TriadicCube d} {j : ℕ} (hP : P ∈ descendantsAtScale Q (Q.scale - j)) (a0 : Mat d)
    {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    Ch02.HomogenizationErrorOnCube P s .infinity (.finite q) F a0 ≤
      (3 : ℝ) ^ (s * j) * Ch02.HomogenizationErrorOnCube Q s .infinity (.finite q) F a0 := by
  have hPs : P.scale = Q.scale - j := by
    have h : Q.scale - (j : ℤ) ≤ Q.scale := by lia
    rw [descendantsAtScale_eq_descendantsAtDepth Q h] at hP
    rw [scale_eq_sub_of_mem_descendantsAtDepth hP]
    lia
  set T : TriadicCube d → ℕ → ℝ := fun P0 n ↦ Ch02.geometricWeight s q n *
    Ch02.scaleResponseAtScale P0 (P0.scale - n) .infinity F a0 ^ q with hT
  have hsum : ∀ P0, Summable (T P0) := fun P0 ↦
    summable_geometricWeight_mul_scaleResponse_rpow P0 F a0 hs hq
  have hnn : ∀ P0 n, 0 ≤ T P0 n := fun P0 n ↦ mul_nonneg
    (geometricWeight_nonneg_aux hs.le hq.le n)
    (Real.rpow_nonneg (scaleResponse_depth_nonneg P0 F a0 n) _)
  have hstep : ∀ n : ℕ, T P n ≤ (3 : ℝ) ^ (s * q * j) * T Q (n + j) := fun n ↦ by
    have hw : Ch02.geometricWeight s q n =
        (3 : ℝ) ^ (s * q * j) * Ch02.geometricWeight s q (n + j) := by
      unfold Ch02.geometricWeight
      simp only [Real.rpow_eq_pow]
      rw [mul_left_comm, ← Real.rpow_add three_pos]
      congr 2
      push_cast
      ring
    have hidx : P.scale - (n : ℤ) = Q.scale - ((n + j : ℕ) : ℤ) := by
      rw [hPs]
      push_cast
      ring
    have hle := Ch02.scaleResponseAtScale_infinity_le_of_mem_descendantsAtScale F a0 hP
      (l := P.scale - (n : ℤ)) (by lia)
    simp only [hT]
    rw [hw, mul_assoc, ← hidx]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (scaleResponse_depth_nonneg P F a0 n) hle hq.le)
      (geometricWeight_nonneg_aux hs.le hq.le _)) (Real.rpow_nonneg three_pos.le _)
  have hshift : Summable fun n ↦ T Q (n + j) := (summable_nat_add_iff j).2 (hsum Q)
  have htail : ∑' n, T Q (n + j) ≤ ∑' n, T Q n := by
    rw [← (hsum Q).sum_add_tsum_nat_add j]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun n _ ↦ hnn Q n)
  have hle : ∑' n, T P n ≤ (3 : ℝ) ^ (s * q * j) * ∑' n, T Q n := by
    refine le_trans ((hsum P).tsum_le_tsum hstep (hshift.mul_left _)) ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left htail (Real.rpow_nonneg three_pos.le _)
  rw [homogenizationErrorOnCube_infinity_finite_eq_rpow_tsum,
    homogenizationErrorOnCube_infinity_finite_eq_rpow_tsum]
  simp only [Real.rpow_eq_pow]
  have h0 : ∀ P0, 0 ≤ ∑' n, T P0 n := fun P0 ↦ tsum_nonneg (hnn P0)
  refine (Real.rpow_le_rpow (h0 P) hle (one_div_nonneg.2 hq.le)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg three_pos.le _) (h0 Q), ← Real.rpow_mul three_pos.le]
  congr 2
  field_simp

/-- `𝓔_{s,∞,1} ≤ 𝓔_{s/2,∞,2}` (Jensen's inequality for the geometric weights). -/
theorem homogenizationErrorOnCube_one_le_two_half (F : Ch02.TriadicCoeffFamily d)
    (Q : TriadicCube d) (a0 : Mat d) {s : ℝ} (hs : 0 < s) :
    Ch02.HomogenizationErrorOnCube Q s .infinity (.finite 1) F a0 ≤
      Ch02.HomogenizationErrorOnCube Q (s / 2) .infinity (.finite 2) F a0 := by
  set w : ℕ → ℝ := fun n ↦ Ch02.geometricWeight s 1 n with hwdef
  set S : ℕ → ℝ := fun n ↦ Ch02.scaleResponseAtScale Q (Q.scale - n) .infinity F a0 with hSdef
  have hw : ∀ n, 0 ≤ w n := fun n ↦ geometricWeight_nonneg_aux hs.le zero_le_one n
  have hS : ∀ n, 0 ≤ S n := fun n ↦ scaleResponse_depth_nonneg Q F a0 n
  have hw2 : ∀ n, Ch02.geometricWeight (s / 2) 2 n = w n := fun n ↦ by
    simp only [hwdef]
    unfold Ch02.geometricWeight Ch02.geometricDiscount
    ring_nf
  have h1 : Summable fun n ↦ w n * S n := by
    have h := summable_geometricWeight_mul_scaleResponse_rpow Q F a0 hs one_pos
    simpa only [Real.rpow_eq_pow, Real.rpow_one] using h
  have h2 : Summable fun n ↦ w n * S n ^ 2 := by
    have h := summable_geometricWeight_mul_scaleResponse_rpow Q F a0 (half_pos hs) two_pos
    simpa only [Real.rpow_eq_pow, Real.rpow_two, hw2] using h
  set r : ℝ := (3 : ℝ) ^ (-s) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg three_pos.le _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hs)
  have hwr : ∀ n, w n = (1 - r) * r ^ n := fun n ↦ by
    simp only [hwdef, hr]
    unfold Ch02.geometricWeight Ch02.geometricDiscount
    simp only [Real.rpow_eq_pow, mul_one]
    rw [← Real.rpow_mul_natCast three_pos.le]
  have hmass : ∀ N, ∑ n ∈ Finset.range N, w n ≤ 1 := fun N ↦ by
    simp only [hwr, ← Finset.mul_sum]
    have h := (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range N)
      fun n _ ↦ pow_nonneg hr0 n
    rw [tsum_geometric_of_lt_one hr0 hr1] at h
    have h1r : 0 < 1 - r := by linarith
    calc (1 - r) * ∑ n ∈ Finset.range N, r ^ n ≤ (1 - r) * (1 - r)⁻¹ :=
          mul_le_mul_of_nonneg_left h h1r.le
      _ = 1 := mul_inv_cancel₀ h1r.ne'
  have hmain : ∑' n, w n * S n ≤ Real.sqrt (∑' n, w n * S n ^ 2) := by
    refine h1.tsum_le_of_sum_range_le fun N ↦ Real.le_sqrt_of_sq_le ?_
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range N)
      (r := fun n ↦ w n * S n) (f := w) (g := fun n ↦ w n * S n ^ 2)
      (fun n _ ↦ hw n) (fun n _ ↦ mul_nonneg (hw n) (sq_nonneg _)) (fun n _ ↦ le_of_eq (by ring))
    refine hcs.trans ?_
    have h3 : ∑ n ∈ Finset.range N, w n * S n ^ 2 ≤ ∑' n, w n * S n ^ 2 :=
      h2.sum_le_tsum _ fun n _ ↦ mul_nonneg (hw n) (sq_nonneg _)
    exact (mul_le_mul (hmass N) h3 (Finset.sum_nonneg fun n _ ↦
      mul_nonneg (hw n) (sq_nonneg _)) zero_le_one).trans_eq (one_mul _)
  rw [homogenizationErrorOnCube_infinity_finite_eq_rpow_tsum,
    homogenizationErrorOnCube_infinity_finite_eq_rpow_tsum]
  simp only [Real.rpow_eq_pow, Real.rpow_one, div_one, Real.rpow_two, hw2]
  rwa [← Real.sqrt_eq_rpow]

end AnomalousScaling
