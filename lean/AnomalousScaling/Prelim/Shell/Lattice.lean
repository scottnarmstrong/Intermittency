module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Uniform sums of one-cell decay weights

Both the squared pointwise weights and the absolute increment weights in
the proof of AZ Lemma 5.9(a) are summable uniformly in the observation point.
-/

public section

open Homogenization

namespace AnomalousScaling.Prelim.Shell

private theorem summable_latticeCoordWeight {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-p)) := by
  have hn := (summable_nat_add_iff (G := ℝ) 1).2 (Real.summable_nat_rpow_inv.2 hp)
  have he : Summable (fun n : ℕ ↦ (1 + (n : ℝ)) ^ (-p)) := by
    refine hn.congr fun n ↦ ?_
    rw [Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ)]
  apply summable_int_iff_summable_nat_and_neg.2
  constructor
  · refine he.congr fun n ↦ ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n)]
  · refine he.congr fun n ↦ ?_
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]

/-- Uniform finite lattice sums of `(1 + |x-z|)^(-q)` for every `q>d`. -/
theorem exists_shellLatticeSum_bound (d : ℕ) [NeZero d] (q : ℝ) (hq : d < q) :
    ∃ B : ℝ, 0 < B ∧ ∀ (x : Vec d) (s : Finset (Fin d → ℤ)),
      ∑ z ∈ s, (1 + Book.Ch02.vecNorm (x - fun i ↦ (z i : ℝ))) ^ (-q) ≤ B := by
  classical
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let p := q / d
  have hp : 1 < p := (lt_div_iff₀ hd).2 (by simpa only [one_mul] using hq)
  let w (n : ℤ) := (1 + |(n : ℝ)|) ^ (-p)
  have hw : Summable w := summable_latticeCoordWeight hp
  have hwn (n) : 0 ≤ w n := Real.rpow_nonneg (by positivity) _
  let T := ∑' n, w n
  have hT : 0 ≤ T := tsum_nonneg hwn
  let A := (2 : ℝ) ^ q
  have hA : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨1 + A * T ^ d, by positivity, ?_⟩
  intro x s
  let e : (Fin d → ℤ) ↪ (Fin d → ℤ) :=
    ⟨fun z i ↦ z i - ⌊x i⌋, fun z z' h ↦ by
      funext i
      have hi := congrFun h i
      change z i - ⌊x i⌋ = z' i - ⌊x i⌋ at hi
      omega⟩
  let u := s.map e
  let t (i : Fin d) := u.image fun z ↦ z i
  have htu : u ⊆ Fintype.piFinset t := fun z hz ↦
    Fintype.mem_piFinset.2 fun i ↦ Finset.mem_image_of_mem _ hz
  have hcoord (z : Fin d → ℤ) (i : Fin d) :
      1 + |((e z i : ℤ) : ℝ)| ≤ 2 * (1 + Book.Ch02.vecNorm (x - fun i ↦ (z i : ℝ))) := by
    have hround : |x i - ⌊x i⌋| ≤ 1 := by
      exact abs_le.2 ⟨by linarith only [Int.floor_le (x i)], by linarith only [Int.lt_floor_add_one (x i)]⟩
    have hdist : |(z i : ℝ) - x i| ≤ Book.Ch02.vecNorm (x - fun i ↦ (z i : ℝ)) := by
      rw [abs_sub_comm (z i : ℝ) (x i)]
      exact PiLp.norm_apply_le (WithLp.toLp 2 (x - fun i ↦ (z i : ℝ))) i
    change 1 + |((z i - ⌊x i⌋ : ℤ) : ℝ)| ≤ _
    rw [Int.cast_sub]
    have htri := abs_add_le ((z i : ℝ) - x i) (x i - ⌊x i⌋)
    rw [sub_add_sub_cancel] at htri
    linarith only [htri, hround, hdist, Book.Ch02.vecNorm_nonneg (x - fun i ↦ (z i : ℝ))]
  have hpt (z : Fin d → ℤ) :
      (1 + Book.Ch02.vecNorm (x - fun i ↦ (z i : ℝ))) ^ (-q) ≤
        A * ∏ i : Fin d, w (e z i) := by
    let r := 1 + Book.Ch02.vecNorm (x - fun i ↦ (z i : ℝ))
    have hr : 0 < r := add_pos_of_pos_of_nonneg one_pos (Book.Ch02.vecNorm_nonneg _)
    have hpow : ((2 * r) ^ (-p)) ^ d ≤ ∏ i : Fin d, w (e z i) := by
      conv_lhs => rw [← Fintype.card_fin d, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦
        Real.rpow_le_rpow_of_nonpos (by positivity) (hcoord z i) (by linarith)
    have he : -p * (d : ℝ) = -q := by dsimp only [p]; field_simp
    rw [← Real.rpow_mul_natCast (by positivity), he,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hpow
    have h := mul_le_mul_of_nonneg_left hpow hA.le
    rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul] at h
    exact h
  calc
    _ ≤ ∑ z ∈ s, A * ∏ i : Fin d, w (e z i) := Finset.sum_le_sum fun z _ ↦ hpt z
    _ = A * ∑ z ∈ u, ∏ i : Fin d, w (z i) := by simp only [u, Finset.sum_map, Finset.mul_sum]
    _ ≤ A * ∏ i : Fin d, ∑ n ∈ t i, w n := by
      rw [Finset.prod_univ_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg htu fun _ _ _ ↦
          Finset.prod_nonneg fun _ _ ↦ hwn _) hA.le
    _ ≤ A * T ^ d := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      conv_rhs => rw [← Fintype.card_fin d, ← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ ?_ ?_
      · exact fun _ _ ↦ Finset.sum_nonneg fun n _ ↦ hwn n
      · exact fun i _ ↦ hw.sum_le_tsum (t i) (fun n _ ↦ hwn n)
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

end AnomalousScaling.Prelim.Shell
