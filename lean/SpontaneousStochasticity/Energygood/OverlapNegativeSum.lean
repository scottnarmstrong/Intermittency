module

public import SpontaneousStochasticity.Energygood.OverlapNegativeDepth
public import SpontaneousStochasticity.BesovPoincare.Depth
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Summing the local negative-gradient energies over the overlap cover -/

public section

namespace SpontaneousStochasticity.Energygood

open Homogenization MeasureTheory
open scoped ENNReal

private theorem energygood_negative_sum_eq {d : ℕ} (Q : TriadicCube d)
    (F : CubeEuclideanLpField Q FiniteLpExponent.two) :
    ENNReal.ofReal (cubeBesovNegativeVectorSeminormTwo Q (1 / 4) F.toField ^ 2) =
      ∑' n : ℕ, ENNReal.ofReal ((3 : ℝ) ^ (-((n : ℝ) / 2)) *
        cubeBesovNegativeVectorDepthAverage Q F.toField n) := by
  let s : FractionalOrder := ⟨1 / 4, by norm_num, by norm_num⟩
  rw [BesovPoincare.besov_negative_seminorm_sq_eq_running_tsum Q s F, ← ENNReal.tsum_mul_left]
  simp_rw [← BesovPoincare.besov_negative_depth_sq_eq_running Q s F]
  apply tsum_congr
  intro n
  unfold cubeBesovNegativeVectorDepthSeminorm
  rw [mul_pow, Real.sq_sqrt (cubeBesovNegativeVectorDepthAverage_nonneg _ _ _),
    ← Real.rpow_natCast, Real.rpow_eq_pow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
  congr 3
  change -(1 / 4 : ℝ) * (n : ℝ) * 2 = -(n / 2)
  ring

private theorem energygood_negative_center_average {d : ℕ}
    (Q : TriadicCube d) (j : ℕ) (g : TriadicCube d → ℝ) (hg : ∀ S, 0 ≤ g S) :
    ENNReal.ofReal (ScalarOverlap.centersAverage Q j g) =
      ((ScalarOverlap.centersAtDepth Q j).card : ℝ≥0∞)⁻¹ *
        ∑ S ∈ ScalarOverlap.centersAtDepth Q j, ENNReal.ofReal (g S) := by
  have hc : (0 : ℝ) < ((ScalarOverlap.centersAtDepth Q j).card : ℝ) := by
    exact_mod_cast ScalarOverlap.centersAtDepth_card_pos Q j
  unfold ScalarOverlap.centersAverage
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), ENNReal.ofReal_inv_of_pos hc,
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun S _ => hg S)]

/-- The averaged squares of the normalized quarter-order negative norms
on the overlap cover are bounded by the parent norm squared, with the
factor for the change in normalization from parent to overlap scale. -/
theorem block_overlap_negative_sum_le {d : ℕ} (Q : TriadicCube d) (j : ℕ)
    (G : CubeEuclideanLpField Q FiniteLpExponent.two)
    (F : ∀ S : TriadicCube d, CubeEuclideanLpField (originCube d (S.scale + 1)) FiniteLpExponent.two)
    (hF : ∀ S ∈ ScalarOverlap.centersAtDepth Q j, (F S).toField =
      fun x => G.toField (x + triadicCubeShift S)) :
    ((ScalarOverlap.centersAtDepth Q j).card : ℝ≥0∞)⁻¹ *
      (∑ S ∈ ScalarOverlap.centersAtDepth Q j,
        ENNReal.ofReal (cubeBesovNegativeVectorSeminormTwo (originCube d (S.scale + 1))
          (1 / 4) (F S).toField ^ 2)) ≤
      ENNReal.ofReal (3 * (3 : ℝ) ^ d * (3 : ℝ) ^ ((j : ℝ) / 2)) *
        ENNReal.ofReal (cubeBesovNegativeVectorSeminormTwo Q (1 / 4) G.toField ^ 2) := by
  let D := ScalarOverlap.centersAtDepth Q j
  let a (n : ℕ) (S : TriadicCube d) :=
    cubeBesovNegativeVectorDepthAverage (originCube d (S.scale + 1)) (F S).toField n
  let b (n : ℕ) := cubeBesovNegativeVectorDepthAverage Q G.toField n
  let q (n : ℕ) : ℝ := (3 : ℝ) ^ (-((n : ℝ) / 2))
  let C : ℝ := (3 : ℝ) ^ d * (3 : ℝ) ^ ((j : ℝ) / 2)
  have ha0 (n : ℕ) (S : TriadicCube d) : 0 ≤ a n S :=
    cubeBesovNegativeVectorDepthAverage_nonneg _ _ _
  have hb0 (n : ℕ) : 0 ≤ b n := cubeBesovNegativeVectorDepthAverage_nonneg _ _ _
  have ha (l : ℕ) : ScalarOverlap.centersAverage Q j (a (l + 1)) ≤
      (3 : ℝ) ^ d * b (j + 1 + l) := by
    refine (ScalarOverlap.centersAverage_le_centersAverage Q j ?_).trans
      (block_overlap_negative_depth_average_le Q j l G.toField)
    intro S hS
    dsimp only [a]
    rw [hF S hS]
  have hzero : ScalarOverlap.centersAverage Q j (a 0) ≤ (3 : ℝ) ^ d * b (j + 1) := by
    refine (ScalarOverlap.centersAverage_le_centersAverage Q j ?_).trans (by simpa using ha 0)
    intro S _
    apply block_overlap_negative_depth_zero_le
    exact MemLp.of_eval fun i => (F S).euclideanMemLp.eval_piLp i
  have hq (l : ℕ) : q (l + 1) * (3 : ℝ) ^ d = C * q (j + 1 + l) := by
    dsimp only [q, C]
    rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
    rw [mul_comm ((3 : ℝ) ^ (-((↑(l + 1) : ℝ) / 2)))]
    congr 1
    push_cast
    ring
  have hzero' : (3 : ℝ) ^ d ≤ 2 * C * q (j + 1) := by
    change (3 : ℝ) ^ d ≤ 2 * C * q (j + 1 + 0)
    rw [mul_assoc, ← hq 0, ← mul_assoc]
    have H : 1 ≤ 2 * q 1 := by
      have h : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.2 (by norm_num)
      dsimp only [q]
      rw [Nat.cast_one]
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
      exact (le_mul_inv_iff₀ (Real.sqrt_pos.2 (by norm_num))).2 (by simpa using h)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right H (by positivity : 0 ≤ (3 : ℝ) ^ d)
  let A (n : ℕ) := ENNReal.ofReal (q n * ScalarOverlap.centersAverage Q j (a n))
  let B (n : ℕ) := ENNReal.ofReal (q n * b n)
  have hA0 : A 0 ≤ ENNReal.ofReal (2 * C) * B (j + 1) := by
    dsimp only [A, B, q]
    rw [Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero, one_mul]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C)]
    apply ENNReal.ofReal_le_ofReal (hzero.trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hzero' (hb0 _)
  have hAs (l : ℕ) : A (l + 1) ≤ ENNReal.ofReal C * B (j + 1 + l) := by
    dsimp only [A, B]
    rw [← ENNReal.ofReal_mul (by dsimp [C]; positivity)]
    apply ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (ha l)
      (by dsimp [q]; positivity)).trans ?_)
    rw [← mul_assoc, hq, mul_assoc]
  have hsum : (∑' n : ℕ, A n) ≤ ENNReal.ofReal (3 * C) * (∑' n : ℕ, B n) := by
    rw [tsum_eq_zero_add' ENNReal.summable]
    have htail : (∑' n : ℕ, A (n + 1)) ≤ ENNReal.ofReal C * (∑' n : ℕ, B n) := by
      refine (ENNReal.tsum_le_tsum hAs).trans ?_
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right (ENNReal.tsum_comp_le_tsum_of_injective
        (f := fun n : ℕ => j + 1 + n) (fun _ _ h => Nat.add_left_cancel h) B) _
    refine (add_le_add (hA0.trans (mul_le_mul_right (ENNReal.le_tsum (f := B) (j + 1)) _)) htail).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add (by dsimp [C]; positivity) (by dsimp [C]; positivity),
      show 2 * C + C = 3 * C by ring]
  have he (n : ℕ) : A n =
      ((D.card : ℝ≥0∞)⁻¹) * ∑ S ∈ D, ENNReal.ofReal (q n * a n S) := by
    change ENNReal.ofReal (q n * ScalarOverlap.centersAverage Q j (a n)) = _
    rw [← energygood_negative_center_average Q j _ (fun S =>
      mul_nonneg (by dsimp [q]; positivity) (ha0 n S))]
    congr 1
    change q n * ((D.card : ℝ)⁻¹ * ∑ S ∈ D, a n S) =
      (D.card : ℝ)⁻¹ * ∑ S ∈ D, (q n * a n S)
    rw [← Finset.mul_sum, mul_left_comm]
  simp_rw [energygood_negative_sum_eq, ← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  rw [← ENNReal.tsum_mul_left]
  change (∑' n : ℕ, (D.card : ℝ≥0∞)⁻¹ * ∑ S ∈ D, ENNReal.ofReal (q n * a n S)) ≤ _
  simp_rw [← he]
  simpa only [C, B, q, b, mul_assoc] using hsum

end SpontaneousStochasticity.Energygood
