module

public import Homogenization.Book.Ch02.HomogenizationError
public import Homogenization.Besov.Basic
public import Homogenization.Deterministic.MultiscaleQuantities
import Algsuperdiff.Section3.Provider.Homogenization.ObservationScaleFiniteCoverDepth
import Algsuperdiff.Section24.Sensitivity.Provider.HomogBridge.Bridge
import Algsuperdiff.Section4.Provider.ExcessDecay.OffGridStabilityCap
import Homogenization.Book.Ch02.Theorems.HomogenizationError.Finite
import Homogenization.Deterministic.MultiscaleQuantitiesBasic.Foundation.Geometric
import Mathlib.Tactic.Linarith

/-! # The weighted lower depths of the omission defect -/

public section

namespace SpontaneousStochasticity.Omit

open Homogenization
open Homogenization.Book.Ch02 hiding geometricWeight
open Algsuperdiff.Section3.Provider.Homogenization.ObservationScaleFiniteCoverInternal
  (normalizedBlockResponseMax_le_descendantsAverage)
open Algsuperdiff.Section24.Sensitivity.Provider.HomogBridge
  (summable_geometricWeight_mul_descendantsAverage_normalizedBlockResponseMax)
open scoped BigOperators

private theorem omission_weight_mul (s : ℝ) (N k : ℕ) :
    geometricWeight s 2 (k + N) =
      (3 : ℝ) ^ (-s * 2 * (N : ℝ)) * geometricWeight s 2 k := by
  let c := Homogenization.geometricDiscount s 2
  change c * (3 : ℝ) ^ (-s * 2 * ((k + N : ℕ) : ℝ)) =
    (3 : ℝ) ^ (-s * 2 * (N : ℝ)) * (c * (3 : ℝ) ^ (-s * 2 * (k : ℝ)))
  rw [Nat.cast_add, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
  ring

private theorem omission_tsum_descendantsAverage {d : ℕ} (Q : Homogenization.TriadicCube d)
    (N : ℕ) (f : Homogenization.TriadicCube d → ℕ → ℝ)
    (hf : ∀ R ∈ descendantsAtDepth Q N, Summable (f R)) :
    (∑' k, descendantsAverage Q N (fun R => f R k)) =
      descendantsAverage Q N (fun R => ∑' k, f R k) := by
  unfold descendantsAverage
  rw [tsum_mul_left, Summable.tsum_finsetSum hf]

private theorem omission_descendantsAverage_response_mono {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) (a : TriadicCoeffFamily d) (A : Mat d)
    {j k : ℕ} (hjk : j ≤ k) :
    descendantsAverage Q j (fun R => normalizedBlockResponseMax R a A) ≤
      descendantsAverage Q k (fun R => normalizedBlockResponseMax R a A) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [descendantsAverage_add_eq_descendantsAverage_descendantsAverage]
  exact descendantsAverage_le_descendantsAverage Q j (fun R _ =>
    normalizedBlockResponseMax_le_descendantsAverage R l a A)

private theorem omission_cutoff_depth_tail {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) (a : TriadicCoeffFamily d) (A : Mat d) (M : ℕ) :
    (∑' k, geometricWeight (1 / 4) 2 (k + M) *
      descendantsAverage Q (k + M) (fun R => normalizedBlockResponseMax R a A)) ≤
      (3 : ℝ) ^ (-(M : ℝ) / 2) * descendantsAverage Q M (fun W =>
        HomogenizationErrorOnCube W (1 / 4) .infinity (.finite 2) a A ^ 2) := by
  let s : ℝ := 1 / 4
  have hs : 0 < s := by norm_num [s]
  let g (W : Homogenization.TriadicCube d) (k : ℕ) :=
    geometricWeight s 2 k *
      maxDescendantNormalizedBlockResponseAtScale W (W.scale - (k : ℤ)) a A
  let f (k : ℕ) := geometricWeight s 2 k *
    descendantsAverage Q (M + k) (fun R => normalizedBlockResponseMax R a A)
  have hg (W : Homogenization.TriadicCube d) : Summable (g W) := by
    simpa only [g, geometricWeight_eq_old] using
      summable_geometricWeight_two_mul_maxDescendantNormalizedBlockResponseAtScale W a A hs
  have hsum : Summable (fun k => descendantsAverage Q M (fun W => g W k)) := by
    unfold descendantsAverage
    exact (summable_sum (s := descendantsAtDepth Q M) (fun W _ => hg W)).mul_left _
  have hW (W : Homogenization.TriadicCube d) (k : ℕ) :
      descendantsAverage W k (fun R => normalizedBlockResponseMax R a A) ≤
        maxDescendantNormalizedBlockResponseAtScale W (W.scale - (k : ℤ)) a A := by
    refine (descendantsAverage_le_descendantsAverage W k (fun R hR => ?_)).trans_eq
      (descendantsAverage_const _ _ _)
    exact normalizedBlockResponseMax_le_maxDescendantNormalizedBlockResponseAtScale a A
      (mem_descendantsAtScale_of_mem_descendantsAtDepth hR)
  have hle (k : ℕ) : f k ≤ descendantsAverage Q M (fun W => g W k) := by
    dsimp only [f]
    rw [descendantsAverage_add_eq_descendantsAverage_descendantsAverage, ← descendantsAverage_mul_left]
    exact descendantsAverage_le_descendantsAverage Q M (fun W _ =>
      mul_le_mul_of_nonneg_left (hW W k)
        (geometricWeight_nonneg k (by positivity)))
  have hf : Summable f := hsum.of_nonneg_of_le
    (fun k => mul_nonneg (geometricWeight_nonneg k (by positivity))
      (descendantsAverage_nonneg _ _ _ fun R _ => normalizedBlockResponseMax_nonneg R a A)) hle
  have hE (W : Homogenization.TriadicCube d) :
      (∑' k, g W k) = HomogenizationErrorOnCube W s .infinity (.finite 2) a A ^ 2 := by
    rw [homogenizationErrorOnCube_infinity_two_sq_eq_tsum W hs a A]
    simp only [g, geometricWeight_eq_old]
  have htail :
      (∑' k, geometricWeight s 2 (k + M) *
        descendantsAverage Q (k + M) (fun R => normalizedBlockResponseMax R a A)) =
          (3 : ℝ) ^ (-(M : ℝ) / 2) * ∑' k, f k := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [omission_weight_mul, add_comm k M, show -s * 2 * (M : ℝ) = -(M : ℝ) / 2 by
      dsimp [s]; ring, mul_assoc]
  rw [htail]
  refine mul_le_mul_of_nonneg_left ((hf.tsum_le_tsum hle hsum).trans_eq ?_)
    (Real.rpow_nonneg (by norm_num) _)
  rw [omission_tsum_descendantsAverage Q M g (fun W _ => hg W)]
  simp_rw [hE]
  rfl

/-- The lower-depth sum from `sections/05-contraction.tex:226`.
The cut at depth `N` selects the lower scales. Depth `M` is the cutoff
scale. The levels through the cutoff use subadditivity, and deeper levels
use the weighted error on each cutoff tile. -/
theorem omission_lower_depths_bound {d : ℕ} [NeZero d]
    (Q : Homogenization.TriadicCube d) (a : TriadicCoeffFamily d) (A : Mat d)
    {N M : ℕ} (hNM : N ≤ M) :
    (∑' k, geometricWeight (1 / 4) 2 (k + N) *
      descendantsAverage Q (k + N) (fun R => normalizedBlockResponseMax R a A)) ≤
      2 * (3 : ℝ) ^ (-(N : ℝ) / 2) * descendantsAverage Q M (fun W =>
        HomogenizationErrorOnCube W (1 / 4) .infinity (.finite 2) a A ^ 2) := by
  let s : ℝ := 1 / 4
  have hs : 0 < s := by norm_num [s]
  let T := descendantsAverage Q M (fun W =>
    HomogenizationErrorOnCube W s .infinity (.finite 2) a A ^ 2)
  have hT : 0 ≤ T := descendantsAverage_nonneg _ _ _ fun _ _ => sq_nonneg _
  let f (k : ℕ) := geometricWeight s 2 (k + N) *
    descendantsAverage Q (k + N) (fun R => normalizedBlockResponseMax R a A)
  have hf : Summable f := by
    have h := summable_geometricWeight_mul_descendantsAverage_normalizedBlockResponseMax Q a A hs
    rw [← summable_nat_add_iff N] at h
    simpa only [f, geometricWeight_eq_old] using h
  have hPrefix (k : ℕ) (hk : k ∈ Finset.range (M - N)) :
      f k ≤ (3 : ℝ) ^ (-(N : ℝ) / 2) * (geometricWeight s 2 k * T) := by
    have hdepth : k + N ≤ M := by have := Finset.mem_range.mp hk; omega
    dsimp only [f]
    rw [omission_weight_mul, show -s * 2 * (N : ℝ) = -(N : ℝ) / 2 by dsimp [s]; ring, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((omission_descendantsAverage_response_mono Q a A hdepth).trans ?_)
      (geometricWeight_nonneg k (by positivity))) (Real.rpow_nonneg (by norm_num) _)
    exact descendantsAverage_le_descendantsAverage Q M (fun W _ =>
      Algsuperdiff.Section4.Provider.ExcessDecay.normalizedBlockResponseMax_le_homogenizationErrorOnCube_sq
        W a A hs)
  have hFin : ∑ k ∈ Finset.range (M - N), f k ≤ (3 : ℝ) ^ (-(N : ℝ) / 2) * T := by
    refine (Finset.sum_le_sum hPrefix).trans ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hT ?_) (Real.rpow_nonneg (by norm_num) _)
    have h := (summable_geometricWeight (s := s) (q := 2) (by positivity)).sum_le_tsum
      (Finset.range (M - N)) (fun k _ => geometricWeight_nonneg k (by positivity))
    rwa [tsum_geometricWeight_eq_one (by positivity)] at h
  have htail : (∑' k, f (k + (M - N))) ≤ (3 : ℝ) ^ (-(N : ℝ) / 2) * T := by
    have he (k : ℕ) : k + (M - N) + N = k + M := by omega
    simp only [f, he]
    refine (omission_cutoff_depth_tail Q a A M).trans
      (mul_le_mul_of_nonneg_right ?_ hT)
    have hNM' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hNM
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hNM'])
  change (∑' k, f k) ≤ _
  rw [← hf.sum_add_tsum_nat_add (M - N)]
  linarith only [hFin, htail]

end SpontaneousStochasticity.Omit
