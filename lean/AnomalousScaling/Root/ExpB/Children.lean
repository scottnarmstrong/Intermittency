module

public import Homogenization.Book.Ch02.MultiscaleEllipticity
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Series
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Representatives
import Algsuperdiff.Section3.Provider.ErrorComparison.ToLambdas
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Inverse ellipticity and triadic subdivision

The children estimate in AZ §7, line 319, on the coefficient family of the parent cube.
-/

public section

open Homogenization
open Homogenization.Book.Ch02 hiding geometricWeight
open Algsuperdiff.Section3.Provider.ErrorComparison (le_finsetSupReal)

namespace AnomalousScaling.Root

/-- The inverse coarse ellipticity of a parent is controlled by the maximum over its children. -/
theorem root_lambda_inv_le_children {d : ℕ} [NeZero d] (Q : TriadicCube d)
    (F : TriadicCoeffFamily d) :
    (lambdaSq Q (1 / 8) (.finite 2) F)⁻¹ ≤
      (1 + (3 : ℝ) ^ d) * finsetSupReal (childCubes Q)
        (fun U ↦ (lambdaSq U (1 / 8) (.finite 2) F)⁻¹) := by
  classical
  let w := Book.Ch02.geometricWeight (1 / 8) 2
  let u := fun (U : TriadicCube d) (n : ℕ) ↦
    maxDescendantSigmaStarInvMatrixNormAtScale U (U.scale - (n : ℤ)) F
  let M := finsetSupReal (childCubes Q) (fun U ↦ (lambdaSq U (1 / 8) (.finite 2) F)⁻¹)
  have hw (n : ℕ) : 0 ≤ w n := by
    rw [show w n = Homogenization.geometricWeight (1 / 8) 2 n from rfl]
    exact Homogenization.geometricWeight_nonneg n (by norm_num)
  have hwd (n : ℕ) : w (n + 1) ≤ w n := by
    have hc : 0 ≤ Book.Ch02.geometricDiscount (1 / 8) 2 := by
      unfold Book.Ch02.geometricDiscount
      rw [sub_nonneg]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    unfold w Book.Ch02.geometricWeight
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) hc
    push_cast
    linarith
  have hu (U : TriadicCube d) (n : ℕ) : 0 ≤ u U n :=
    finsetSupReal_nonneg _ _ fun _ _ ↦ norm_nonneg _
  have hs (U : TriadicCube d) : Summable (fun n ↦ w n * u U n) := by
    simpa only [w, u, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_eq_pow, Real.rpow_one] using
      summable_sigmaStarInv_series_pointwiseCoeffField U F (by norm_num : (0 : ℝ) < 1 / 8)
        (by norm_num : (0 : ℝ) < 2)
  have hinv (U : TriadicCube d) : (lambdaSq U (1 / 8) (.finite 2) F)⁻¹ = ∑' n, w n * u U n := by
    simpa only [w, u, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_eq_pow, Real.rpow_neg_one,
      show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_eq_pow, Real.rpow_one] using
      lambdaSqFinite_rpow_neg_q_div_two_eq_tsum U (1 / 8) 2 F (by norm_num) (by norm_num)
  have hhead (U : TriadicCube d) :
      u U 0 = coarseSigmaStarInvMatrixNorm U F := by
    simp [u, maxDescendantSigmaStarInvMatrixNormAtScale, finsetSupReal]
  have hchildInv (U : TriadicCube d) (hU : U ∈ childCubes Q) :
      (lambdaSq U (1 / 8) (.finite 2) F)⁻¹ ≤ M :=
    le_finsetSupReal _ (fun T ↦ (lambdaSq T (1 / 8) (.finite 2) F)⁻¹) hU
  have htop : w 0 * u Q 0 ≤ M := by
    rw [hhead]
    have hsub := coarseSigmaStarInvMatrixNorm_le_maxDescendantSigmaStarInvMatrixNormAtScale
      Q (show Q.scale - 1 ≤ Q.scale by omega) F
    refine (mul_le_mul_of_nonneg_left hsub (hw 0)).trans ?_
    have hchild : descendantsAtScale Q (Q.scale - 1) = childCubes Q := by
      rw [descendantsAtScale_eq_descendantsAtDepth Q (by omega)]
      simp
    rw [maxDescendantSigmaStarInvMatrixNormAtScale, hchild]
    obtain ⟨U, hU, hUM⟩ := Finset.exists_mem_eq_sup' (childCubes_nonempty Q)
      (fun U ↦ coarseSigmaStarInvMatrixNorm U F)
    have hsup : finsetSupReal (childCubes Q) (fun U ↦ coarseSigmaStarInvMatrixNorm U F) =
        coarseSigmaStarInvMatrixNorm U F := by
      refine le_antisymm (finsetSupReal_le _ (childCubes_nonempty Q) fun T hT ↦ ?_)
        (le_finsetSupReal _ (fun T ↦ coarseSigmaStarInvMatrixNorm T F) hU)
      rw [← hUM]
      exact Finset.le_sup' (fun T ↦ coarseSigmaStarInvMatrixNorm T F) hT
    rw [hsup, ← hhead]
    exact ((hs U).le_tsum 0 fun n _ ↦ mul_nonneg (hw n) (hu U n)).trans
      (hinv U ▸ hchildInv U hU)
  have htail (n : ℕ) : u Q (n + 1) ≤ ∑ U ∈ childCubes Q, u U n := by
    have hdepth (U : TriadicCube d) (k : ℕ) :
        descendantsAtScale U (U.scale - (k : ℤ)) = descendantsAtDepth U k := by
      rw [descendantsAtScale_eq_descendantsAtDepth _ (sub_le_self _ (Int.natCast_nonneg k))]
      simp
    unfold u maxDescendantSigmaStarInvMatrixNormAtScale
    rw [hdepth]
    refine finsetSupReal_le _ (descendantsAtDepth_nonempty Q _) fun T hT ↦ ?_
    rw [Nat.add_comm] at hT
    obtain ⟨U, hU, hTU⟩ := exists_descendant_ancestor_at_depth 1 n hT
    rw [descendantsAtDepth_one] at hU
    rw [← hdepth] at hTU
    exact (le_finsetSupReal _ _ hTU).trans
      (Finset.single_le_sum (f := fun U ↦ u U n) (fun U _ ↦ hu U n) hU)
  have hseries : Summable (fun n ↦ ∑ U ∈ childCubes Q, w n * u U n) :=
    summable_sum fun U _ ↦ hs U
  rw [hinv, (hs Q).tsum_eq_zero_add]
  calc
    _ ≤ M + ∑' n, ∑ U ∈ childCubes Q, w n * u U n := by
      refine add_le_add htop ((hs Q).comp_injective Nat.succ_injective |>.tsum_le_tsum ?_ hseries)
      intro n
      rw [← Finset.mul_sum]
      exact mul_le_mul (hwd n) (htail n) (hu Q (n + 1)) (hw n)
    _ = M + ∑ U ∈ childCubes Q, (lambdaSq U (1 / 8) (.finite 2) F)⁻¹ := by
      rw [Summable.tsum_finsetSum (fun U _ ↦ hs U)]
      simp only [← hinv]
    _ ≤ (1 + (3 : ℝ) ^ d) * M := by
      calc
        _ ≤ M + ∑ _ ∈ childCubes Q, M :=
          add_le_add_right (Finset.sum_le_sum hchildInv) M
        _ = _ := by simp [childCubes_card, add_mul]

end AnomalousScaling.Root
