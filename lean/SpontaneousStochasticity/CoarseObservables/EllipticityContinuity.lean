module

public import SpontaneousStochasticity.CoarseObservables.CubeCoefficients
public import SpontaneousStochasticity.CoarseObservables.DepthBounds
import SpontaneousStochasticity.CoarseObservables.DepthContinuity
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties

/-! # L-infinity continuity of the multiscale ellipticity constants -/

public section

namespace SpontaneousStochasticity.CoarseObservables

open Homogenization (Mat TriadicCube toFullBlockMat BlockCoord)
open Homogenization (openCubeSet descendantsAtScale descendantsAtScale_nonempty
  openCubeSet_subset_of_mem_descendantsAtScale)
open Homogenization.Book.Ch02
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
private theorem continuous_cutoff_operatorNorm :
    Continuous (matrixNorm : Mat d → ℝ) := by
  change Continuous (fun A : Mat d => ‖(Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) A‖)
  let T : Mat d →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
  exact T.continuous_of_finiteDimensional.norm

private theorem cutoff_ellipticity_depth_continuous (Q : TriadicCube d)
    (nu : {r : ℝ // 0 < r}) (K : ℝ) (n : ℕ) :
    Continuous (fun k : CutoffSkewBall Q K =>
      maxDescendantBMatrixNormAtScale Q (Q.scale - (n : ℤ)) (cutoffLinfTriadicFamily Q nu K k)) ∧
    Continuous (fun k : CutoffSkewBall Q K =>
      maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (n : ℤ)) (cutoffLinfTriadicFamily Q nu K k)) := by
  let D := descendantsAtScale Q (Q.scale - (n : ℤ))
  have hk : Q.scale - (n : ℤ) ≤ Q.scale := sub_le_self _ (by exact_mod_cast Nat.zero_le n)
  have hD : D.Nonempty := descendantsAtScale_nonempty Q hk
  have hc (R : TriadicCube d) (hR : R ∈ D) :=
    continuous_cutoffLinfTriadicFamily_matrix Q R (openCubeSet_subset_of_mem_descendantsAtScale hk hR) nu K
  constructor
  · apply continuous_cutoff_finsetSupReal D hD
    intro R hR
    apply continuous_cutoff_operatorNorm.comp
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have h := (continuous_apply (Sum.inl i : BlockCoord d)).comp (hc R hR)
    exact (continuous_apply (Sum.inl j : BlockCoord d)).comp h
  · apply continuous_cutoff_finsetSupReal D hD
    intro R hR
    apply continuous_cutoff_operatorNorm.comp
    refine continuous_pi fun i => continuous_pi fun j => ?_
    have h := (continuous_apply (Sum.inr i : BlockCoord d)).comp (hc R hR)
    exact (continuous_apply (Sum.inr j : BlockCoord d)).comp h

/-- Both ellipticity constants are continuous at every admissible scale exponent,
on each bounded ball of skew L-infinity coefficients on the parent. -/
theorem continuous_cutoffLinf_ellipticity (Q : TriadicCube d)
    (nu : {r : ℝ // 0 < r}) (K : ℝ) {s : ℝ} (hs : 0 < s)
    (q : MultiscaleExponent) (hq : q.IsAdmissible) :
    Continuous (fun k : CutoffSkewBall Q K => LambdaSq Q s q (cutoffLinfTriadicFamily Q nu K k)) ∧
    Continuous (fun k : CutoffSkewBall Q K => lambdaSq Q s q (cutoffLinfTriadicFamily Q nu K k)) := by
  let a := cutoffLinfTriadicFamily Q nu K
  let H := fun (n : ℕ) k => maxDescendantBMatrixNormAtScale Q (Q.scale - (n : ℤ)) (a k)
  let G := fun (n : ℕ) k => maxDescendantSigmaStarInvMatrixNormAtScale Q (Q.scale - (n : ℤ)) (a k)
  let Lam := ((d : ℝ) * (d : ℝ) * ((nu : ℝ) + K) ^ 2 + (nu : ℝ) ^ 2) / (nu : ℝ)
  let C := 4 * (d : ℝ) * (nu : ℝ)⁻¹ * Lam ^ 2
  let B := 4 * (d : ℝ) * (nu : ℝ)⁻¹
  have hB : 0 ≤ B := mul_nonneg (by positivity) (inv_nonneg.mpr nu.2.le)
  have hC : 0 ≤ C := mul_nonneg hB (sq_nonneg _)
  have hH (n : ℕ) : Continuous (H n) := (cutoff_ellipticity_depth_continuous Q nu K n).1
  have hG (n : ℕ) : Continuous (G n) := (cutoff_ellipticity_depth_continuous Q nu K n).2
  have hHb (n : ℕ) (k : CutoffSkewBall Q K) : 0 ≤ H n k ∧ H n k ≤ C :=
    (cutoff_ellipticity_depth_bounds Q (a k) n).1
  have hGb (n : ℕ) (k : CutoffSkewBall Q K) : 0 ≤ G n k ∧ G n k ≤ B :=
    (cutoff_ellipticity_depth_bounds Q (a k) n).2
  have h₀ (k : CutoffSkewBall Q K) : 0 < G 0 k := by
    simpa only [G, Nat.cast_zero, sub_zero, maxDescendantSigmaStarInvMatrixNormAtScale_self] using
      coarseSigmaStarInvMatrixNorm_pos Q (a k)
  cases q with
  | finite q =>
    have hq' : 0 < q := lt_of_lt_of_le zero_lt_one hq
    have hr : 0 ≤ q / 2 := div_nonneg hq'.le (by norm_num)
    have hsq := mul_pos hs hq'
    constructor
    · exact (continuous_cutoff_depth_sum s q hsq (q / 2) hr H hH hHb).rpow_const
        (fun _ => Or.inr (by positivity))
    · exact (continuous_cutoff_depth_sum s q hsq (q / 2) hr G hG hGb).rpow_const
        (fun k => Or.inl (cutoff_depth_sum_pos s q hsq (q / 2) hr (fun n => G n k)
          (h₀ k) (fun n => hGb n k)).ne')
  | infinity =>
    let w := fun n : ℕ => Real.rpow 3 (-2 * s * (n : ℝ))
    have hw (n : ℕ) : w n = Real.rpow 3 (-(2 * s) * (n : ℝ)) := by
      dsimp [w]
      congr 1
      ring
    have hHs : Continuous (fun k => ⨆ n, w n * H n k) := by
      simpa only [hw] using continuous_cutoff_depth_sup (2 * s) (by positivity) H hH hC hHb
    have hGs : Continuous (fun k => ⨆ n, w n * G n k) := by
      simpa only [hw] using continuous_cutoff_depth_sup (2 * s) (by positivity) G hG hB hGb
    have hpos (k : CutoffSkewBall Q K) : 0 < ⨆ n, w n * G n k := by
      have hb : BddAbove (Set.range fun n => w n * G n k) := by
        refine ⟨B, ?_⟩
        rintro _ ⟨n, rfl⟩
        have hδ : 0 ≤ w n := Real.rpow_nonneg (by norm_num) _
        have hδ₁ : w n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
          (by have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _; nlinarith only [hs, hn, mul_nonneg hs.le hn])
        exact (mul_le_mul_of_nonneg_left (hGb n k).2 hδ).trans
          ((mul_le_mul_of_nonneg_right hδ₁ hB).trans_eq (one_mul B))
      have ht : w 0 * G 0 k = G 0 k := by simp [w]
      exact (ht ▸ h₀ k).trans_le (le_ciSup hb 0)
    constructor
    · refine hHs.congr ?_
      intro k
      unfold LambdaSq LambdaSqInfinity
      change sSup (Set.range fun n => w n * H n k) = _
      apply congrArg sSup
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_range, eq_comm, H, w, a]
    · refine (hGs.inv₀ (fun k => (hpos k).ne')).congr ?_
      intro k
      unfold lambdaSq lambdaSqInfinity
      change (sSup (Set.range fun n => w n * G n k))⁻¹ = _
      apply congrArg Inv.inv
      apply congrArg sSup
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_range, eq_comm, G, w, a]

end SpontaneousStochasticity.CoarseObservables
