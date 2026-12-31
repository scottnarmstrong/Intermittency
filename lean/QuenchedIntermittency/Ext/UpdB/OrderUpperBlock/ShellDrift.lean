module

public import AnomalousScaling.TwoLevel.Defs.Skew
public import AnomalousScaling.Prelim.CountGeo.Variables
import AnomalousScaling.LocalStability.Est.Shell
import AnomalousScaling.LocalStability.Far.Drift
import AnomalousScaling.LocalStability.Pairings.Regularity
import AnomalousScaling.Exports.ABKCellP3
import AnomalousScaling.Frozen.cube_isDomain
import AnomalousScaling.Prelim.Compare.FaceGeometry

/-! # The drift of a finite block of shells

For Step 5d of Section 11 (`sections/12-order.tex:201–204`): the size and the variation of
`∇·∑_k j_k` on a cube, from the sums of the first and second derivative norms of the shells.
-/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions
open Algsuperdiff.Section24.Sensitivity.Provider.DhBound.Lipschitz
open AnomalousScaling AnomalousScaling.LocalStability AnomalousScaling.TwoLevel
open DivergenceFormProcess.Decay
open scoped Matrix.Norms.Elementwise

namespace QuenchedIntermittency.OrderBlock

variable {d : ℕ}

/-- The dimensional factor between the derivative norms and the drift. -/
@[expose] noncomputable def driftFactor (d : ℕ) : ℝ := 1 + Real.sqrt d * d + (d : ℝ) ^ 3

theorem one_le_driftFactor (d : ℕ) : 1 ≤ driftFactor d := by
  have h : 0 ≤ Real.sqrt d * d + (d : ℝ) ^ 3 := by positivity
  rw [driftFactor]
  linarith only [h]

/-- The drift of `∑_{k ∈ I} j_k` on `x + □_l` is at most `C(d) b`, and its variation is at most
`C(d) c |y - z|`, if `b` and `c` bound the sums of the derivative norms there. -/
theorem shellSum_drift_le (ω : ℤ → ShellField d) (I : Finset ℤ) (x : Vec d) (l : ℤ) {b c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : ∀ y ∈ cube x l, ∑ k ∈ I, ShellField.matrixDerivativeNorm (ShellField.deriv (ω k) y) ≤ b)
    (h₂ : ∀ y ∈ cube x l,
      ∑ k ∈ I, ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) y) ≤ c) :
    (∀ y ∈ cube x l, vecNorm (skewFieldDiv (fun p ↦ ∑ k ∈ I, ω k p) y) ≤ driftFactor d * b) ∧
      ∀ y ∈ cube x l, ∀ z ∈ cube x l,
        vecNorm (skewFieldDiv (fun p ↦ ∑ k ∈ I, ω k p) y -
          skewFieldDiv (fun p ↦ ∑ k ∈ I, ω k p) z) ≤ driftFactor d * c * vecNorm (y - z) := by
  have hF : ContDiff ℝ 2 fun p ↦ ∑ k ∈ I, ω k p := ContDiff.sum fun k _ ↦ (ω k).contDiff_two
  have hconv := (compare_cube_domain x l).1.2.2
  have hder := (locEst_isSkewW2Infty_sum ω I hconv (cube_isDomain x l).2.1).2
  have hs := Real.sqrt_nonneg (d : ℝ)
  have hd₀ : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  constructor
  · intro y hy
    have hcomp (j : Fin d) : ‖skewFieldDiv (fun p ↦ ∑ k ∈ I, ω k p) y j‖ ≤ d * b := by
      have hi (i : Fin d) :
          ‖fderiv ℝ (fun p ↦ (∑ k ∈ I, ω k p) i j) y (basisVec i)‖ ≤ b := by
        have he := ((Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp y
          (hF.differentiable two_ne_zero y).hasFDerivAt).fderiv
        refine (le_of_eq (congrArg (fun L : Vec d →L[ℝ] ℝ ↦ ‖L (basisVec i)‖) he)).trans ?_
        exact ((abs_entry_apply_le_matrixDerivativeNorm _ i i j).trans (hder y).1).trans (h₁ y hy)
      refine (norm_sum_le_of_le _ fun i _ ↦ hi i).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (Algsuperdiff.Section5.Support.vecNorm_le_sqrt_dim_mul_norm _).trans ?_
    refine (mul_le_mul_of_nonneg_left
      ((pi_norm_le_iff_of_nonneg (mul_nonneg hd₀ hb)).2 hcomp) hs).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hb
    have h : 0 ≤ (d : ℝ) ^ 3 := by positivity
    rw [driftFactor]
    linarith only [h]
  · intro y hy z hz
    refine (far_drift_lipschitz hF hconv hc (fun p hp ↦ (hder p).2.trans (h₂ p hp)) hy hz).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hc) (vecNorm_nonneg _)
    rw [driftFactor]
    linarith only [mul_nonneg hs hd₀]

end QuenchedIntermittency.OrderBlock
