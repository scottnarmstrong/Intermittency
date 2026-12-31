module

public import AnomalousScaling.Root.Defs.Shell
public import AnomalousScaling.Prelim.Defs.Weighted
import AnomalousScaling.TwoLevel.ChainB.ShellBounds
import Algsuperdiff.Section5.Support.ShellPerturbation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Algsuperdiff.Section3.Provider.BadEvents.IncrementBridge

/-!
# A finite block of shells, bounded by the shell sizes

For the two displays of AZ section 12, `(e.loc.field)` and `(e.loc.moments)`: the pointwise
bounds `|j_k| ≤ 3^{γk} M_k(S)`, `|∇j_k| ≤ 3^{γk-k} M_k(S)`, `|∇²j_k| ≤ 3^{γk-2k} M_k(S)` on a
bounded set `S`, and the regularity and derivative sizes of a finite sum of shells.
-/

public section

open MeasureTheory Homogenization
open Homogenization.Book.Ch02 (matrixOperatorNorm)
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Frozen.Assumptions.ShellField
open Algsuperdiff.Section3.Provider.BadEvents
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

variable {d : ℕ}

/-- On a bounded set, `M_k(S)` is finite and `3^{γk} M_k(S)` bounds the value, `3^k` times the
gradient and `3^{2k}` times the Hessian of the shell. -/
theorem locEst_shell_bounds (γ : ℝ) (k : ℤ) (j : ShellField d) {S : Set (Vec d)}
    (hS : Bornology.IsBounded S) {x : Vec d} (hx : x ∈ S) :
    matrixOperatorNorm (j x) ≤ (3 : ℝ) ^ (γ * k) * (Root.shellSize γ k S j).toReal ∧
      matrixDerivativeNorm (ShellField.deriv j x) ≤
        (3 : ℝ) ^ (-k) * ((3 : ℝ) ^ (γ * k) * (Root.shellSize γ k S j).toReal) ∧
      matrixSecondDerivativeNorm (ShellField.secondDeriv j x) ≤
        (3 : ℝ) ^ (-(2 * k)) * ((3 : ℝ) ^ (γ * k) * (Root.shellSize γ k S j).toReal) := by
  have hsize : (3 : ℝ) ^ (γ * k) * (Root.shellSize γ k S j).toReal =
      (Root.shellSize 0 k S j).toReal := by
    simp only [Root.shellSize, zero_mul, neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg zero_le_three _)]
    rw [← mul_assoc, ← Real.rpow_add three_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  have hw := TwoLevel.chain_shellWeight_le k j hS hx
  rw [← hsize] at hw
  unfold Root.shellWeight at hw
  have h0 : 0 ≤ matrixOperatorNorm (j x) := (norm_nonneg _).trans
    (Algsuperdiff.Section5.Support.norm_le_matrixOperatorNorm _)
  have h1 : 0 ≤ (3 : ℝ) ^ k * matrixDerivativeNorm (ShellField.deriv j x) :=
    mul_nonneg (zpow_nonneg zero_le_three _) (matrixDerivativeNorm_nonneg _)
  have h2 : 0 ≤ (3 : ℝ) ^ (2 * k) * matrixSecondDerivativeNorm (ShellField.secondDeriv j x) :=
    mul_nonneg (zpow_nonneg zero_le_three _) (matrixSecondDerivativeNorm_nonneg _)
  refine ⟨by linarith only [hw, h1, h2], ?_, ?_⟩
  · rw [zpow_neg, le_inv_mul_iff₀ (zpow_pos three_pos _)]
    linarith only [hw, h0, h2]
  · rw [zpow_neg, le_inv_mul_iff₀ (zpow_pos three_pos _)]
    linarith only [hw, h0, h1]

private theorem locEst_derivativeNorm_sum_le {ι : Type*} (s : Finset ι)
    (D : ι → Vec d →L[ℝ] Mat d) :
    matrixDerivativeNorm (∑ i ∈ s, D i) ≤ ∑ i ∈ s, matrixDerivativeNorm (D i) :=
  Finset.le_sum_of_subadditive _ ((matrixDerivativeNorm_le_sq_mul_norm _).trans_eq
    (by rw [norm_zero, mul_zero])) matrixDerivativeNorm_add_le s D

private theorem locEst_secondDerivativeNorm_sum_le {ι : Type*} (s : Finset ι)
    (H : ι → Vec d →L[ℝ] (Vec d →L[ℝ] Mat d)) :
    matrixSecondDerivativeNorm (∑ i ∈ s, H i) ≤ ∑ i ∈ s, matrixSecondDerivativeNorm (H i) := by
  refine Finset.le_sum_of_subadditive _ ?_ matrixSecondDerivativeNorm_add_le s H
  refine (matrixSecondDerivativeNorm_le_iff _ 0).2 ⟨le_rfl, fun u _ ↦ ?_⟩
  change matrixDerivativeNorm (0 : Vec d →L[ℝ] Mat d) ≤ 0
  exact (matrixDerivativeNorm_le_sq_mul_norm _).trans_eq (by rw [norm_zero, mul_zero])

/-- A finite sum of shells is a skew field of class `W^{2,∞}` on every convex bounded set, and
its derivative norms are at most the sums of those of the shells. -/
theorem locEst_isSkewW2Infty_sum (ω : ℤ → ShellField d) (s : Finset ℤ) {U : Set (Vec d)}
    (hconv : Convex ℝ U) (hb : Bornology.IsBounded U) :
    IsSkewW2Infty U (fun x ↦ ∑ k ∈ s, ω k x) ∧
      ∀ x, Algsuperdiff.Frozen.Section24.matrixDerivativeNorm
            (fderiv ℝ (fun x ↦ ∑ k ∈ s, ω k x) x) ≤
          ∑ k ∈ s, matrixDerivativeNorm (ShellField.deriv (ω k) x) ∧
        Algsuperdiff.Frozen.Section24.matrixSecondDerivativeNorm
            (fderiv ℝ (fderiv ℝ (fun x ↦ ∑ k ∈ s, ω k x)) x) ≤
          ∑ k ∈ s, matrixSecondDerivativeNorm (ShellField.secondDeriv (ω k) x) := by
  have h1 : ∀ x, HasFDerivAt (fun x ↦ ∑ k ∈ s, ω k x)
      (∑ k ∈ s, ShellField.deriv (ω k) x) x :=
    fun x ↦ HasFDerivAt.fun_sum fun k _ ↦ ShellField.hasFDerivAt (ω k) x
  have h2 : ∀ x, HasFDerivAt (fun x ↦ ∑ k ∈ s, ShellField.deriv (ω k) x)
      (∑ k ∈ s, ShellField.secondDeriv (ω k) x) x :=
    fun x ↦ HasFDerivAt.fun_sum fun k _ ↦ ShellField.deriv_hasFDerivAt (ω k) x
  have hD : fderiv ℝ (fun x ↦ ∑ k ∈ s, ω k x) = fun x ↦ ∑ k ∈ s, ShellField.deriv (ω k) x :=
    funext fun x ↦ (h1 x).fderiv
  obtain ⟨B, hB⟩ := (ContDiff.sum (s := s) fun k _ ↦
      (ω k).contDiff_deriv).contDiffOn.exists_lipschitzOnWith one_ne_zero hconv.closure
    hb.isCompact_closure
  refine ⟨⟨fun x _ ↦ ?_, fun x _ ↦ (h1 x).differentiableAt, B, ?_⟩, fun x ↦ ?_⟩
  · funext i j
    change (∑ k ∈ s, ω k x) j i = -(∑ k ∈ s, ω k x) i j
    rw [Matrix.sum_apply, Matrix.sum_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (ω k).skew_entry x j i
  · rw [hD]
    exact hB.mono subset_closure
  · rw [frozen_matrixDerivativeNorm_eq, frozen_matrixSecondDerivativeNorm_eq, hD, (h2 x).fderiv]
    exact ⟨locEst_derivativeNorm_sum_le s _, locEst_secondDerivativeNorm_sum_le s _⟩

end AnomalousScaling.LocalStability
