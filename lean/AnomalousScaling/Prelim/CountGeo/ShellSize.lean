module

public import Algsuperdiff.Assumptions.ShellField.J2Observable
public import AnomalousScaling.Frozen.Defs.cube
import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm

/-!
# The size of a shell on a set

`M_k(V) = 3^{-γk} sup_V (|j_k| + 3^k |∇j_k| + 3^{2k} |∇²j_k|)` for the shell `j = j_k` (AZ
`sections/05-preliminaries.tex:251`, `sections/07-root.tex:25`), with the norms of Assumption
`a.shells` (iii), and the bounds on `j` that `M_k(V) ≤ ζ` gives. The variable `ζ_{l,k}` of the count
is `countShellSup γ k (U_l(x)) (ω k)`.
-/

public section

open Homogenization
open Algsuperdiff.Frozen.Assumptions
open Homogenization.Book.Ch02 (matrixOperatorNorm matrixOperatorNorm_nonneg)
open scoped ENNReal

namespace AnomalousScaling

variable {d : ℕ}

/-- The normalized size `3^{-γk}(|j(y)| + 3^k |∇j(y)| + 3^{2k} |∇²j(y)|)` of the shell `j` at `y`. -/
@[expose] noncomputable def countShellSize (γ : ℝ) (k : ℤ) (j : ShellField d) (y : Vec d) : ℝ :=
  (3 : ℝ) ^ (-(γ * k)) *
    (matrixOperatorNorm (j y) +
      (3 : ℝ) ^ k * ShellField.matrixDerivativeNorm (ShellField.deriv j y) +
      (3 : ℝ) ^ (2 * k) * ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j y))

/-- `M_k(V)`: the supremum over `V` of the normalized size of the shell `j`, in `[0,∞]`. -/
@[expose] noncomputable def countShellSup (γ : ℝ) (k : ℤ) (V : Set (Vec d)) (j : ShellField d) :
    ℝ≥0∞ :=
  ⨆ y ∈ V, ENNReal.ofReal (countShellSize γ k j y)

theorem countShellSup_mono {γ : ℝ} {k : ℤ} {V W : Set (Vec d)} (h : V ⊆ W) (j : ShellField d) :
    countShellSup γ k V j ≤ countShellSup γ k W j :=
  biSup_mono h

/-- The pointwise bounds on `j`, `3^k ∇j`, `3^{2k} ∇²j` on `V` from `M_k(V) ≤ ζ`. -/
theorem countShellSup_bounds {γ ζ : ℝ} {k : ℤ} {V : Set (Vec d)} {j : ShellField d} (hζ : 0 ≤ ζ)
    (h : countShellSup γ k V j ≤ ENNReal.ofReal ζ) {z : Vec d} (hz : z ∈ V) :
    matrixOperatorNorm (j z) ≤ (3 : ℝ) ^ (γ * k) * ζ ∧
    ShellField.matrixDerivativeNorm (ShellField.deriv j z) ≤ (3 : ℝ) ^ (γ * k - k) * ζ ∧
    ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j z) ≤
      (3 : ℝ) ^ (γ * k - 2 * k) * ζ := by
  have h0 := matrixOperatorNorm_nonneg (j z)
  have h1 := ShellField.matrixDerivativeNorm_nonneg (ShellField.deriv j z)
  have h2 := ShellField.matrixSecondDerivativeNorm_nonneg (ShellField.secondDeriv j z)
  have h3 : (0 : ℝ) < (3 : ℝ) ^ k := zpow_pos three_pos _
  have h4 : (0 : ℝ) < (3 : ℝ) ^ (2 * k) := zpow_pos three_pos _
  set A := matrixOperatorNorm (j z) + (3 : ℝ) ^ k * ShellField.matrixDerivativeNorm (ShellField.deriv j z) +
    (3 : ℝ) ^ (2 * k) * ShellField.matrixSecondDerivativeNorm (ShellField.secondDeriv j z) with hA
  have hle : (3 : ℝ) ^ (-(γ * k)) * A ≤ ζ :=
    (ENNReal.ofReal_le_ofReal_iff hζ).1 ((le_iSup₂ (f := fun y (_ : y ∈ V) ↦
      ENNReal.ofReal (countShellSize γ k j y)) z hz).trans h)
  have hAle : A ≤ (3 : ℝ) ^ (γ * k) * ζ := by
    rw [Real.rpow_neg (by norm_num), inv_mul_le_iff₀ (Real.rpow_pos_of_pos three_pos _)] at hle
    exact hle
  have hD1 := mul_nonneg h3.le h1
  have hD2 := mul_nonneg h4.le h2
  refine ⟨by linarith only [hAle, hA, hD1, hD2], ?_, ?_⟩
  · rw [Real.rpow_sub three_pos, Real.rpow_intCast, div_mul_eq_mul_div, le_div_iff₀ h3, mul_comm]
    linarith only [hAle, hA, h0, hD2]
  · have h5 : (3 : ℝ) ^ (2 * (k : ℝ)) = (3 : ℝ) ^ (2 * k) := by
      rw [← Real.rpow_intCast, Int.cast_mul, Int.cast_ofNat]
    rw [Real.rpow_sub three_pos, h5, div_mul_eq_mul_div, le_div_iff₀ h4, mul_comm]
    linarith only [hAle, hA, h0, hD1]

end AnomalousScaling
