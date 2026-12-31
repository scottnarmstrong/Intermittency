module

public import SpontaneousStochasticity.Interfaces.Compare
public import SpontaneousStochasticity.Compare.Fields
import SpontaneousStochasticity.Compare.Radius

/-! # Clipping and orientation in the comparison interface -/

public section

namespace SpontaneousStochasticity.Compare

open Algsuperdiff.Frozen.Assumptions Homogenization Homogenization.Book.Ch02 MeasureTheory
open scoped Matrix.Norms.Elementwise

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

/-- Clipping evaluates the bump only at nonnegative arguments. -/
theorem clippedComparisonSkew_eq_clippedUpperBlock (hP : ShellLaw d gamma cstar P)
    (ν : {v : ℝ // 0 < v}) (m h h0 : ℤ) (hd : 2 ≤ d) {φ ψ : ℝ → ℝ}
    (heq : Set.EqOn φ ψ (Set.Ici 0)) :
    Interfaces.Compare.clippedComparisonSkew hd ψ (Blocks.normalizedUpperBlock P hP ν m h h0) =
      clippedUpperBlock P hP ν m h h0 hd φ := by
  funext ω x
  unfold Interfaces.Compare.clippedComparisonSkew Interfaces.Compare.comparisonRadius
    clippedUpperBlock comparisonClip comparisonRadius
  congr 1
  exact (heq (show 0 ≤ _ from div_nonneg (matrixFrobeniusNorm_nonneg _)
    (comparisonRadius_pos_of_dimension hd).le)).symm

/-- The signed form of the forward or adjoint choice on a skew matrix. -/
theorem comparisonOrient_eq_smul (adjoint : Bool) {A : Mat d} (hA : A.transpose = -A) :
    Interfaces.Compare.comparisonOrient adjoint A = (if adjoint then (-1 : ℝ) else 1) • A := by
  cases adjoint <;> simp only [Interfaces.Compare.comparisonOrient, Bool.false_eq_true,
    ↓reduceIte, one_smul, neg_one_smul, hA]

/-- The integer block condition implies the real-valued quarter-width bound. -/
theorem comparisonBlock_quarter {c1 gamma : ℝ} {h0 : ℤ}
    (hb : Interfaces.Compare.IsComparisonBlock gamma c1 h0) :
    (h0 : ℝ) ≤ (Blocks.blockWidth c1 gamma : ℝ) / 4 := by
  have h : (4 : ℝ) * (h0 : ℝ) ≤ (Blocks.blockWidth c1 gamma : ℝ) := by
    exact_mod_cast hb.2.2.2.2.2.2
  linarith

end SpontaneousStochasticity.Compare
