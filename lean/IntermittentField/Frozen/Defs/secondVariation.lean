module

public import IntermittentField.Frozen.Defs.gradMatrix
public import IntermittentField.Frozen.Defs.flipShells

/-! # `secondVariation`

Source: *The intermittent field*, `sections/01-statements.tex:411-418`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `δB = ¼ ∑_{s₀,s₁} s₀ s₁ B_{s₀s₁}`, `B(x) = J_m(3^m x)` (`01-statements.tex:418`). -/
@[expose] def secondVariation [NeZero d] {ν : ℝ} (hν : 0 < ν) (m : ℤ) (k₀ k₁ : ℕ)
    (ω : ℤ → ShellField d) (x : Vec d) : Mat d :=
  (1 / 4 : ℝ) • (gradMatrix hν m (flipShells m k₀ k₁ false false ω) ((3 : ℝ) ^ m • x) -
    gradMatrix hν m (flipShells m k₀ k₁ false true ω) ((3 : ℝ) ^ m • x) -
    gradMatrix hν m (flipShells m k₀ k₁ true false ω) ((3 : ℝ) ^ m • x) +
    gradMatrix hν m (flipShells m k₀ k₁ true true ω) ((3 : ℝ) ^ m • x))

end

end IntermittentField
