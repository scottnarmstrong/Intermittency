module

public import AnomalousScaling.Frozen.Defs.structureFunction
public import AnomalousScaling.Frozen.Defs.blockLength

/-! # `AlmostMonotone` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- The condition `𝓗_K(b)` for the residue `r ∈ {0, …, h-1}`, with scales
`m_a = L₀ + r + ah`, `L₀ = n + 2`. -/
def AlmostMonotone (M : ABKModel d) (n : ℤ) (e e' : Vec d) (p κ : ℝ)
    (r : Fin (blockLength κ M.gamma).toNat) (K : ℝ) (b : ℕ) : Prop :=
  ∀ a a' : ℕ, a ≤ a' → a' ≤ b →
    0 < structureFunction M n e e' p (n + 2 + r + a * blockLength κ M.gamma) ∧
    structureFunction M n e e' p (n + 2 + r + a * blockLength κ M.gamma) < ⊤ ∧
    structureFunction M n e e' p (n + 2 + r + a * blockLength κ M.gamma) ≤
      ENNReal.ofReal K * structureFunction M n e e' p (n + 2 + r + a' * blockLength κ M.gamma) ∧
    structureFunction M n e e' p (n + 2) ≤
      ENNReal.ofReal K * structureFunction M n e e' p (n + 2 + r + a' * blockLength κ M.gamma)

end

end AnomalousScaling
