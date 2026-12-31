module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import MatrixChaos.Frozen.Defs.chat

/-! # `generator`

Source: *The intermittent field*, `sections/01-statements.tex:494-497`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `𝓛f(𝐔) = ½ E[D²f(𝐔)[𝐔·G₁, 𝐔·G₁]]` ((4.3), `e.blocks.generator`), with `𝐔·A = (U_j A)_j`,
written through the covariance `E[(G₁)_{ab}(G₁)_{ce}] = Ĉ_{abce}` of `G₁` (Definition 2.5(a)):
`𝓛f(𝐔) = ½ ∑ Ĉ_{abce} D²f(𝐔)[𝐔·E_{ab}, 𝐔·E_{ce}]` (`generator_eq_integral_isSlBrownian`). -/
@[expose] def generator {r : ℕ} (f : (Fin r → Mat d) → ℝ) (U : Fin r → Mat d) : ℝ :=
  (1 / 2 : ℝ) * ∑ a, ∑ b, ∑ c, ∑ e, MatrixChaos.chat d a b c e *
    fderiv ℝ (fderiv ℝ f) U (fun j ↦ U j * Matrix.single a b 1)
      (fun j ↦ U j * Matrix.single c e 1)

end

end IntermittentField
