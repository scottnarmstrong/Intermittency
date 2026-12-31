module

import IntermittentField.Provider.generator_eq_integral_isSlBrownian
public import MatrixChaos.Frozen.Defs.IsSlBrownian
public import IntermittentField.Frozen.Defs.generator

/-! # `generator_eq_integral_isSlBrownian`

Source: *The intermittent field*, `sections/01-statements.tex:98, sections/01-statements.tex:496`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- The characterization of `𝓛` by the source's `G₁` (`01-statements.tex:98`, `01-statements.tex:496`): for a Brownian
motion `G` on `sl(d)` with covariance `Ĉ` and `f ∈ C²`, `D²f(𝐔)[𝐔·G₁, 𝐔·G₁]` is integrable and
`𝓛f(𝐔) = ½ E[D²f(𝐔)[𝐔·G₁, 𝐔·G₁]]`. -/
theorem generator_eq_integral_isSlBrownian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : ℝ≥0 → Ω → Mat d}
    (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) {r : ℕ} (f : (Fin r → Mat d) → ℝ)
    (U : Fin r → Mat d) :
    Integrable (fun ω ↦ fderiv ℝ (fderiv ℝ f) U (fun j ↦ U j * G 1 ω) (fun j ↦ U j * G 1 ω)) P ∧
    generator f U = (1 / 2 : ℝ) * ∫ ω, fderiv ℝ (fderiv ℝ f) U (fun j ↦ U j * G 1 ω)
      (fun j ↦ U j * G 1 ω) ∂P :=
  by exact IntermittentField.Provider.generator_eq_integral_isSlBrownian hG f U

end

end IntermittentField
