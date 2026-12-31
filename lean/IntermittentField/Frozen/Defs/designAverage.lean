module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.Design
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.meanFactor

/-! # `designAverage`

Source: *The intermittent field*, `sections/01-statements.tex:491-510`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `⟨f⟩_s = E ∫ f(b_s⁻¹ 𝔹_{□_s,Q_1}, …, b_s⁻¹ 𝔹_{□_s,Q_r}) dπ_{□_{s−2}}(Q⃗)` ((4.5),
`e.blocks.average`): the tuple is `x + Q⃗`, with `x + □_{n_*}` uniform in `𝒞_{n_*}(□_{s−2})`
and `Q⃗ ∼ π` independent of `x`. Defined for `s ≥ n_* + 2` (so every `x + Q_j ⊆ □_{s−2}`) and
bounded continuous `f` (the `f ∈ C⁴_c` and `𝓛f` of Theorem 4.4), so the integrand is bounded and
measurable and the Bochner integral is the expectation. -/
@[expose] def designAverage {r : ℕ} (M : ABKModel d) (D : Design d r) (s : ℤ)
    (_hs : D.ambient + 2 ≤ s) (f : (Fin r → Mat d) →ᵇ ℝ) : ℝ :=
  haveI := neZero_of_model M
  ∫ ω, cellAvg (cellIndex d D.ambient (s - 2)) (fun x ↦
    ∑' T, (D.law T).toReal * f fun j ↦ (meanFactor M s)⁻¹ •
      cubeMatrix M.nu_pos s 0
        (cube (latticePt D.ambient (x : Fin d → ℤ) + latticePt (D.slot j) (T j : Fin d → ℤ))
          (D.slot j)) ω) ∂M.P.toMeasure

end

end IntermittentField
