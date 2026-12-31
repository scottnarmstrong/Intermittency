module

public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Frozen.neZero_of_model
public import IntermittentField.Frozen.Defs.gradMatrix
public import Mathlib.MeasureTheory.VectorMeasure.Integral

/-! # `IsEnergyMeasure`

Source: *The intermittent field*, `sections/01-statements.tex:191-204, sections/01-statements.tex:208`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `μ` is the energy measure `M_{γ,m}` of the law `M.P` at the outer scale `m` (Theorem 3.1(d),
(e.A.measure), first convergence; Definition 3.2 for general `m`): a random `Mat d`-valued measure
on `□̄_m` such that, for every `f ∈ C(□̄_m)` and `p < ∞`,
`(ν/σ̄_m(ν)) ∫ f (J^ν_m)ᵗ J^ν_m dx → ∫ f dμ` in `L^p(ℙ)` as `ν ↓ 0`. The left side is written
entrywise over `□_m` (`∂□_m` is Lebesgue-null); `σ̄_m(ν)` is AZ's `sigmaBar` of the model at `ν`. -/
@[expose] def IsEnergyMeasure (M : ABKModel d) (m : ℤ)
    (μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)) : Prop :=
  haveI := neZero_of_model M
  (∀ ω E, MeasurableSet E → μ ω E = μ ω (E ∩ closure (cube 0 m))) ∧
  (∀ E, MeasurableSet E → Measurable fun ω ↦ μ ω E) ∧
  ∀ f : Vec d → ℝ, ContinuousOn f (closure (cube 0 m)) → ∀ p : ℝ, 0 < p →
    Tendsto (fun ν : {v : ℝ // 0 < v} ↦ ∫⁻ ω, ENNReal.ofReal (Book.Ch02.matrixOperatorNorm
      ((ν.1 / sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) • (Matrix.of fun a b ↦
          ∫ x in cube 0 m, f x * ((gradMatrix ν.2 m ω x).transpose * gradMatrix ν.2 m ω x) a b) -
        ∫ᵛ x, f x ∂• μ ω) ^ p) ∂M.P.toMeasure)
      (comap Subtype.val (𝓝[>] 0)) (𝓝 0)

end

end IntermittentField
