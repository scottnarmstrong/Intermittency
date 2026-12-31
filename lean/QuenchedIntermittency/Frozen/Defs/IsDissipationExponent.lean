module

public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.dissipationMoment
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # `IsDissipationExponent`

Source: *Quenched intermittency*, `sections/01-statements.tex:87-91`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- `x = μ_q` (e.inviscid.xi, `01-statements.tex:89`): for every energy measure `M_γ` of the law (`m = 0`, *The
intermittent field*'s `IsEnergyMeasure M 0`), `N⁻¹ log₃ 𝒟_q(N) → x` (in `EReal`; `N = k + 2`). -/
@[expose] def IsDissipationExponent (M : ABKModel d) (q x : ℝ) : Prop :=
  ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
    Tendsto (fun k : ℕ ↦ ENNReal.log (dissipationMoment M μ q ((k : ℤ) + 2) (by omega)) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop (𝓝 (x : EReal))

end

end QuenchedIntermittency
