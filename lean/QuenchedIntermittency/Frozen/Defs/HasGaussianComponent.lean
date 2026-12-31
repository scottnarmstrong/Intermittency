module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import QuenchedIntermittency.Frozen.Defs.IsCentredGaussianProcess

/-! # `HasGaussianComponent`

Source: *Quenched intermittency*, `sections/01-statements.tex:231`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- The law `M.P` has a Gaussian component of strength `c_G` (`01-statements.tex:231`): on some probability space
there are random shell sequences `j`, `g`, `r` with `j` of law `M.P`, `𝐣_k = 𝐠_k + 𝐫_k` for every `k` (value fields;
the derivatives follow), `(𝐠_k)` and `(𝐫_k)` independent (the product space), `(𝐠_k)` centred Gaussian (jointly
Gaussian point values of mean zero), and the law of `(𝐠_k)` satisfying AZ Assumptions 1.1 and 1.2 with `γ` and `c_G`
in place of `c*` (`IsShellModel`, `IsRotationInvariant` of a model with that law). -/
@[expose] def HasGaussianComponent (M : ABKModel d) (γ cG : ℝ) : Prop :=
  ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
    (j g r : Ω' → ℤ → ShellField d),
    Measurable j ∧ Measurable g ∧ Measurable r ∧ P'.map j = M.P.toMeasure ∧
    (∀ ω' k x, (j ω' k).val.1 x = (g ω' k).val.1 x + (r ω' k).val.1 x) ∧
    IndepFun g r P' ∧
    IsCentredGaussianProcess
      (fun (t : ℤ × Vec d × Fin d × Fin d) (ω' : Ω') ↦ (g ω' t.1).val.1 t.2.1 t.2.2.1 t.2.2.2) P' ∧
    ∃ Mg : ABKModel d, Mg.P.toMeasure = P'.map g ∧ IsShellModel Mg γ cG ∧ IsRotationInvariant Mg

end

end QuenchedIntermittency
