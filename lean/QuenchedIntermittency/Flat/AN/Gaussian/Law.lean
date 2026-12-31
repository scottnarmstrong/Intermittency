module

public import QuenchedIntermittency.Frozen.Defs.topShellSum
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import SpontaneousStochasticity.Frozen.Defs.ShellSequence
public import QuenchedIntermittency.Flat.Banach.Measurable
import AnomalousScaling.Exports.ShellPolish

/-! # The shells of the model `M.P`

The marginal law of the shell `ω k` is that of `triadicScale γ k (ω 0)` (`ShellLawPrefix.marginal_scaling`),
the shells are independent, and `𝐊_L = Σ_{n<L} 𝐣_{-n}|_{D̄}` (`topShellSum`) is the sum over `Fin L`.
Source: *Quenched intermittency*, `sections/01-statements.tex:169-174`, `07-flat.tex:98`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Algsuperdiff.Frozen.Assumptions
  Algsuperdiff.Section3

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The marginal law of the shell `ω k` is the image of that of `ω 0` by the triadic scaling. -/
theorem qianG_marginal_law (M : ABKModel d) (k : ℤ) :
    M.P.toMeasure.map (fun ω ↦ ω k) =
      (M.P.toMeasure.map fun ω ↦ ω 0).map (ShellField.triadicScale M.gamma k) :=
  congrArg ProbabilityMeasure.toMeasure (M.shellPrefix.marginal_scaling k)

/-- The restricted shells `restrictShell (ω (-n))`, `n < L`, are independent. -/
theorem qianG_iIndepFun_shells (M : ABKModel d) (L : ℕ) :
    iIndepFun (fun (n : Fin L) (ω : ℤ → ShellField d) ↦ restrictShell (ω (-((n : ℕ) : ℤ))))
      M.P.toMeasure :=
  (M.shellPrefix.independent.precomp (g := fun n : Fin L ↦ -((n : ℕ) : ℤ))
    (fun a b h ↦ Fin.ext (by simpa using h))).comp (fun _ ↦ restrictShell)
    fun _ ↦ qibanach_measurable_restrictShell

/-- `𝐊_L` is the sum over `Fin L` of the restricted shells. -/
theorem qianG_topShellSum_eq (L : ℕ) (ω : ℤ → ShellField d) :
    topShellSum L ω = ∑ n : Fin L, restrictShell (ω (-((n : ℕ) : ℤ))) :=
  Finset.sum_range _

end QuenchedIntermittency
