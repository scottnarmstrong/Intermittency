module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import QuenchedIntermittency.Frozen.Defs.IsBoundedShell

/-! # `IsDivFormShell`

Source: *Quenched intermittency*, `sections/01-statements.tex:398-401,405`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal
open scoped BigOperators

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Definition 3.21(a) for one shell field (`01-statements.tex:401`): `𝐣` satisfies the bound
`|𝐣| + |∇𝐣| + |∇²𝐣| ≤ M` on `ℝ^d`, and `𝐣_{ab} = ∑_c ∂_c 𝐓_{abc}` in `𝒟′(ℝ^d)` for some
`𝐓 ∈ L^∞(ℝ^d; ℝ^{d×d×d})` with `‖𝐓‖_{L^∞} ≤ M`, the array carrying the Euclidean norm of its components
(`01-statements.tex:405`). The distributional identity is tested against `C^∞_c` functions. -/
@[expose] def IsDivFormShell (j : ShellField d) (M : ℝ) : Prop :=
  IsBoundedShell j M ∧ ∃ T : Vec d → Fin d → Fin d → Fin d → ℝ,
    AEStronglyMeasurable T volume ∧
    eLpNorm (fun x ↦ Real.sqrt (∑ a, ∑ b, ∑ c, T x a b c ^ 2)) ⊤ volume ≤ ENNReal.ofReal M ∧
    ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ a b : Fin d,
      ∫ x, j.val.1 x a b * φ x = -∑ c, ∫ x, T x a b c * fderiv ℝ φ x (Pi.single c 1)

end

end QuenchedIntermittency
