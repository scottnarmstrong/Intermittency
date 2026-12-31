module

public import LagrangianIntermittency.Frozen.Defs.IsContinuousRep

/-! Proof of the theorem `LagrangianIntermittency.isContinuousRep_unique` (`sections/01-statements.tex:37`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

variable {d : ℕ}

theorem isContinuousRep_unique [NeZero d] {U : Set (Vec d)}
    {hU : IsOpen U ∧ Bornology.IsBounded U ∧ U.Nonempty} {a : CoeffField d}
    {ha : IsUniformlyElliptic U a} {ξ : Vec d} {u v : Vec d → ℝ}
    (hu : IsContinuousRep U hU a ha ξ u) (hv : IsContinuousRep U hU a ha ξ v) : u = v := by
  funext x
  by_cases hx : x ∈ U
  · have hae : u =ᵐ[volume.restrict U] v := hu.2.2.trans hv.2.2.symm
    exact Measure.eqOn_open_of_ae_eq hae hU.1 hu.1.continuousOn hv.1.continuousOn hx
  · rw [hu.2.1 x hx, hv.2.1 x hx]

end LagrangianIntermittency.Provider
