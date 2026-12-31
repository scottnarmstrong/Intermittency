module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.structureFunction
public import IntermittentField.Frozen.Defs.structureFn
import AnomalousScaling.Frozen.haar_stationarity

/-! Proof of the theorem `IntermittentField.structureFn_eq_structureFunction` (`sections/01-statements.tex:52`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField.Provider

variable {d : ℕ}

theorem structureFn_eq_structureFunction (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 256) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) (n : ℤ) (e e' : Vec d)
    (he : Book.Ch02.vecNorm e = 1) (he' : Book.Ch02.vecNorm e' = 1) (p : ℝ) (hp : 2 ≤ p)
    (m : ℤ) (hl : n + 2 ≤ m) :
    structureFn M e' p m n hl = structureFunction M n e e' p m :=
  ((haar_stationarity d hd cstar hcstar γ hγ M hM hR n e e' he he').1 p hp m hl).symm

end IntermittentField.Provider
