module

import IntermittentField.Provider.structureFn_eq_structureFunction
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.structureFunction
public import IntermittentField.Frozen.Defs.structureFn

/-! # `structureFn_eq_structureFunction`

Source: *The intermittent field*, `sections/01-statements.tex:52`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Bridge (`01-statements.tex:52`, AZ Lemma 3.4): `𝒮_p(m;n)` is AZ's structure function. Difference
from the paper: `01-statements.tex:52` says "for every law"; this is the range `γ ≤ 1/256` of the
cited AZ Lemma 3.4 (AZ Definition 3.1), which is the range of every AZ theorem the bridge serves. -/
theorem structureFn_eq_structureFunction (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 256) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hR : IsRotationInvariant M) (n : ℤ) (e e' : Vec d)
    (he : Book.Ch02.vecNorm e = 1) (he' : Book.Ch02.vecNorm e' = 1) (p : ℝ) (hp : 2 ≤ p)
    (m : ℤ) (hl : n + 2 ≤ m) :
    structureFn M e' p m n hl = structureFunction M n e e' p m :=
  by exact IntermittentField.Provider.structureFn_eq_structureFunction d hd cstar hcstar γ hγ M hM hR n e e' he he' p hp m hl

end

end IntermittentField
