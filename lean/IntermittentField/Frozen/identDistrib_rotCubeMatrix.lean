module

import IntermittentField.Provider.identDistrib_rotCubeMatrix
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.neZero_of_model
public import Mathlib.Probability.IdentDistrib
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.rotCubeMatrix

/-! # `identDistrib_rotCubeMatrix`

Source: *The intermittent field*, `sections/03-block.tex:21-30, sections/01-statements.tex:399-401`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Lemma 6.1(2), first sentence, and Remark 3.13: `(Rᵗ 𝔹^{R,v}_{V,Q} R)_{V,Q}` has the law of
`(𝔹_{V,Q})_{V,Q}`, for every law as in Definition 2.1 (no `γ ≤ 1/256`: Remark 3.13's range, which
contains Lemma 6.1's standing `γ ≤ 1/256`). Remark 3.13 is the marginal at `V = □_m`. -/
theorem identDistrib_rotCubeMatrix (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (R : Mat d)
    (hR : R ∈ Matrix.orthogonalGroup (Fin d) ℝ) (v : Vec d) :
    haveI := neZero_of_model M
    IdentDistrib
      (fun ω (c : CubePair d) ↦ R.transpose * rotCubeMatrix M.nu_pos hR v c ω * R)
      (fun ω (c : CubePair d) ↦ cubeMatrix M.nu_pos c.1.1.2 c.1.1.1 (cube c.1.2.1 c.1.2.2) ω)
      M.P.toMeasure M.P.toMeasure :=
  by exact IntermittentField.Provider.identDistrib_rotCubeMatrix d hd cstar hcstar γ M hM hRot R hR v

end

end IntermittentField
