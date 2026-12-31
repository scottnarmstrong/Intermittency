module

import IntermittentField.Provider.vecDot_energyTensor
public import IntermittentField.Frozen.Defs.energyTensor

/-! # `vecDot_energyTensor`

Source: *The intermittent field*, `sections/01-statements.tex:46`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Bridge (`01-statements.tex:46`): `e·𝕐_Q e = σ̄_m⁻¹ ⨍_Q ν |∇u_m[e]|²` for a cube `Q ⊆ □_m`. -/
theorem vecDot_energyTensor (M : ABKModel d) (m : ℤ) (q : Vec d) (k : ℤ)
    (hQ : cube q k ⊆ cube 0 m) (ω : ℤ → ShellField d) (e : Vec d) :
    haveI := neZero_of_model M
    vecDot e (matVecMul (energyTensor M m (cube q k) ω) e) =
      (sigmaBar M m)⁻¹ * volumeAverage (cube q k) fun x ↦
        M.nu * vecNormSq (solutionGrad (cube 0 m) (cube_isDomain 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (cube_isDomain 0 m).2.1) e 0 x) :=
  by exact IntermittentField.Provider.vecDot_energyTensor M m q k hQ ω e

end

end IntermittentField
