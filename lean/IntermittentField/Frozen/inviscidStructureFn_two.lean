module

import IntermittentField.Provider.inviscidStructureFn_two
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import IntermittentField.Frozen.Defs.inviscidStructureFn

/-! # `inviscidStructureFn_two`

Source: *The intermittent field*, `sections/01-statements.tex:221-270`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.4(c), (e.B.second): `c_γ (N + 2)^{−C_γ} 3^{γN} ≤ 𝒮⁰_2(N) ≤ C_γ (N + 2)^{C_γ} 3^{γN}`;
in particular `ξ_2 = γ`. -/
theorem inviscidStructureFn_two (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ γB : ℝ, 0 < γB ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      ∃ cγ Cγ : ℝ, 0 < cγ ∧ 0 < Cγ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        (∀ (N : ℤ) (hN : 2 ≤ N),
          ENNReal.ofReal (cγ * ((N : ℝ) + 2) ^ (-Cγ) * (3 : ℝ) ^ (γ * N)) ≤
              inviscidStructureFn M e' 2 N hN ∧
            inviscidStructureFn M e' 2 N hN ≤
              ENNReal.ofReal (Cγ * ((N : ℝ) + 2) ^ Cγ * (3 : ℝ) ^ (γ * N))) ∧
        Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' 2 (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 γ) :=
  by exact IntermittentField.Provider.inviscidStructureFn_two d hd cstar hcstar

end

end IntermittentField
