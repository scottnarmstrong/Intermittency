module

import IntermittentField.Provider.inviscidStructureFn_eq
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.inviscidStructureFn

/-! # `inviscidStructureFn_eq`

Source: *The intermittent field*, `sections/01-statements.tex:206-211`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Definition 3.2 (`01-statements.tex:208`, proved at 07:307): at `ν = 0` the structure function of the cells
of scale `n` in `□_m` is `𝒮⁰_p(m − n)`, and it is finite. -/
theorem inviscidStructureFn_eq (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p →
      ∀ (m n : ℤ) (hl : n + 2 ≤ m),
        ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
          Book.Ch02.vecNorm (matVecMul (matTranspose
            (inviscidCellMatrix m (latticePt n y) n ω)) e') ^ p) ∂M.P.toMeasure =
          inviscidStructureFn M e' p (m - n) (by omega) ∧
        inviscidStructureFn M e' p (m - n) (by omega) < ⊤ :=
  by exact IntermittentField.Provider.inviscidStructureFn_eq d hd cstar hcstar

end

end IntermittentField
