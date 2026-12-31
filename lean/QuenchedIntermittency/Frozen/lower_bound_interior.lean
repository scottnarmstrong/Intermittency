module

import QuenchedIntermittency.Provider.lower_bound_interior
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.structureFn

/-! # `lower_bound_interior`

Source: *Quenched intermittency*, `sections/01-statements.tex:108-121`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Theorem 3.1 (lower bound in the interior, `01-statements.tex:108–121`). The constants `c_♭, c₀ ∈ (0,1]`,
`C_exp, C_α, C₆, C₁ ≥ 1` and the integers `k₀, Δ ≥ 1` depend only on the data (`d, c*, κ`) and are chosen before
`C_mol`; `c_s ∈ (0,1]` and `γ_* > 0` depend on the data and `C_mol`. The event `𝖦` depends on `e′, p, n, ν, m, U, k`
and on nothing quantified after it: not on the slope `ξ` ("defined without reference to any slope",
`01-statements.tex:117`) and not on `η` (the event of the proof, `05-lower.tex:36`, is defined before `η` is used). -/
theorem lower_bound_interior (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ (cflat c₀ Cexp Cα C₆ C₁ : ℝ) (k₀ Δ : ℕ), 0 < cflat ∧ cflat ≤ 1 ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧
      1 ≤ Cexp ∧ 1 ≤ Cα ∧ 1 ≤ C₆ ∧ 1 ≤ C₁ ∧ 1 ≤ k₀ ∧ 1 ≤ Δ ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ cs γstar : ℝ, 0 < cs ∧ cs ≤ 1 ∧ 0 < γstar ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γstar →
      let h : ℝ := blockLength κ γ
      let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
      let kin : ℤ := max 2 ⌈C₆ * p / h⌉ * blockLength κ γ + 2
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
      ∀ (m : ℤ) (hl : n + 2 ≤ m) (m' : ℤ) (y : Fin d → ℤ),
        cube (latticePt m' y) m' ⊆ cube 0 (m - 2) → (k₀ : ℤ) + kin ≤ m' - n →
      ∀ k : ℤ, (k₀ : ℤ) ≤ k → k ≤ m' - n - kin →
      ∃ G : Set (ℤ → ShellField d),
        M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * Real.exp (-(c₀ * k))) ∧
        ∀ η : ℝ, 0 < η →
          C₁ * ((k : ℝ) + 3) ^ 12 * (3 : ℝ) ^ (2 * Cα * Real.sqrt γ * ((m - m' : ℤ) : ℝ)) *
              ((3 : ℝ) ^ (-(3 / 4 : ℝ) * (⌊(k : ℝ) / 8⌋ : ℝ)) +
                (3 : ℝ) ^ (-((k : ℝ) / (10 * (Δ : ℝ))))) ≤ η / 5 →
        ∀ ω ∈ G, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          η ≤ vecDot ξ (matVecMul (energyTensor M m (cube (latticePt m' y) m') ω) ξ) →
          ENNReal.ofReal (cs ^ p * η ^ (p / 2) *
              (3 : ℝ) ^ (-(γ * (growthExponent d p * (1 + Cexp / h) - p / 2) *
                ((m - m' + k : ℤ) : ℝ)))) * structureFn M e' p m n hl ≤
            ENNReal.ofReal (cellAvg {z : Fin d → ℤ | latticePt n z ∈ cube (latticePt m' y) m'}
              fun z ↦ Book.Ch02.vecNorm
                (matVecMul (cubeMatrix M.nu_pos m 0 (cube (latticePt n z) n) ω) ξ) ^ p) :=
  by exact QuenchedIntermittency.Provider.lower_bound_interior d hd cstar hcstar κ hκ

end

end QuenchedIntermittency
