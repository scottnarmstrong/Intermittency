module

import IntermittentField.Provider.inviscidStructureFn_joining
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import IntermittentField.Frozen.Defs.inviscidStructureFn

/-! # `inviscidStructureFn_joining`

Source: *The intermittent field*, `sections/01-statements.tex:221-270`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.4(b), (e.B.joining):
`𝒮⁰_p(N₁ + N₂) ≤ C_{p,γ} (N + 3)^{p(40+d+γ)} 𝒮⁰_p(N₁) 𝒮⁰_p(N₂)`. -/
theorem inviscidStructureFn_joining (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      4 ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ p : ℝ, 2 ≤ p → p ≤ crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∃ Cpγ : ℝ, 0 < Cpγ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ (N₁ N₂ : ℤ) (h₁ : 2 ≤ N₁) (h₂ : 2 ≤ N₂),
        inviscidStructureFn M e' p (N₁ + N₂) (by omega) ≤
          ENNReal.ofReal (Cpγ * ((N₁ + N₂ : ℝ) + 3) ^ (p * (40 + d + γ))) *
            inviscidStructureFn M e' p N₁ h₁ * inviscidStructureFn M e' p N₂ h₂ :=
  by exact IntermittentField.Provider.inviscidStructureFn_joining d hd cstar hcstar κ hκ

end

end IntermittentField
