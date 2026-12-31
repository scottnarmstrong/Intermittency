module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.spatialAvg
import QuenchedIntermittency.Frozen.lower_bound_interior
import QuenchedIntermittency.Lower.Ninth.Main

/-! Proof of `QuenchedIntermittency.lower_bound_ninth`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Corollary 3.2 (the central ninth, `01-statements.tex:126–132`), with its last sentence ("In
particular …", `01-statements.tex:131`) as the second conjunct. `c_♭, C₁` and `γ_*` play the roles
of Theorem 3.1's constants (existential constants of this statement); `C_n` depends only on the
data, `c_n ∈ (0,1]` on the data and `C_mol`, and `N₀` on the data, `C_mol`, `γ` and `η` (quantified
before the law). The event `𝖦_m` does not depend on the slope. The depth is `N = m − n`. -/
theorem lower_bound_ninth (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat C₁ Cn : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧ 1 ≤ C₁ ∧
    ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γstar cn : ℝ, 0 < γstar ∧ 0 < cn ∧ cn ≤ 1 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γstar →
      let h : ℝ := blockLength κ γ
      let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ η : ℝ, 0 < η → η ≤ 1 →
      (∃ N₀ : ℕ,
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ N : ℕ, N₀ ≤ N → ∀ hl : n + 2 ≤ n + N,
        ∃ G : Set (ℤ → ShellField d),
          M.P.toMeasure Gᶜ ≤ ENNReal.ofReal (C₁ * ((N : ℝ) + 3) ^ (-(3 : ℝ))) ∧
          ∀ ω ∈ G, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
            η ≤ vecDot ξ (matVecMul (energyTensor M (n + N) (cube 0 (n + N - 2)) ω) ξ) →
            ENNReal.ofReal (cn ^ p * η ^ (p / 2) *
                ((N : ℝ) + 3) ^ (-(Cn * γ * growthExponent d p))) *
              structureFn M e' p (n + N) n hl ≤
              ENNReal.ofReal (spatialAvg M p (n + N) n hl ξ ω)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      ∀ p : ℝ, 2 ≤ p → p ≤ pflat →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ᶠ N : ℕ in atTop, ∀ hl : n + 2 ≤ n + N,
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          η ≤ vecDot ξ (matVecMul (energyTensor M (n + N) (cube 0 (n + N - 2)) ω) ξ) →
          ENNReal.ofReal (cn ^ p * η ^ (p / 2) *
              ((N : ℝ) + 3) ^ (-(Cn * γ * growthExponent d p))) *
            structureFn M e' p (n + N) n hl ≤
            ENNReal.ofReal (spatialAvg M p (n + N) n hl ξ ω) := by
  exact qininth_lower_bound_ninth_of_interior d hd cstar hcstar κ hκ
    (QuenchedIntermittency.lower_bound_interior d hd cstar hcstar κ hκ)

end

end QuenchedIntermittency.Provider
