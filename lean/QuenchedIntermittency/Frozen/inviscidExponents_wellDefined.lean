module

import QuenchedIntermittency.Provider.inviscidExponents_wellDefined
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent

/-! # `inviscidExponents_wellDefined`

Source: *Quenched intermittency*, `sections/01-statements.tex:66, sections/01-statements.tex:87-91`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Well-definedness of `ξ_p` and `μ_q` (`01-statements.tex:66, 87–91`; from *The intermittent field*, Theorem
3.4(b),(d)): there are `γ_B > 0` and `c_rg > 0` (and `C`, the constant of the bound), depending only on the data, such
that for `γ ≤ γ_B`, `p_* = c_rg (γh)^{−1/2} ≥ 4`, and for every law as in Definition 2.1, every `p ∈ [2, p_*]` and
every `q ∈ [1, p_*/2]`: the limit `ξ_p` exists and is the same for every unit `e′` (`∃!`), the limit `μ_q` exists
(`∃!`) and equals `ξ_{2q} − γ q`, and `|ξ_p − γ A_d(p)| ≤ C h^{−1} γ A_d(p)`. -/
theorem inviscidExponents_wellDefined (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        (∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∃! x : ℝ, IsInviscidExponent M p x) ∧
        (∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∃! x : ℝ, IsDissipationExponent M q x) ∧
        (∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∀ x y : ℝ,
          IsDissipationExponent M q x → IsInviscidExponent M (2 * q) y → x = y - γ * q) ∧
        ∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ x : ℝ, IsInviscidExponent M p x →
          |x - γ * growthExponent d p| ≤ C * h⁻¹ * γ * growthExponent d p :=
  by exact QuenchedIntermittency.Provider.inviscidExponents_wellDefined d hd cstar hcstar κ hκ

end

end QuenchedIntermittency
