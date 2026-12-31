module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import QuenchedIntermittency.Frozen.Defs.dissipationExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidExponent
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
import QuenchedIntermittency.Frozen.inviscidExponents_wellDefined
import QuenchedIntermittency.Frozen.lower_bound_interior
import QuenchedIntermittency.Lower.Ninth.Main
import QuenchedIntermittency.Zero.Limits.Main

/-! Proof of `QuenchedIntermittency.exponents_one_realization`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency.Provider

noncomputable section

variable {d : ℕ}

/-- Theorem 3.3 (exponents of one realization, `01-statements.tex:139–146`), at `m = 0`, `ν = 0`.
`γ_q` and `c_♭` depend only on the data. The two leading existentials `hξ`, `hμ` say that on the
orders of the theorem the limits defining `ξ_p`, `μ_q` exist and are unique (the membership
arguments of `inviscidExponent`, `dissipationExponent`) (`01-statements.tex:124`: `c_♭ ≤ c_rg`, so
`p_♭ ≤ p_*`; `03-moments.tex:18` and `01-statements.tex:140`: `γ_q ≤ γ_B`); the third is
(e.exponents): almost surely, for all real `p ∈ [2, p_♭]`, `q ∈ [1, p_♭/2]` and every unit `ξ` with
`ξ·M_γ(A_*)ξ > 0`, `N⁻¹ log₃ X_{0,−N}(p;ξ) → ξ_p` and
`N⁻¹ log₃ ⨍_{Q ∈ 𝒞_{−N}(A_*)} (ξ·𝕐_Qξ)^q → μ_q`, with `𝕐_Q = |Q|⁻¹ M_γ(Q)` (Definition 2.4(c)) for
an energy measure `M_γ` (*The intermittent field*'s `IsEnergyMeasure M 0`). -/
theorem exponents_one_realization (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γq cflat : ℝ, 0 < γq ∧ 0 < cflat ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γq →
      let h : ℝ := blockLength κ γ
      let pflat : ℝ := cflat * (γ * h) ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ (hξ : ∀ p : ℝ, 2 ≤ p → p ≤ pflat → ∃! x : ℝ, IsInviscidExponent M p x)
        (hμ : ∀ q : ℝ, 1 ≤ q → q ≤ pflat / 2 → ∃! x : ℝ, IsDissipationExponent M q x),
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ᵐ ω ∂M.P.toMeasure, ∀ (p q : ℝ) (hp : 2 ≤ p) (hp' : p ≤ pflat) (hq : 1 ≤ q)
          (hq' : q ≤ pflat / 2),
        ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
          0 < vecDot ξ (matVecMul (μ ω (cube 0 (-2))) ξ) →
          Tendsto (fun k : ℕ ↦
              ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg p 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
            (𝓝 (inviscidExponent M p (hξ p hp hp') : EReal)) ∧
          Tendsto (fun k : ℕ ↦
              ENNReal.log (ENNReal.ofReal (cellAvg (cellIndex d (-((k : ℤ) + 2)) (-2)) fun y ↦
                vecDot ξ (matVecMul
                  (((volume (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ))
                      (-((k : ℤ) + 2)))).toReal)⁻¹ •
                    μ ω (cube (latticePt (-((k : ℤ) + 2)) (y : Fin d → ℤ)) (-((k : ℤ) + 2)))) ξ) ^ q)) *
                ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
            (𝓝 (dissipationExponent M q (hμ q hq hq') : EReal)) := by
  exact qizero_exponents_one_realization_of_ninth d hd cstar hcstar κ hκ
    (QuenchedIntermittency.inviscidExponents_wellDefined d hd cstar hcstar κ hκ)
    (qininth_lower_bound_ninth_of_interior d hd cstar hcstar κ hκ
      (QuenchedIntermittency.lower_bound_interior d hd cstar hcstar κ hκ))

end

end QuenchedIntermittency.Provider
