module

import QuenchedIntermittency.Provider.separation
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import QuenchedIntermittency.Frozen.Defs.HasGaussianComponent
public import QuenchedIntermittency.Frozen.Defs.inviscidSpatialAvg
public import QuenchedIntermittency.Frozen.Defs.spatialAvg

/-! # `separation`

Source: *Quenched intermittency*, `sections/01-statements.tex:230-252`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Theorem 3.10 (separation, `01-statements.tex:230–249`), (a)–(c) in one declaration (shared `a, b, Λ_*, γ₀` and
`C_reg`). `C_reg ≥ 1` depends only on `d, c*` (one existential for (b) and (c)); `a > 0`, `b`, `Λ_*` on `d, c*, c_G`
(not on `κ` or `C_mol`, `01-statements.tex:252`); `γ₀` on the data, `c_G`, `Λ`, `C_mol` (`Λ γ₀^{−1/2} ≥ 2`). With
`p = Λ γ^{−1/2}`:
(a) at `ν > 0` under the molecular condition, `liminf_m log₃ 𝒮_p(m;n)/(m−n) ≥ aΛ² − b`, and at
`ν = 0`, `liminf_N N⁻¹ log₃ 𝒮⁰_p(N) ≥ aΛ² − b` (the inviscid structure function is *The intermittent field*'s
`inviscidStructureFn`, the limit `ν ↓ 0` at fixed depth; then `N → ∞`);
(b) almost surely, for all `n`, unit `ξ`, real `r ≥ 2`: `limsup_m log₃ X_{m,n}(r;ξ)/(m−n) ≤
C_reg √γ r`, and the same at `ν = 0`, `m = 0` for `X_{0,−N}(r;ξ)`;
(c) `aΛ² − b > C_reg Λ`, and for every real `r ≥ p` the lower limits of (a) at the order `r` are at
least `(r/p)(aΛ² − b)`, which exceeds `C_reg √γ r`. -/
theorem separation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ Creg : ℝ, 1 ≤ Creg ∧ ∀ cG : ℝ, 0 < cG →
    ∃ a b Λstar : ℝ, 0 < a ∧
    ∀ κ : ℝ, 2 / 3 < κ ∧ κ < 1 → ∀ Λ : ℝ, Λstar ≤ Λ → ∀ Cmol : ℝ, 0 ≤ Cmol →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ 2 ≤ Λ * γ₀ ^ (-(1 / 2 : ℝ)) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      let h : ℝ := blockLength κ γ
      let p : ℝ := Λ * γ ^ (-(1 / 2 : ℝ))
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        HasGaussianComponent M γ cG →
      -- (a), positive viscosity `ν = M.nu`
      (∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ((a * Λ ^ 2 - b : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
          ENNReal.log (structureFn M e' p (n + 2 + k) n (by omega)) *
            ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop) ∧
      -- (a), zero viscosity
      (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        ((a * Λ ^ 2 - b : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
          ENNReal.log (inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega)) *
            ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop) ∧
      -- (b), positive viscosity
      (∀ᵐ ω ∂M.P.toMeasure, ∀ (n : ℤ) (ξ : Vec d), Book.Ch02.vecNorm ξ = 1 → ∀ r : ℝ, 2 ≤ r →
        limsup (fun k : ℕ ↦
          ENNReal.log (ENNReal.ofReal (spatialAvg M r (n + 2 + k) n (by omega) ξ ω)) *
            ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop ≤ ((Creg * Real.sqrt γ * r : ℝ) : EReal)) ∧
      -- (b), zero viscosity, `m = 0`
      (∀ᵐ ω ∂M.P.toMeasure, ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 → ∀ r : ℝ, 2 ≤ r →
        limsup (fun k : ℕ ↦
          ENNReal.log (ENNReal.ofReal (inviscidSpatialAvg r 0 (-((k : ℤ) + 2)) (by omega) ξ ω)) *
            ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop ≤ ((Creg * Real.sqrt γ * r : ℝ) : EReal)) ∧
      -- (c)
      Creg * Λ < a * Λ ^ 2 - b ∧
      ∀ r : ℝ, p ≤ r →
        (∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
          ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          ((r / p * (a * Λ ^ 2 - b) : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
            ENNReal.log (structureFn M e' r (n + 2 + k) n (by omega)) *
              ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop) ∧
        (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          ((r / p * (a * Λ ^ 2 - b) : ℝ) : EReal) ≤ liminf (fun k : ℕ ↦
            ENNReal.log (inviscidStructureFn M e' r ((k : ℤ) + 2) (by omega)) *
              ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop) ∧
        Creg * Real.sqrt γ * r < r / p * (a * Λ ^ 2 - b) :=
  by exact QuenchedIntermittency.Provider.separation d hd cstar hcstar

end

end QuenchedIntermittency
