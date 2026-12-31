module

import QuenchedIntermittency.Provider.spatialAvg_second_moment_le
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.spatialAvg

/-! # `spatialAvg_second_moment_le`

Source: *Quenched intermittency*, `sections/03-moments.tex:144-149, sections/03-moments.tex:171`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- Theorem 5.6, the annealed second moment of the spatial average at positive viscosity. -/
theorem spatialAvg_second_moment_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (κ : ℝ) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ C cflat : ℝ, 1 ≤ C ∧ cflat ∈ Set.Ioc 0 1 ∧
    ∀ Cmol ≥ (0 : ℝ), ∃ γflat ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ γ : ℝ, 0 < γ → γ ≤ γflat →
      2 ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ p : ℝ, 2 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
      ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
      ∀ (m : ℤ) (hm : n + 2 ≤ m) (e' ξ : Vec d), vecNorm e' = 1 → vecNorm ξ = 1 →
        (∫⁻ ω, ENNReal.ofReal (spatialAvg M p m n hm ξ ω) ^ 2 ∂M.P.toMeasure) ≤
          ENNReal.ofReal (C ^ p) * structureFn M e' p m n hm ^ 2 :=
  by exact QuenchedIntermittency.Provider.spatialAvg_second_moment_le d hd cstar hcstar κ hκ

end QuenchedIntermittency
