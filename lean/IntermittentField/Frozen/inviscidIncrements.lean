module

import IntermittentField.Provider.inviscidIncrements
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.sphereProb
public import IntermittentField.Frozen.Defs.incrementMoment

/-! # `inviscidIncrements`

Source: *The intermittent field*, `sections/01-statements.tex:467-480, sections/01-statements.tex:159-167,
sections/01-statements.tex:222-237, sections/08-exponents.tex:9`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

/-- Theorem 3.17. A common exponent governs both sphere averages and, for `γ ≤ γmix`,
each fixed pair of directions. Part (a) gives the finite-scale upper bound uniformly over
both directions. -/
theorem inviscidIncrements (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γA →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
          ∀ᵐ ω ∂M.P.toMeasure, ∀ (m : ℤ) (ξ : Vec d), ∃! u, IsInviscidLimit m ξ ω u) ∧
      ∀ (κ : ℝ), 2 / 3 < κ ∧ κ < 1 →
      ∃ γB crg γmix Cmom : ℝ,
      0 < γmix ∧ γmix ≤ γB ∧ γB ≤ γA ∧ γB ≤ 1 / 256 ∧
      0 < crg ∧ crg ≤ 1 ∧ 0 < Cmom ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      let Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
      4 ≤ pstar ∧ ∃ Cpγ : ℝ → ℝ,
      (∀ p ∈ Set.Icc 2 pstar, 0 < Cpγ p) ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (p : ℝ) (hp : p ∈ Set.Icc 2 pstar),
      (∀ (r : ℝ) (hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))), ∀ e v : Sph,
        AEMeasurable (fun ω ↦ ENNReal.ofReal (inviscidIncrement hd p (zero_lt_two.trans_le hp.1) e
          (radialDisplacement r hr v) ω)) M.P.toMeasure ∧
        incrementMoment M p hp.1 r hr e v < ⊤) ∧
      ∃ ξp : ℝ,
        (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          (∀ (N : ℤ) (hN : 2 ≤ N),
            0 < inviscidStructureFn M e' p N hN ∧ inviscidStructureFn M e' p N hN < ⊤ ∧
            |Real.log (inviscidStructureFn M e' p N hN).toReal -
                γ * growthExponent d p * (N - 2) * Real.log 3| ≤
              Cmom * p * Real.sqrt γ + Cmom / h * γ * growthExponent d p * (N - 2)) ∧
          Tendsto (fun k : ℕ ↦
            Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
              ((k : ℝ) + 2)) atTop (𝓝 ξp)) ∧
        (∀ (e' : Vec d), Book.Ch02.vecNorm e' = 1 →
          ∀ (N : ℤ) (hN : 4 ≤ N) (r : ℝ)
            (hrlo : (3 : ℝ) ^ (-N - 1) ≤ r) (hrhi : r < (3 : ℝ) ^ (-N)),
          have hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ)) := by
            refine ⟨lt_of_lt_of_le (zpow_pos (by norm_num) _) hrlo, ?_⟩
            exact (hrhi.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))).le
          let F : (ℤ → ShellField d) → ℝ≥0∞ := fun ω ↦
            ⨆ (e : Sph) (v : Sph), ENNReal.ofReal (inviscidIncrement hd p (zero_lt_two.trans_le hp.1) e
              (radialDisplacement r hr v) ω)
          AEMeasurable F M.P.toMeasure ∧
            (∫⁻ ω, F ω ∂M.P.toMeasure) ≤
              ENNReal.ofReal (Cpγ p * r ^ p) * inviscidStructureFn M e' p N (by omega)) ∧
        (∀ e v : Sph, ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧
          ∀ (r : ℝ) (hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))), r < δ →
          let F : Sph → ℝ≥0∞ := fun w ↦ incrementMoment M p hp.1 r hr e w
          let G : Sph → ℝ≥0∞ := fun w ↦ incrementMoment M p hp.1 r hr w v
          AEMeasurable F (sphereProb d) ∧ AEMeasurable G (sphereProb d) ∧
          ENNReal.ofReal (r ^ (p - ξp + ε)) ≤ (∫⁻ w, F w ∂sphereProb d) ∧
          (∫⁻ w, F w ∂sphereProb d) ≤ ENNReal.ofReal (r ^ (p - ξp - ε)) ∧
          ENNReal.ofReal (r ^ (p - ξp + ε)) ≤ (∫⁻ w, G w ∂sphereProb d) ∧
          (∫⁻ w, G w ∂sphereProb d) ≤ ENNReal.ofReal (r ^ (p - ξp - ε))) ∧
        (γ ≤ γmix → ∀ e v : Sph, ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧
          ∀ (r : ℝ) (hr : r ∈ Set.Ioc 0 ((3 : ℝ) ^ (-4 : ℤ))), r < δ →
          ENNReal.ofReal (r ^ (p - ξp + ε)) ≤ incrementMoment M p hp.1 r hr e v ∧
          incrementMoment M p hp.1 r hr e v ≤ ENNReal.ofReal (r ^ (p - ξp - ε))) :=
  by exact IntermittentField.Provider.inviscidIncrements d hd cstar hcstar

end

end IntermittentField
