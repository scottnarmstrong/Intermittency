module

import IntermittentField.Provider.dissipationMoment_exponent
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.dissipationMoment
public import IntermittentField.Frozen.Defs.inviscidStructureFn

/-! # `dissipationMoment_exponent`

Source: *The intermittent field*, `sections/01-statements.tex:221-270`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.4(d), (e.B.dissipation), (e.B.mu): for an energy measure `M_γ` (`m = 0`) and
`q ∈ [1, p_*/2]`, `|log 𝒟_q(N) − log 𝒮⁰_{2q}(N) + γ q N log 3| ≤ C_{2q,γ} log(N + 2)` (with
`0 < 𝒟_q(N) < ∞`); the limits exist on this item's range: `μ_q = lim N⁻¹ log₃ 𝒟_q(N)` exists
and `ξ_{2q} = lim N⁻¹ log₃ 𝒮⁰_{2q}(N)` exists and equals `μ_q + γq`,
`|μ_q − 2γq(q − 1)/(d + 2)| ≤ (C/h) γ A_d(2q)`, and `μ_1 = 0`. -/
theorem dissipationMoment_exponent (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∃ Cpγ : ℝ → ℝ,
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        (∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∀ (N : ℤ) (hN : 2 ≤ N),
          0 < dissipationMoment M μ q N hN ∧ dissipationMoment M μ q N hN < ⊤ ∧
          |Real.log (dissipationMoment M μ q N hN).toReal -
              Real.log (inviscidStructureFn M e' (2 * q) N hN).toReal + γ * q * N * Real.log 3| ≤
            Cpγ (2 * q) * Real.log (N + 2)) ∧
        (∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∃ μq : ℝ,
          Tendsto (fun k : ℕ ↦ Real.logb 3 (dissipationMoment M μ q (k + 2) (by omega)).toReal /
            ((k : ℝ) + 2)) atTop (𝓝 μq) ∧
          Tendsto (fun k : ℕ ↦
            Real.logb 3 (inviscidStructureFn M e' (2 * q) (k + 2) (by omega)).toReal /
              ((k : ℝ) + 2)) atTop (𝓝 (μq + γ * q)) ∧
          |μq - 2 * γ * q * (q - 1) / (d + 2)| ≤ C / h * γ * growthExponent d (2 * q)) ∧
        Tendsto (fun k : ℕ ↦ Real.logb 3 (dissipationMoment M μ 1 (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 0) :=
  by exact IntermittentField.Provider.dissipationMoment_exponent d hd cstar hcstar κ hκ

end

end IntermittentField
