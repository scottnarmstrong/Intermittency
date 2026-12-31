module

import IntermittentField.Provider.exists_inviscidExponent
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import IntermittentField.Frozen.Defs.inviscidStructureFn

/-! # `exists_inviscidExponent`

Source: *The intermittent field*, `sections/01-statements.tex:221-270`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.4(b), the exponent: `ξ_p = lim_N N⁻¹ log₃ 𝒮⁰_p(N)` exists for `p ∈ [2, p_*]` and
does not depend on `e'`; `log 𝒮⁰_p(N) ≥ N ξ_p log 3 − C_{p,γ} log(N + 2)`; `ξ` is convex on
`[2, p_*]`, `ξ_p / p` is nondecreasing there, (e.B.bounds) holds, and
`ξ_{2+x} − γ A_d(2 + x) ≤ C γ x h^{−1/2}` for `0 < x ≤ h^{−1/2}`. The sequence is indexed by
`N = k + 2`, `k : ℕ`. -/
theorem exists_inviscidExponent (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ γB crg C : ℝ, 0 < γB ∧ 0 < crg ∧ 0 < C ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let h : ℝ := blockLength κ γ
      let pstar : ℝ := crg * (γ * h) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∃ Cpγ : ℝ → ℝ,
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∃ ξ : ℝ → ℝ,
        (∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 → ∀ p : ℝ, 2 ≤ p → p ≤ pstar →
          Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
            ((k : ℝ) + 2)) atTop (𝓝 (ξ p)) ∧
          ∀ (N : ℤ) (hN : 2 ≤ N),
            N * ξ p * Real.log 3 - Cpγ p * Real.log (N + 2) ≤
              Real.log (inviscidStructureFn M e' p N hN).toReal) ∧
        ConvexOn ℝ (Set.Icc 2 pstar) ξ ∧
        MonotoneOn (fun p ↦ ξ p / p) (Set.Icc 2 pstar) ∧
        (∀ p : ℝ, 2 ≤ p → p ≤ pstar →
          max (p * γ / 2) (γ * growthExponent d p * (1 - C / h)) ≤ ξ p ∧
          ξ p ≤ γ * growthExponent d p * (1 + C / h)) ∧
        ∀ x : ℝ, 0 < x → x ≤ h ^ (-(1 / 2 : ℝ)) →
          ξ (2 + x) - γ * growthExponent d (2 + x) ≤ C * γ * x * h ^ (-(1 / 2 : ℝ)) :=
  by exact IntermittentField.Provider.exists_inviscidExponent d hd cstar hcstar κ hκ

end

end IntermittentField
