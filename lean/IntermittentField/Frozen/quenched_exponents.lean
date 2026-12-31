module

import IntermittentField.Provider.quenched_exponents
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.matInner
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import IntermittentField.Frozen.Defs.dissipationMoment
public import IntermittentField.Frozen.Defs.inviscidStructureFn

/-! # `quenched_exponents`

Source: *The intermittent field*, `sections/01-statements.tex:221-270`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.4(e), (e.B.quenched), (e.B.unrotated), for an energy measure `M_γ` (`m = 0`).
The limits exist on this item's range: the exponents `ξ_p` (with one unit `e'`) and `μ_q`, as in
(b) and (d). `limsup_N N⁻¹ log₃ X_N ≤ ξ` (with `log 0 = −∞`) is written
`∀ ε > 0, ∀ᶠ N, X_N ≤ 3^{N(ξ+ε)}`.
`|𝔹_Q|_F^p = ⟨𝔹_Q, 𝔹_Q⟩^{p/2}`, `𝕐_Q = |Q|⁻¹ M_γ(Q)`, `Q = 3^{−N} y + □_{−N}`; `D = □_0`,
`A_* = □_{−2}`. -/
theorem quenched_exponents (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γB crg : ℝ, 0 < γB ∧ 0 < crg ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γB →
      let pstar : ℝ := crg * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ))
      4 ≤ pstar ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d), IsEnergyMeasure M 0 μ →
      ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
      let B : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d := fun N y ω ↦
        inviscidCellMatrix 0 (latticePt (-(N : ℤ)) y) (-(N : ℤ)) ω
      ∃ ξ μq : ℝ → ℝ,
      (∀ p : ℝ, 2 ≤ p → p ≤ pstar →
        Tendsto (fun k : ℕ ↦ Real.logb 3 (inviscidStructureFn M e' p (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 (ξ p))) ∧
      (∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 →
        Tendsto (fun k : ℕ ↦ Real.logb 3 (dissipationMoment M μ q (k + 2) (by omega)).toReal /
          ((k : ℝ) + 2)) atTop (𝓝 (μq q))) ∧
      (∀ᵐ ω ∂M.P.toMeasure,
        (∀ p : ℝ, 2 ≤ p → p ≤ pstar → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
          cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦ matInner (B N y ω) (B N y ω) ^ (p / 2)) ≤
            (3 : ℝ) ^ (N * (ξ p + ε))) ∧
        ∀ q : ℝ, 1 ≤ q → q ≤ pstar / 2 → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
          cellAvg (cellIndex d (-(N : ℤ)) (-2)) (fun y ↦
            Matrix.trace
              (((volume (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))).toReal)⁻¹ •
              μ ω (cube (latticePt (-(N : ℤ)) (y : Fin d → ℤ)) (-(N : ℤ)))) ^ q) ≤
            (3 : ℝ) ^ (N * (μq q + ε))) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ∀ v : Vec d, Book.Ch02.vecNorm v = 1 →
        Tendsto (fun N : ℕ ↦ Real.logb 3 (cellAvg (cellIndex d (-(N : ℤ)) 0) fun y ↦
          Book.Ch02.vecNorm (matVecMul (B N y ω) v) ^ 2) / N) atTop (𝓝 γ) ∧
        (0 < vecDot v (matVecMul (μ ω (cube 0 (-2))) v) →
          Tendsto (fun N : ℕ ↦ Real.logb 3 (cellAvg (cellIndex d (-(N : ℤ)) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (B N y ω) v) ^ 2) / N) atTop (𝓝 γ)) :=
  by exact IntermittentField.Provider.quenched_exponents d hd cstar hcstar κ hκ

end

end IntermittentField
