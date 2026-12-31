module

import ScalarMultifractal.Provider.moments_below_one
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Frozen.Defs.molecularRatio
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Frozen.Defs.inviscidStructureFn
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Frozen.Defs.lowerLogRate

/-! # `moments_below_one`

Source: *The multifractal structure*, `sections/06-pressure.tex:60-69`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField QuenchedIntermittency
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Proposition 6.3 (orders below one, `06-pressure.tex:60–69`). `C`, `γ₀` are existential constants of the
data. For every law, `γ ≤ γ₀`, `p ∈ (0, 1)`, `t ∈ (0, 1]`, unit `e′`, `n ∈ ℤ` with `ϱ_{n+2} ≤ 1` and
`m ≥ n + 2`, with `x_p = 𝒮_p(m;n)` (valid: a.e.-measurable integrand, `0 < x_p < ∞`) and
`H = log(S_m/S_{n+2})`, the two bounds on `log x_p`; the same for `𝒮⁰_p(N)`, `N ≥ 2`, with
`H = γ(N − 2) log 3`. For `1/(d + 2) < p < 1` there is `γ_p ∈ (0, γ₀]` (data, `p`) with
`liminf N⁻¹ log₃ 𝒮⁰_p(N) > 0` for `γ ≤ γ_p`. -/
theorem moments_below_one (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C γ0 : ℝ, 0 < C ∧ 0 < γ0 ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
        let h : ℝ := blockLength κ γ
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ p : ℝ, 0 < p → p < 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        let lower : ℝ → ℝ := fun H ↦
          (growthExponent d p - (1 - p) * (1 + t - p) / (2 * (d + 2))) * H -
            C * (1 + (1 - p) / t) * (Real.sqrt γ + H / h)
        let upper : ℝ → ℝ := fun H ↦ p * growthExponent d 1 * H + C * p * (Real.sqrt γ + H / h)
        let X : (m n : ℤ) → n + 2 ≤ m → (ℤ → ShellField d) → ℝ≥0∞ := fun m n hl ω ↦
          ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω)) e') ^ p)
        let X0 : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun N ω ↦
          ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p)
        (∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ 1 → ∀ (m : ℤ) (hm : n + 2 ≤ m),
          AEMeasurable (X m n hm) M.P.toMeasure ∧
          0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤ ∧
          lower (height M.nu γ cstar m n) ≤ Real.log (structureFn M e' p m n hm).toReal ∧
          Real.log (structureFn M e' p m n hm).toReal ≤ upper (height M.nu γ cstar m n)) ∧
        ∀ (N : ℤ) (hN : 2 ≤ N),
          AEMeasurable (X0 N) M.P.toMeasure ∧
          0 < inviscidStructureFn M e' p N hN ∧ inviscidStructureFn M e' p N hN < ⊤ ∧
          lower (γ * (N - 2) * Real.log 3) ≤ Real.log (inviscidStructureFn M e' p N hN).toReal ∧
          Real.log (inviscidStructureFn M e' p N hN).toReal ≤ upper (γ * (N - 2) * Real.log 3)) ∧
      ∀ p : ℝ, 1 / (d + 2) < p → p < 1 → ∃ γp : ℝ, 0 < γp ∧ γp ≤ γ0 ∧
        ∀ γ : ℝ, 0 < γ → γ ≤ γp →
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
          0 < lowerLogRate (fun k : ℕ ↦ inviscidStructureFn M e' p ((k : ℤ) + 2) (by omega)) :=
  by exact ScalarMultifractal.Provider.moments_below_one d hd cstar hcstar κ hκ

end

end ScalarMultifractal
