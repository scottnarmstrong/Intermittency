module

import ScalarMultifractal.Provider.moments_order_one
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

/-! # `moments_order_one`

Source: *The multifractal structure*, `sections/02-results.tex:67-73`. -/

public section

open MeasureTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open scoped ENNReal NNReal

namespace ScalarMultifractal

noncomputable section

/-- Theorem 3.5 (moments down to order one, `02-results.tex:67–73`). `c, C, H_*, γ₀` are existential constants
of the data (`γ₀ ≤ 1/256`; the bound `γ₀ ≤ γ_A` refers to an existential constant of another statement and is
not restated), one set for all parts. For every law, `γ ≤ γ₀`, `p ∈ [1, c(γh)^{−1/2}]` and unit `e′`: for
`R ≥ 0` with `h ≥ H_*(1 + R)` and `n ∈ ℤ` with `ϱ_{n+2} ≤ R`, every `𝒮_p(m;n)`, `m ≥ n + 2`, is valid,
`|log x(n + 2)| ≤ Cp√γ` and (e.pressure.endpoint) holds; at `ν = 0`, for `N ≥ 2`, `𝒮⁰_p(N)` is valid and
`|log 𝒮⁰_p(N) − γA_d(p)(N − 2) log 3| ≤ Cp√γ + Ch⁻¹γA_d(p)(N − 2)`. For `C_mol ≥ 0`, after a decrease of `γ₀`
depending also on `C_mol`, `ϱ_{n+2} ≤ C_mol/h` gives the validity and (e.pressure.endpoint) with the last term
`C A_d(p) H/h`, with the same `c`, `C`. -/
theorem moments_order_one (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ c C Hstar γ0 : ℝ, 0 < c ∧ 0 < C ∧ 0 < Hstar ∧ 0 < γ0 ∧ γ0 ≤ 1 / 256 ∧
      (∀ γ : ℝ, 0 < γ → γ ≤ γ0 →
        let h : ℝ := blockLength κ γ
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        let X : (m n : ℤ) → n + 2 ≤ m → (ℤ → ShellField d) → ℝ≥0∞ := fun m n hl ω ↦
          ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω)) e') ^ p)
        let X0 : ℤ → (ℤ → ShellField d) → ℝ≥0∞ := fun N ω ↦
          ENNReal.ofReal (cellAvg (cellIndex d (-N) (-2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (inviscidCellMatrix 0 (latticePt (-N) y) (-N) ω)) e') ^ p)
        (∀ R : ℝ, 0 ≤ R → Hstar * (1 + R) ≤ h → ∀ n : ℤ,
          molecularRatio M.nu γ cstar (n + 2) ≤ R →
          (∀ (m : ℤ) (hm : n + 2 ≤ m), AEMeasurable (X m n hm) M.P.toMeasure ∧
            0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤) ∧
          |Real.log (structureFn M e' p (n + 2) n le_rfl).toReal| ≤ C * p * Real.sqrt γ ∧
          ∀ (m : ℤ) (hm : n + 2 ≤ m),
            |Real.log ((structureFn M e' p m n hm).toReal /
                (structureFn M e' p (n + 2) n le_rfl).toReal) -
              growthExponent d p * height M.nu γ cstar m n| ≤
              C * p * Real.sqrt γ + C * growthExponent d p / h *
                min ((1 + R) * height M.nu γ cstar m n)
                  (height M.nu γ cstar m n + Real.log (1 + R) / 2)) ∧
        ∀ (N : ℤ) (hN : 2 ≤ N),
          AEMeasurable (X0 N) M.P.toMeasure ∧
          0 < inviscidStructureFn M e' p N hN ∧ inviscidStructureFn M e' p N hN < ⊤ ∧
          |Real.log (inviscidStructureFn M e' p N hN).toReal -
              γ * growthExponent d p * (N - 2) * Real.log 3| ≤
            C * p * Real.sqrt γ + C * h⁻¹ * γ * growthExponent d p * (N - 2)) ∧
      ∀ Cmol : ℝ, 0 ≤ Cmol → ∃ γ0' : ℝ, 0 < γ0' ∧ γ0' ≤ γ0 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ0' →
        let h : ℝ := blockLength κ γ
        ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
        ∀ p : ℝ, 1 ≤ p → p ≤ c * (γ * h) ^ (-(1 / 2 : ℝ)) →
        ∀ e' : Vec d, Book.Ch02.vecNorm e' = 1 →
        let X : (m n : ℤ) → n + 2 ≤ m → (ℤ → ShellField d) → ℝ≥0∞ := fun m n hl ω ↦
          ENNReal.ofReal (cellAvg (cellIndex d n (m - 2)) fun y ↦
            Book.Ch02.vecNorm (matVecMul (matTranspose
              (cellMatrix M.nu_pos hl (z := 0) (z' := y) (by simp) ω)) e') ^ p)
        ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / h →
        ∀ (m : ℤ) (hm : n + 2 ≤ m),
          AEMeasurable (X m n hm) M.P.toMeasure ∧
          0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤ ∧
          0 < structureFn M e' p (n + 2) n le_rfl ∧ structureFn M e' p (n + 2) n le_rfl < ⊤ ∧
          |Real.log ((structureFn M e' p m n hm).toReal /
              (structureFn M e' p (n + 2) n le_rfl).toReal) -
            growthExponent d p * height M.nu γ cstar m n| ≤
            C * p * Real.sqrt γ + C * growthExponent d p * height M.nu γ cstar m n / h :=
  by exact ScalarMultifractal.Provider.moments_order_one d hd cstar hcstar κ hκ

end

end ScalarMultifractal
