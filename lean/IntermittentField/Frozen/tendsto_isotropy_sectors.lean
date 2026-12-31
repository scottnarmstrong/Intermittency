module

import IntermittentField.Provider.tendsto_isotropy_sectors
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height

/-! # `tendsto_isotropy_sectors`

Source: *The intermittent field*, `sections/01-statements.tex:361-371`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Corollary 3.10, (e.isotropy.sectors), at `ν > 0`: for symmetric `H` with `tr H = 0` and unit
`w`, `⟨Z·HZ⟩/⟨|Z|²⟩ → e^{−dβλ} η·Hη` and `⟨|Z|²(w·Z)⟩/⟨|Z|²⟩^{3/2} → e^{−(d−2)λ/(2(d+2))} (w·η)`,
for `Z_Q = 𝔹_Q η` and for `Z_Q = 𝔹_Qᵗ η`. -/
theorem tendsto_isotropy_sectors (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (η : Vec d) (hη : Book.Ch02.vecNorm η = 1) (H : Mat d) (hH : H.transpose = H)
    (hH0 : Matrix.trace H = 0) (w : Vec d) (hw : Book.Ch02.vecNorm w = 1) :
    haveI : NeZero d := ⟨by omega⟩
    let B : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d := fun N y ω ↦
      cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω
    ∀ Z : Mat d → Vec d, (Z = fun A ↦ matVecMul A η) ∨ (Z = fun A ↦ matVecMul (matTranspose A) η) →
      let avg : ℕ → (Vec d → ℝ) → ℝ := fun N f ↦
        ∫ ω, cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ f (Z (B N y ω))) ∂(M N).P.toMeasure
      Tendsto (fun N ↦ avg N (fun z ↦ vecDot z (matVecMul H z)) / avg N (fun z ↦ vecDot z z))
        atTop (𝓝 (Real.exp (-(d * ((d + 1) / ((d - 1) * (d + 2))) * lam)) *
          vecDot η (matVecMul H η))) ∧
      Tendsto (fun N ↦ avg N (fun z ↦ vecDot z z * vecDot w z) /
          avg N (fun z ↦ vecDot z z) ^ (3 / 2 : ℝ))
        atTop (𝓝 (Real.exp (-((d - 2) * lam / (2 * (d + 2)))) * vecDot w η)) :=
  by exact IntermittentField.Provider.tendsto_isotropy_sectors d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ lam hlam hlim η hη H hH hH0 w hw

end

end IntermittentField
