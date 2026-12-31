module

import IntermittentField.Provider.tendsto_isotropy
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.IsSphericalHarmonic
public import MatrixChaos.Frozen.Defs.angularEigenvalue
public import MatrixChaos.Frozen.Defs.radialHarmonic

/-! # `tendsto_isotropy`

Source: *The intermittent field*, `sections/01-statements.tex:361-371`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Corollary 3.10, (e.isotropy.general), at `ν > 0`:
`E ⨍_Q g(Z_Q) → e^{A_d(p,j)λ} g(η)` for `Z_Q = 𝔹_Q η` and for `Z_Q = 𝔹_Qᵗ η`. -/
theorem tendsto_isotropy (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (η : Vec d) (hη : Book.Ch02.vecNorm η = 1) (p : ℝ) (hp : 0 < p) (j : ℕ)
    (h : (Fin d → ℝ) → ℝ) (hh : MatrixChaos.IsSphericalHarmonic j h) :
    haveI : NeZero d := ⟨by omega⟩
    let B : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d := fun N y ω ↦
      cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω
    ∀ Z : Mat d → Vec d, (Z = fun A ↦ matVecMul A η) ∨ (Z = fun A ↦ matVecMul (matTranspose A) η) →
      (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N) (m N - 2), Integrable (fun ω ↦ MatrixChaos.radialHarmonic p h (Z (B N y ω)))
        (M N).P.toMeasure) ∧
      Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2))
          (fun y ↦ MatrixChaos.radialHarmonic p h (Z (B N y ω))) ∂(M N).P.toMeasure) atTop
        (𝓝 (Real.exp (MatrixChaos.angularEigenvalue d p j * lam) *
          MatrixChaos.radialHarmonic p h η)) :=
  by exact IntermittentField.Provider.tendsto_isotropy d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ lam hlam hlim η hη p hp j h hh

end

end IntermittentField
