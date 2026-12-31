module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import MatrixChaos.Frozen.Defs.IsSphericalHarmonic
public import MatrixChaos.Frozen.Defs.angularEigenvalue
public import MatrixChaos.Frozen.Defs.radialHarmonic
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Isotropy.Inviscid.Main

/-! # Proof of `IntermittentField.tendsto_isotropy_inviscid` (Corollary 3.10 at `ν = 0`)

`IntermittentField.Isotropy.tendsto_isotropy_inviscid_main` (through `tendsto_cell_uniform_inviscid`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace IntermittentField.Provider

noncomputable section

/-- Corollary 3.10, (e.isotropy.general), at `ν = 0` (cell matrices of Definition 3.2, heights
`height 0`, no `ϱ` hypothesis). -/
theorem tendsto_isotropy_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (η : Vec d) (hη : Book.Ch02.vecNorm η = 1) (p : ℝ) (hp : 0 < p) (j : ℕ)
    (h : (Fin d → ℝ) → ℝ) (hh : MatrixChaos.IsSphericalHarmonic j h) :
    haveI : NeZero d := ⟨by omega⟩
    let B : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d := fun N y ω ↦
      inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω
    ∀ Z : Mat d → Vec d, (Z = fun A ↦ matVecMul A η) ∨ (Z = fun A ↦ matVecMul (matTranspose A) η) →
      (∀ᶠ N in atTop, ∀ y ∈ cellIndex d (n N) (m N - 2), Integrable (fun ω ↦ MatrixChaos.radialHarmonic p h (Z (B N y ω)))
        (M N).P.toMeasure) ∧
      Tendsto (fun N ↦ ∫ ω, cellAvg (cellIndex d (n N) (m N - 2))
          (fun y ↦ MatrixChaos.radialHarmonic p h (Z (B N y ω))) ∂(M N).P.toMeasure) atTop
        (𝓝 (Real.exp (MatrixChaos.angularEigenvalue d p j * lam) *
          MatrixChaos.radialHarmonic p h η)) :=
  Isotropy.tendsto_isotropy_inviscid_main d hd cstar hcstar γ hγ hγ0 M hM hRot m n hn lam hlam hlim η hη p hp j h hh

end

end IntermittentField.Provider
