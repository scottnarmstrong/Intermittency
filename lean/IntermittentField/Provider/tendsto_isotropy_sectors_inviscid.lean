module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import IntermittentField.Isotropy.Inviscid.Sectors

/-! # Proof of `IntermittentField.tendsto_isotropy_sectors_inviscid` (Corollary 3.10 at `ν = 0`)

`IntermittentField.Isotropy.tendsto_isotropy_sectors_inviscid_main` (through `tendsto_cell_uniform_inviscid`). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal

namespace IntermittentField.Provider

noncomputable section

/-- Corollary 3.10, (e.isotropy.sectors), at `ν = 0`. -/
theorem tendsto_isotropy_sectors_inviscid (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height 0 (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (η : Vec d) (hη : Book.Ch02.vecNorm η = 1) (H : Mat d) (hH : H.transpose = H)
    (hH0 : Matrix.trace H = 0) (w : Vec d) (hw : Book.Ch02.vecNorm w = 1) :
    haveI : NeZero d := ⟨by omega⟩
    let B : ℕ → (Fin d → ℤ) → (ℤ → ShellField d) → Mat d := fun N y ω ↦
      inviscidCellMatrix (m N) (latticePt (n N) y) (n N) ω
    ∀ Z : Mat d → Vec d, (Z = fun A ↦ matVecMul A η) ∨ (Z = fun A ↦ matVecMul (matTranspose A) η) →
      let avg : ℕ → (Vec d → ℝ) → ℝ := fun N f ↦
        ∫ ω, cellAvg (cellIndex d (n N) (m N - 2)) (fun y ↦ f (Z (B N y ω))) ∂(M N).P.toMeasure
      Tendsto (fun N ↦ avg N (fun z ↦ vecDot z (matVecMul H z)) / avg N (fun z ↦ vecDot z z))
        atTop (𝓝 (Real.exp (-(d * ((d + 1) / ((d - 1) * (d + 2))) * lam)) *
          vecDot η (matVecMul H η))) ∧
      Tendsto (fun N ↦ avg N (fun z ↦ vecDot z z * vecDot w z) /
          avg N (fun z ↦ vecDot z z) ^ (3 / 2 : ℝ))
        atTop (𝓝 (Real.exp (-((d - 2) * lam / (2 * (d + 2)))) * vecDot w η)) :=
  Isotropy.tendsto_isotropy_sectors_inviscid_main d hd cstar hcstar γ hγ hγ0 M hM hRot m n hn lam hlam hlim η hη H hH hH0 w hw

end

end IntermittentField.Provider
