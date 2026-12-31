module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidCellMatrix
public import MatrixChaos.Frozen.Defs.frobNorm
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Exponents.Conventions.FaceLe.Main
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Frozen.tendsto_cubeMatrix_inviscidCellMatrix
import IntermittentField.Genealogy.Descent.Average
import IntermittentField.Inviscid.Limit.Dict

/-!
# (e.ex.face)(i) at zero viscosity ((11.4), `08-exponents.tex:23-25`)

The bound `|𝔹_Q| ≤ C_d 3^{m-n}` of `exconv_face_le` for the cell matrices `𝔹^{(m,ν)}_Q`, `ν > 0`, holds for every
environment; the cells converge almost surely as `ν ↓ 0` (`tendsto_cubeMatrix_inviscidCellMatrix`), so it passes to
`𝔹^{(m,0)}_Q`, almost surely, with the same constant.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

/-- **(e.ex.face)(i) at `ν = 0`.** There is `C` depending only on `d` such that for every cell `Q` of scale `n` of
`□_{m-2}` (`n + 2 ≤ m`), almost surely `|𝔹^{(m,0)}_Q ξ| ≤ C 3^{m-n} |ξ|` for all `ξ` and `|𝔹^{(m,0)}_Q|_F ≤ C 3^{m-n}`. -/
theorem scale_face_zero_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C : ℝ, 0 < C ∧ ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ {n m : ℤ} (_ : n + 2 ≤ m) {y : Fin d → ℤ}, y ∈ cellIndex d n (m - 2) →
      ∀ᵐ ω ∂M.P.toMeasure,
        (∀ ξ : Vec d, vecNorm (matVecMul (inviscidCellMatrix m (latticePt n y) n ω) ξ) ≤
          C * (3 : ℝ) ^ (m - n) * vecNorm ξ) ∧
        MatrixChaos.frobNorm (inviscidCellMatrix m (latticePt n y) n ω) ≤ C * (3 : ℝ) ^ (m - n) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨C, hC, HC⟩ := exconv_face_le d
  obtain ⟨γA, hγA, H⟩ := tendsto_cubeMatrix_inviscidCellMatrix d hd cstar hcstar
  refine ⟨C, hC, γA, hγA, fun γ hγ hle M hM hrot n m hl y hy ↦ ?_⟩
  have := ivlim_neBot
  have hz0 : latticePt n (0 : Fin d → ℤ) = 0 := TwoLevel.latticePt_zero n
  have hy' : y - 0 ∈ cellIndex d n (m - 2) := by simpa using hy
  have hsub : cube (latticePt n y) n ⊆ cube 0 m := by
    simpa [hz0] using (gndesc_cell_subset (x := 0) hl hy').2
  have hB : ∀ (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d),
      cubeMatrix ν.2 m 0 (cube (latticePt n y) n) ω = cellMatrix ν.2 hl (z := 0) (z' := y) hy' ω :=
    fun ν ω ↦ by simpa [hz0] using cubeMatrix_eq_cellMatrix ν.2 hl (z := 0) (z' := y) hy' ω
  filter_upwards [(H γ hγ hle M hM hrot m n y hsub).1] with ω hω
  refine ⟨fun ξ ↦ ?_, ?_⟩
  · have hc : Continuous fun B : Mat d ↦ vecNorm (matVecMul B ξ) := by
      unfold vecNorm matVecMul
      fun_prop
    refine le_of_tendsto ((hc.tendsto _).comp hω) (Eventually.of_forall fun ν ↦ ?_)
    simpa only [Function.comp, hB] using (HC ν.2 hl hy' ω).1 ξ
  · have hc : Continuous fun B : Mat d ↦ MatrixChaos.frobNorm B := by
      unfold MatrixChaos.frobNorm MatrixChaos.frob
      fun_prop
    refine le_of_tendsto ((hc.tendsto _).comp hω) (Eventually.of_forall fun ν ↦ ?_)
    simpa only [Function.comp, hB] using (HC ν.2 hl hy' ω).2

end IntermittentField
