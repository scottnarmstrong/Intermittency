module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Weighted.Defs.Window
public import IntermittentField.Frozen.Defs.structureFn
public import QuenchedIntermittency.Ext.UpdB.OrderLowerCopy.FarEvent
public import QuenchedIntermittency.Frozen.Defs.lowCellMoment
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Prelim.Pullback.Field
import AnomalousScaling.Prelim.Pullback.Measurable
import AnomalousScaling.Frozen.cube_isDomain
import IntermittentField.Block.Objects.Measurable
import IntermittentField.Frozen.cubeMatrix_eq_cellMatrix
import IntermittentField.Inviscid.Cells.Structure
import IntermittentField.Crossover.Columns.Moments
import IntermittentField.Exponents.Quenched.Cells
import IntermittentField.Genealogy.Descent.Average
import QuenchedIntermittency.Lower.Cells.Index

/-!
# The moments of the cells of the root window

Section 11, Step 6h(5) (`12-order.tex:400`).

* `measurable_lowCellMoment_root`: `Z_b(ω, ζ)` is measurable in `ζ` and local in `ω`.
* `structureFn_le_lintegral_lowCellMoment`: `E[Z_b(·, ζ)] ≥ d^{-p/2} 𝒮_p(l; n)` for unit vectors `ζ`.
* `lintegral_lowCellMoment_le_structureFn`: `E[Z_b(·, ζ)] ≤ d^{p/2} 𝒮_p(l; n)`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Weighted IntermittentField QuenchedIntermittency.OrderLowerCopy
open scoped ENNReal

namespace QuenchedIntermittency.OrderLowerFinal

variable {d : ℕ}

private theorem cells_eq (n l : ℤ) :
    {z : Fin d → ℤ | latticePt n z ∈ cube (0 : Vec d) (l - 2)} = cellIndex d n (l - 2) := by
  ext z
  exact (ivcells_mem_cellIndex).symm

private theorem lowCellMoment_eq [NeZero d] {ν : ℝ} (hν : 0 < ν) {n l : ℤ} (hn : n + 2 ≤ l) (p : ℝ)
    (ω : ℤ → ShellField d) (ζ : Vec d) :
    lowCellMoment hν l 0 n p (cube 0 (l - 2)) ω ζ = cellAvg (cellIndex d n (l - 2)) fun y ↦
      vecNorm (matVecMul (cellMatrix hν hn (z := 0) (z' := y) (by simp) ω) ζ) ^ p := by
  have h1 : lowCellMoment hν l 0 n p (cube 0 (l - 2)) ω ζ = cellAvg (cellIndex d n (l - 2)) fun y ↦
      vecNorm (matVecMul (cubeMatrix hν l 0 (cube (latticePt n y) n) ω) ζ) ^ p := by
    unfold lowCellMoment
    exact congrArg (fun S : Set (Fin d → ℤ) ↦ cellAvg S fun y ↦
      vecNorm (matVecMul (cubeMatrix hν l 0 (cube (latticePt n y) n) ω) ζ) ^ p) (cells_eq n l)
  refine h1.trans (congrArg (cellAvg _) (funext fun y ↦ ?_))
  have h := cubeMatrix_eq_cellMatrix hν hn (z := 0) (z' := y) (by simp) ω
  rw [show latticePt n (0 : Fin d → ℤ) = 0 by ext i; simp [latticePt]] at h
  rw [h]

/-- `Z_b(ω, ζ)` is measurable in `ζ` and local in `ω`. -/
theorem measurable_lowCellMoment_root [NeZero d] (M : ABKModel d) {n l : ℤ} (hn : n + 2 ≤ l) (p : ℝ) :
    Measurable[(inferInstance : MeasurableSpace (Vec d)).prod (insideSigma M (baseWindow d l))]
      fun q : Vec d × (ℤ → ShellField d) ↦
        ENNReal.ofReal (lowCellMoment M.nu_pos l 0 n p (cube 0 (l - 2)) q.2 q.1) := by
  let : MeasurableSpace (ℤ → ShellField d) := insideSigma M (baseWindow d l)
  have hfin : {z : Fin d → ℤ | latticePt n z ∈ cube (0 : Vec d) (l - 2)}.Finite := by
    have h := lowCellsOf_finite (d := d) (show n ≤ l - 2 by lia) 0
    rwa [lowCellsOf, show latticePt (l - 2) (0 : Fin d → ℤ) = 0 by ext i; simp [latticePt]] at h
  have := hfin.to_subtype
  have := Fintype.ofFinite {z : Fin d → ℤ | latticePt n z ∈ cube (0 : Vec d) (l - 2)}
  have hW : cube (0 : Vec d) l = (baseWindow d l).carrier := (compare_rotCube_one ..).symm
  have hB (z : {z : Fin d → ℤ | latticePt n z ∈ cube (0 : Vec d) (l - 2)}) :
      Measurable (cubeMatrix M.nu_pos l 0 (cube (latticePt n (z : Fin d → ℤ)) n)) := by
    have hz : (z : Fin d → ℤ) ∈ cellIndex d n (l - 2) := cells_eq (d := d) n l ▸ z.2
    have hsub : cube (latticePt n (z : Fin d → ℤ)) n ⊆ cube 0 l :=
      quenched_cells_subset (by lia) (quenched_cellIndex_mono (by lia) hz)
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
      measurable_cubeAverage_of M.nu_pos l 0 (fun y hy a b ↦ ?_)
        (cube_isDomain _ n).1.measurableSet hsub _ i
    rw [hW] at hy
    exact measurable_coeffField_entry_sigmaLE M M.nu l (closure_carrier_subset_nbhd_one _ hy) a b
  have hc : Continuous fun q : Vec d × Mat d ↦ vecNorm (matVecMul q.2 q.1) := by
    unfold vecNorm matVecMul
    fun_prop
  unfold lowCellMoment
  simp only [cellAvg, finsum_eq_sum_of_fintype]
  refine ENNReal.measurable_ofReal.comp ((Finset.measurable_fun_sum _ fun z _ ↦ ?_).div_const _)
  exact (hc.measurable.comp (measurable_fst.prodMk ((hB z).comp measurable_snd))).pow_const p

/-- `E[Z_b(·, ζ)] ≥ d^{-p/2} 𝒮_p(l; n)` for unit vectors `ζ` (`12-order.tex:400`). -/
theorem structureFn_le_lintegral_lowCellMoment [NeZero d] (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hR : IsRotationInvariant M) {n l : ℤ} (hn : n + 2 ≤ l) {p : ℝ} (hp : 2 ≤ p) {e' ζ : Vec d}
    (he' : vecNorm e' = 1) (hζ : vecNorm ζ = 1) :
    ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) * structureFn M e' p l n hn ≤
      ∫⁻ ω, ENNReal.ofReal (lowCellMoment M.nu_pos l 0 n p (cube 0 (l - 2)) ω ζ) ∂M.P.toMeasure := by
  have h1 := columns_signedPerm_moment_bounds hd hcstar M hM hR hn hp ζ hζ
  have h2 := columns_signedPerm_moment_bounds hd hcstar M hM hR hn hp e' he'
  simp only [lowCellMoment_eq M.nu_pos hn]
  exact (mul_le_mul' le_rfl h2.2.2.2).trans h1.1

/-- `E[Z_b(·, ζ)] ≤ d^{p/2} 𝒮_p(l; n)` for unit vectors `ζ`. -/
theorem lintegral_lowCellMoment_le_structureFn [NeZero d] (hd : 2 ≤ d) {cstar γ : ℝ}
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (M : ABKModel d) (hM : IsShellModel M γ cstar)
    (hR : IsRotationInvariant M) {n l : ℤ} (hn : n + 2 ≤ l) {p : ℝ} (hp : 2 ≤ p) {e' ζ : Vec d}
    (he' : vecNorm e' = 1) (hζ : vecNorm ζ = 1) :
    ∫⁻ ω, ENNReal.ofReal (lowCellMoment M.nu_pos l 0 n p (cube 0 (l - 2)) ω ζ) ∂M.P.toMeasure ≤
      ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * structureFn M e' p l n hn := by
  have h1 := columns_signedPerm_moment_bounds hd hcstar M hM hR hn hp ζ hζ
  have h2 := columns_signedPerm_moment_bounds hd hcstar M hM hR hn hp e' he'
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_neZero d)
  have hc : ENNReal.ofReal ((d : ℝ) ^ (p / 2)) * ENNReal.ofReal ((d : ℝ) ^ (-p / 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hd0, show p / 2 + -p / 2 = 0 by ring,
      Real.rpow_zero, ENNReal.ofReal_one]
  simp only [lowCellMoment_eq M.nu_pos hn]
  refine h1.2.1.trans ?_
  have h3 := mul_le_mul' (le_refl (ENNReal.ofReal ((d : ℝ) ^ (p / 2)))) h2.2.2.1
  rwa [← mul_assoc, hc, one_mul] at h3

end QuenchedIntermittency.OrderLowerFinal
