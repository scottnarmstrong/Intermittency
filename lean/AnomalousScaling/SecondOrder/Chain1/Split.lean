module

public import AnomalousScaling.SecondOrder.Crude.Chain
public import AnomalousScaling.Interfaces.TwoLevel
import AnomalousScaling.SecondOrder.Crude.Window
import AnomalousScaling.TwoLevel.C.Remainders

/-!
# Cell identity for the chain of cubes

Equation (e.so.split), AZ `sections/11-second-order.tex:188-193`, in coordinates centred
at the parent window. The gradient on the right is written as the three solution gradients of
Definition 9.1(b).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.SecondOrder

variable {d : ℕ} [NeZero d]

/-- Equation (e.so.split) on each cell of a grandchild, in parent-centred coordinates. -/
theorem so_split (M : ABKModel d) {n k₀ k l : ℤ}
    (hs : n + 2 ≤ k₀ ∧ k₀ ≤ k ∧ k ≤ l) {i : pairIndex d n k₀ k l}
    (y : pairCells d n k₀ i.1) (ω : ℤ → ShellField d) (e' ξ : Vec d) :
    let U := cube (latticePt n (0 : Fin d → ℤ)) l
    let V := cube (latticePt n i.1.1) k
    let W := cube (latticePt n i.1.2) k₀
    let Du := solutionGrad U (cube_isDomain _ l) (coeffField M.nu l ω)
      (coeffField_isUniformlyElliptic M.nu_pos l ω (cube_isDomain _ l).2.1) ξ 0
    let Dv := solutionGrad V (cube_isDomain _ k) (coeffField M.nu k ω)
      (coeffField_isUniformlyElliptic M.nu_pos k ω (cube_isDomain _ k).2.1)
      (matVecMul (1 + blockFresh M hs i ω) ξ) 0
    let Df := solutionGrad W (cube_isDomain _ k₀) (coeffField M.nu k₀ ω)
      (coeffField_isUniformlyElliptic M.nu_pos k₀ ω (cube_isDomain _ k₀).2.1)
      (matVecMul (coarseSlope M hs i ω) ξ) 0
    vecDot (soRem M (hs.1.trans hs.2.1) hs.2.2 e' y.1 ω -
      matVecMul (matTranspose (coarseSlope M hs i ω)) (soEta M hs.1 e' y.1 ω)) ξ =
      vecDot e' (volumeAverageVec (cube (latticePt n y.1) n) (fun x ↦ Du x - Dv x - Df x)) := by
  let _ := neZero_of_model M
  have hk := hs.1.trans hs.2.1
  have hl := hk.trans hs.2.2
  have hyK : y.1 - i.1.1 ∈ cellIndex d n (k - 2) :=
    sub_mem_cellIndex (by omega) y.2 i.2.2
  have hyL : y.1 - 0 ∈ cellIndex d n (l - 2) :=
    sub_mem_cellIndex (by omega) hyK (by simpa only [sub_zero] using i.2.1)
  have hcL := soCentre_eq hl (fun _ ↦ dvd_zero _) hyL
  have hcK := soCentre_eq hk i.2.1.1 hyK
  have hc₀ : soCentre n k₀ y.1 = i.1.2 := by
    refine soCentre_eq hs.1 (fun j ↦ ?_) y.2
    have h := dvd_add (i.2.2.1 j)
      ((pow_dvd_pow (3 : ℤ) (show (k₀ - 2 - n).toNat ≤ (k - 2 - n).toNat by omega)).trans
        (i.2.1.1 j))
    rwa [Pi.sub_apply, sub_add_cancel] at h
  have hcell {t : ℤ} (ht : n + 2 ≤ t) {z : Fin d → ℤ} (hc : soCentre n t y.1 = z)
      (hy : y.1 - z ∈ cellIndex d n (t - 2)) :
      cellMatrix M.nu_pos ht (sub_soCentre_mem ht y.1) ω = cellMatrix M.nu_pos ht hy ω := by
    subst z
    rfl
  have hT : soFresh M hk hs.2.2 y.1 ω = blockFresh M hs i ω := by
    simpa only [add_sub_cancel] using soFresh_child M hs i hyK ω
  dsimp only
  rw [soRem, soEta, soEta, soEta, hT, hcell hl hcL hyL, hcell hk hcK hyK, hcell hs.1 hc₀ y.2,
    so_transpose_defect, so_transpose_defect]
  change vecDot (matVecMul (matTranspose (remainderW M hs y ω)) e') ξ = _
  rw [vecDot_comm, vecDot_matVecMul_transpose, vecDot_comm]
  exact congrArg (vecDot e') ((AnomalousScaling.TwoLevel.two_level_remainders d M n k₀ k l hs i ω ξ).1 y).2

end AnomalousScaling.SecondOrder
