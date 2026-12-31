module

public import AnomalousScaling.TwoLevel.Defs.Solutions
public import AnomalousScaling.Frozen.Defs.remainderW
import AnomalousScaling.TwoLevel.C.Remainders
import AnomalousScaling.LocalStability.Exact.Adjoint
import AnomalousScaling.LocalStability.Pairings.Equations
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Proof.Recurrence.Cells
import AnomalousScaling.Weighted.Basic.Homogeneity
import Algsuperdiff.Section4.Provider.ExcessDecay.CoarseDatumPricing

/-!
# Averaging the second remainder on the inner cube

The cell averages in Lemma `l.two.remainders` combine to give the gradient on the
central inner cube, as used in `sections/13-first-order.tex:518`.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.TwoLevel
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.FirstOrder

/-- The average of the second remainder on the cells equals the mean gradient of (w'). -/
theorem remainderW_avg_mulVec_eq_mean_grad {d : ℕ} (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m)
    (ω : ℤ → ShellField d) (ξ : Vec d)
    (F : H1Function (cube (latticePt n i.1.2) L'))
    (hF : F.toFun =ᵐ[volume.restrict (cube (latticePt n i.1.2) L')] twoW' M hs i ω ξ) :
    ∀ j : Fin d, (∑ᶠ y : pairCells d n L' i.1, matVecMul (remainderW M hs y ω) ξ j) /
        (Nat.card (pairCells d n L' i.1) : ℝ) =
      volumeAverage (cube (latticePt n i.1.2) (L' - 2)) (fun x ↦ F.grad x j) := by
  classical
  let : NeZero d := neZero_of_model M
  let W := cube (latticePt n i.1.2) L'
  let I := cube (latticePt n i.1.2) (L' - 2)
  have hW := AnomalousScaling.LocalStability.isOpenBoundedConvexDomain_cube (latticePt n i.1.2) L'
  have hIW : I ⊆ W := cube_sub_two_subset _ _
  have hWchild : W ⊆ cube (latticePt n i.1.1) L :=
    (subcube_subset_cube le_rfl hs.2.1 i.2.2).2.1
  have hchild := (subcube_subset_cube (x := 0) le_rfl hs.2.2 (by simpa using i.2.1)).2.1
  obtain ⟨_, G, -, hG, -, hgradG, -, -⟩ :=
    AnomalousScaling.LocalStability.pairings_exists_two_level_rep M hs i hchild ω ξ hW hWchild
  let ha := coeffField_isUniformlyElliptic M.nu_pos L' ω (cube_isDomain (latticePt n i.1.2) L').2.1
  let η := matVecMul (coarseSlope M hs i ω) ξ
  obtain ⟨P, -, hP, hgradP, -⟩ := AnomalousScaling.Weighted.exists_h1_of_isWeakSolution hW
    ((eq_solution_iff W (cube_isDomain _ L') (coeffField M.nu L' ω) ha η 0 _).1 rfl)
  have hval : F.toFun =ᵐ[volume.restrict W] (G - P).toFun := by
    filter_upwards [hF, hG, hP] with x hf hg hp
    rw [H1Function.sub_toFun, hf]
    change twoW M hs i ω ξ x - solutionFun W (cube_isDomain _ L') (coeffField M.nu L' ω) ha η 0 x =
      G.toFun x - P.toFun x
    rw [hg, hp]
    rfl
  have hgrad := Algsuperdiff.Section4.Provider.ExcessDecay.grad_ae_eq_of_toFun_ae_eq
    hW.isOpen F (G - P) hval
  have hcell (y : pairCells d n L' i.1) (j : Fin d) :
      matVecMul (remainderW M hs y ω) ξ j =
        volumeAverage (cube (latticePt n y.1) n) (fun x ↦ F.grad x j) := by
    have hc : cube (latticePt n y.1) n ⊆ W :=
      (subcube_subset_cube (k := n + 2) (by omega) hs.1 ⟨by simp, y.2⟩).2.1
    have he := ((AnomalousScaling.TwoLevel.two_level_remainders d M n L' L m hs i ω ξ).1 y).2
    rw [congrFun he j]
    unfold volumeAverageVec volumeAverage
    congr 1
    refine integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hc ?_)
    filter_upwards [hgrad, hgradG, hgradP] with x h₁ h₂ h₃
    rw [h₁, H1Function.sub_grad]
    exact congrFun (congrArg₂ (· - ·) h₂.symm h₃.symm) j
  intro j
  have : IsFiniteMeasure (volume.restrict W) := hW.isBoundedDomain.isFiniteMeasure_restrict_volume
  have hI : IntegrableOn (fun x ↦ F.grad x j) I :=
    ((F.gradMemL2 j).integrable one_le_two).mono_measure (Measure.restrict_mono hIW le_rfl)
  rw [volumeAverage_cube_eq_cellAvg (by omega : n ≤ L' - 2) (latticePt n i.1.2) hI]
  let e := AnomalousScaling.Proof.pairCellOffsetEquiv (n := n) (L' := L') i.1
  let : Fintype (pairCells d n L' i.1) := @Fintype.ofFinite _ (AnomalousScaling.Proof.finite_pairCells i.1)
  let : Fintype (cellIndex d n (L' - 2)) := Fintype.ofEquiv (pairCells d n L' i.1) e
  have hcen (y : pairCells d n L' i.1) :
      latticePt n i.1.2 + (3 : ℝ) ^ n • (fun k ↦ ((e y).1 k : ℝ)) = latticePt n y.1 := by
    ext k
    have hy : (e y).1 = y.1 - i.1.2 := rfl
    simp only [hy, latticePt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Int.cast_sub]
    ring
  simp only [cellAvg, finsum_eq_sum_of_fintype, Nat.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ fun y ↦ by rw [hcen, hcell]

end AnomalousScaling.FirstOrder
