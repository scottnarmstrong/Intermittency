module

public import QuenchedIntermittency.Lower.Cells.Good
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Weighted.Defs.Maximal

/-! # Locality of the bottom maximal-observable test

The agreement needed for (B2) is on each far window and at the cutoffs
entering its flat observable (`sections/05-lower.tex:32`).
-/

public section

open Homogenization AnomalousScaling AnomalousScaling.Weighted
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The enlarged far cubes determine (B2). -/
theorem qilowB_bottomTwo_iff (M : ABKModel d) {ω η : ℤ → ShellField d}
    (e' : Vec d) (p : ℝ) (n : ℤ) (Cδ K2 : ℝ) (l : ℤ) (hnl : n ≤ l) (zQ uJ : Fin d → ℤ)
    (hagree : ∀ u ∈ lowFarIndex l zQ uJ, ∀ r ≤ l + 2,
      Set.EqOn (coeffField M.nu r ω) (coeffField M.nu r η)
        (closure (cube (latticePt (l - 5) u) (l - 1)))) :
    LowBottomTwo M ω e' p n Cδ K2 l hnl zQ uJ ↔
      LowBottomTwo M η e' p n Cδ K2 l hnl zQ uJ := by
  unfold LowBottomTwo
  have heq : (∑ᶠ u ∈ lowFarIndex l zQ uJ, lowFlatSum M ω Cδ n p l u) =
      ∑ᶠ u ∈ lowFarIndex l zQ uJ, lowFlatSum M η Cδ n p l u := by
    refine finsum_mem_congr rfl fun u hu ↦ ?_
    unfold lowFlatSum
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    unfold flatObservable
    refine Finset.sup_congr rfl fun r hr ↦ ?_
    apply wtMaximal_congr
    refine (hagree u hu r (Finset.mem_Icc.1 hr).2).mono ?_
    change rotCube 1 (latticePt (l - 5) u) (l - 3) ⊆ _
    rw [compare_rotCube_one, show l - 3 = l - 1 - 2 by omega]
    exact (cube_sub_two_subset _ _).trans subset_closure
  rw [heq]

end QuenchedIntermittency
