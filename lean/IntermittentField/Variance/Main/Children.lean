module

public import IntermittentField.Variance.Main.Fine
public import AnomalousScaling.Frozen.Defs.freshMatrix
public import IntermittentField.Block.Objects.Basic
import AnomalousScaling.Prelim.Pullback.Independence
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.TwoLevel.Window.Objects
import IntermittentField.Variance.Fresh.Geometry
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Frozen.Defs.pairIndex

/-! # The children of scale `k` (`06-genealogy.tex:176`, `:180`)

The cell matrices of two children at coordinate distance more than `D 3^{k+2}` are independent; the cell
matrices of any family of children are independent of the fresh matrices `T_I` (`F_{(k+2,m]}`-measurable);
and the real-centred `bkobjT` is the fresh matrix `freshMatrix M 0 m g (I)` with `g = m - k - 2`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace IntermittentField

variable {d : ℕ}

/-- Finite range: the cell matrices of two far children are independent. -/
theorem crvar2_indepFun_children (M : ABKModel d) [NeZero d] {cstar γ : ℝ}
    (hM : IsShellModel M γ cstar) {n k : ℤ} (hnk : n ≤ k) {D : ℕ} (hD : 1 + Real.sqrt d ≤ D)
    {I J : Fin d → ℤ} (hfar : ¬ ∀ i, |J i - I i| ≤ (D : ℤ) * 3 ^ (k + 2 - k).toNat) :
    IndepFun (crvar2Cell M n k I) (crvar2Cell M n k J) M.P.toMeasure := by
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left
    (indep_sigmaLE M hM.2.2 (k + 2) (cube_isDomain _ _).1.measurableSet
      (cube_isDomain _ _).1.measurableSet fun x hx x' hx' ↦
        Variance.freshShell_range_le_of_not_near (n := k) (k := k + 2) (s := k + 2) (by omega) le_rfl hD
          hfar hx hx')
    (crvar2_measurable_cell_sigmaLE M hnk I).comap_le)
    (crvar2_measurable_cell_sigmaLE M hnk J).comap_le

/-- The cell matrices of children of scale `k` are independent of the fresh matrices of the shells in `(k+2, m]`. -/
theorem crvar2_indep_fresh (M : ABKModel d) [NeZero d] {n k m : ℤ} (hnk : n ≤ k) {g : ℕ}
    (hg : (g : ℤ) = m - (k + 2)) {ι : Type*} (I : ι → Fin d → ℤ)
    (D : ι → Set (Vec d)) (hD : ∀ i, MeasurableSet (D i) ∧ D i ⊆ cube 0 m ∧ 0 < volume (D i)) :
    IndepFun (fun ω i ↦ crvar2Cell M n k (I i) ω)
      (fun ω i ↦ freshMatrix M 0 m g (D i) (hD i) ω) M.P.toMeasure := by
  have hU : Measurable[Block.blkShellSigma M (Set.Iic (k + 2))]
      (fun ω i ↦ crvar2Cell M n k (I i) ω) :=
    @measurable_pi_iff _ _ _ (Block.blkShellSigma M (Set.Iic (k + 2))) _ _ |>.2 fun i ↦
      (crvar2_measurable_cell_sigmaLE M hnk (I i)).mono (Block.blk_sigmaLE_le_shellSigma M _ _) le_rfl
  have hT : Measurable[Block.blkShellSigma M (Set.Ioc (k + 2) m)]
      (fun ω i ↦ freshMatrix M 0 m g (D i) (hD i) ω) :=
    @measurable_pi_iff _ _ _ (Block.blkShellSigma M (Set.Ioc (k + 2) m)) _ _ |>.2 fun i ↦ by
      have := (Fresh.freshMatrix_measurable_and_map_neg M 0 m g (D i) (hD i)).1
      rwa [show m - (g : ℤ) = k + 2 by omega] at this
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_right (indep_of_indep_of_le_left
    (Block.blk_indep_shellSigma M (Set.Iic_disjoint_Ioc le_rfl)) hU.comap_le) hT.comap_le

/-- The real-centred fresh matrix of the child `I` of scale `k` is `T_{□_m, g}(I)`, `g = m - k - 2`. -/
theorem crvar2_bkobjT_eq (M : ABKModel d) {n k m : ℤ} (hnk : n ≤ k) (hkm : k + 2 ≤ m) {g : ℕ}
    (hg : (g : ℤ) = m - (k + 2)) {I : Fin d → ℤ} (hI : I ∈ cellIndex d k (m - 2))
    (hD : MeasurableSet (cube (latticePt k I) k) ∧ cube (latticePt k I) k ⊆ cube 0 m ∧
      0 < volume (cube (latticePt k I) k)) :
    bkobjT M m (k + 2) (latticePt k I) = freshMatrix M 0 m g (cube (latticePt k I) k) hD := by
  have hs : n + 2 ≤ k + 2 ∧ k + 2 ≤ k + 2 ∧ k + 2 ≤ m := ⟨by omega, le_rfl, hkm⟩
  let z : Fin d → ℤ := (3 : ℤ) ^ (k - n).toNat • I
  have hz : z ∈ subcubeIndex d n (k + 2 - 2) (m - 2) := by
    have h : z ∈ subcubeIndex d n k (m - 2) := (crvar2SubEquiv (l := m - 2) hnk ⟨I, hI⟩).2
    rwa [show k + 2 - 2 = k by omega]
  have hz0 : (0 : Fin d → ℤ) ∈ subcubeIndex d n (k + 2 - 2) (k + 2 - 2) :=
    ⟨fun i ↦ dvd_zero _, by simpa using crvar2_zero_mem (d := d) n k⟩
  let i : pairIndex d n (k + 2) (k + 2) m := ⟨(z, z), hz, by simpa using hz0⟩
  have h1 := bkobj_eq_blockFresh M hs i
  rw [show latticePt n i.1.1 = latticePt k I from crvar2_latticePt_smul hnk I] at h1
  rw [h1]
  unfold blockFresh
  have key : ∀ (x x' : Vec d) (g' : ℕ) (E E' : Set (Vec d)) (hE hE'), x = x' → E = E' →
      freshMatrix M x m g' E hE = freshMatrix M x' m g' E' hE' := by
    intro x x' g' E E' hE hE' h h'
    subst h h'
    rfl
  have hgg : (m - (k + 2)).toNat = g := by omega
  rw [hgg]
  refine key _ _ _ _ _ _ _ (TwoLevel.latticePt_zero n) ?_
  rw [show k + 2 - 2 = k by omega]
  exact congrArg (fun x ↦ cube x k) (crvar2_latticePt_smul hnk I)

end IntermittentField
