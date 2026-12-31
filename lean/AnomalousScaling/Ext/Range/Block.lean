module

public import AnomalousScaling.Block.Block.Resample
public import AnomalousScaling.Frozen.Defs.obsChild
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.laggedDelta
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Block.Block.Shells
import AnomalousScaling.Fresh.Fresh.Law
import AnomalousScaling.Prelim.Pullback.Measurable

/-!
# Block observations and single-shell deletion

The locality and independence in AZ Proposition 3.13(a) apply on the pair
carrier at any ordered scales. The fourth-moment deletion estimate under
the original smallness condition is already part of Proposition 3.13(b).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped Matrix.Norms.Elementwise

namespace AnomalousScaling.Block

variable {d : ℕ} {n L' L m : ℤ}

private theorem meas_cellMatrix_local [NeZero d] (M : ABKModel d) {l : ℤ} (hl : n + 2 ≤ l)
    {z y : Fin d → ℤ} (hy : y - z ∈ cellIndex d n (l - 2)) :
    Measurable[sigmaLE M l (cube (latticePt n z) l)] (cellMatrix M.nu_pos hl hy) := by
  let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M l (cube (latticePt n z) l)
  exact Measurable.of_eval fun a ↦ Measurable.of_eval fun c ↦
    measurable_cellMatrix_of M.nu_pos hl hy
      (fun w hw a c ↦ blk_measurable_coeffField_closure M M.nu l hw a c) a c

private theorem meas_observe {Ω : Type*} [MeasurableSpace Ω] {Q : Ω → Mat d} (hQ : Measurable Q)
    (e' : Vec d) : Measurable (fun ω ↦ matVecMul (matTranspose (Q ω)) e') := by
  refine Measurable.of_eval fun a ↦ ?_
  change Measurable (fun ω ↦ ∑ c, Q ω c a * e' c)
  exact Finset.measurable_fun_sum _ fun c _ ↦
    ((measurable_pi_apply a).comp ((measurable_pi_apply c).comp hQ)).mul_const _

/-- Child and grandchild observations are measurable in their respective local pasts. -/
theorem block_observations_measurable (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) (e' : Vec d) :
    Measurable[sigmaLE M L (cube (latticePt n i.1.1) L)]
      (fun ω (y : pairCells d n L' i.1) ↦ obsChild M hs e' y ω) ∧
    Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')]
      (fun ω (y : pairCells d n L' i.1) ↦ obsGrand M hs e' y ω) := by
  let : NeZero d := neZero_of_model M
  refine ⟨?_, ?_⟩
  · let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L (cube (latticePt n i.1.1) L)
    refine Measurable.of_eval fun y ↦ meas_observe ?_ e'
    exact meas_cellMatrix_local M (by omega) (sub_mem_cellIndex (by omega) y.2 i.2.2)
  · let : MeasurableSpace (ℤ → ShellField d) := sigmaLE M L' (cube (latticePt n i.1.2) L')
    exact Measurable.of_eval fun y ↦ meas_observe (meas_cellMatrix_local M hs.1 y.2) e'

/-- The order-free block independence used with the fresh and lagged observations.
No scale relation beyond the pair carrier's ordered scales is needed. -/
theorem block_factors_indep_past (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) :
    Measurable[sigmaIoc M L m] (blockFresh M hs i) ∧
    Measurable[sigmaIoc M L' m] (laggedFactor M hs i) ∧
    Indep (MeasurableSpace.comap (blockFresh M hs i) inferInstance) (sigmaLE M L Set.univ)
      M.P.toMeasure ∧
    Indep (MeasurableSpace.comap (laggedFactor M hs i) inferInstance) (sigmaLE M L' Set.univ)
      M.P.toMeasure := by
  let : NeZero d := neZero_of_model M
  have fresh_measurable (x : Vec d) (a b : ℤ) (hab : a ≤ b) (D : Set (Vec d))
      (hD : MeasurableSet D ∧ D ⊆ cube x b ∧ 0 < volume D) :
      Measurable[sigmaIoc M a b] (freshMatrix M x b (b - a).toNat D hD) := by
    have H := (Fresh.freshMatrix_measurable_and_map_neg M x b (b - a).toNat D hD).1
    rwa [show b - ((b - a).toNat : ℤ) = a by omega] at H
  have hTm : Measurable[sigmaIoc M L m] (blockFresh M hs i) :=
    fresh_measurable _ _ _ hs.2.2 _
      (subcube_subset_cube (x := 0) (by omega) hs.2.2 (by simpa using i.2.1))
  let T' := freshMatrix M (latticePt n i.1.1) L (L - L').toNat
    (cube (latticePt n i.1.2) (L' - 2)) (subcube_subset_cube (by omega) hs.2.1 i.2.2)
  have hT'm : Measurable[sigmaIoc M L' L] T' := fresh_measurable _ _ _ hs.2.1 _ (subcube_subset_cube (by omega) hs.2.1 i.2.2)
  have hPm : Measurable[sigmaIoc M L' m] (laggedFactor M hs i) := by
    have h1 := hT'm.mono (blk_shellSigma_mono M (Set.Ioc_subset_Ioc le_rfl hs.2.2)) le_rfl
    have h2 := hTm.mono (blk_shellSigma_mono M (Set.Ioc_subset_Ioc hs.2.1 le_rfl)) le_rfl
    let : MeasurableSpace (ℤ → ShellField d) := sigmaIoc M L' m
    have hev (a c : Fin d) : Measurable fun A : Mat d ↦ A a c :=
      (measurable_pi_apply c).comp (measurable_pi_apply a)
    refine Measurable.of_eval fun a ↦ Measurable.of_eval fun c ↦ ?_
    change Measurable fun ω ↦ ((1 + T' ω) * (1 + blockFresh M hs i ω) : Mat d) a c
    simp only [Matrix.mul_apply, Matrix.add_apply]
    exact Finset.measurable_fun_sum _ fun e _ ↦
      (measurable_const.add ((hev a e).comp h1)).mul (measurable_const.add ((hev e c).comp h2))
  have hind (a b : ℤ) {f : (ℤ → ShellField d) → Mat d} (hf : Measurable[sigmaIoc M a b] f) :
      Indep (MeasurableSpace.comap f inferInstance) (sigmaLE M a Set.univ) M.P.toMeasure :=
    indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (blk_indep_shellSigma M (S := Set.Ioc a b) (T := Set.Iic a) (Set.Iic_disjoint_Ioc le_rfl).symm)
      (blk_sigmaLE_le_shellSigma M a Set.univ)) hf.comap_le
  exact ⟨hTm, hPm, hind L m hTm, hind L' m hPm⟩

/-- The two formulas for the deleted-shell factor in AZ §10, on the original pair carrier. -/
theorem laggedDelta_eq_shellTerm (M : ABKModel d) (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
    (i : pairIndex d n L' L m) {k : ℤ} (hk : L' < k) (hkm : k ≤ m) :
    let _ := neZero_of_model M
    let D := cube (latticePt n i.1.1) (L - 2)
    let D' := cube (latticePt n i.1.2) (L' - 2)
    let T' := freshMatrix M (latticePt n i.1.1) L (L - L').toNat D'
      (subcube_subset_cube (by omega) hs.2.1 i.2.2)
    laggedDelta M hs i k =ᵐ[M.P.toMeasure] fun ω ↦
      if L < k then
        (1 + T' ω) * blkShellTerm M (latticePt n 0) m (m - L).toNat D k ω
      else
        blkShellTerm M (latticePt n i.1.1) L (L - L').toNat D' k ω * (1 + blockFresh M hs i ω) := by
  intro _ D D' T'
  filter_upwards [Cutoff.ae_lowerTailGood M] with ω hω
  have htop : m - ((m - L).toNat : ℤ) = L := by omega
  have hbot : L - ((L - L').toNat : ℤ) = L' := by omega
  unfold laggedDelta laggedFactor blockFresh
  dsimp only [T', D, D']
  rw [blk_freshMatrix_update M hω, blk_freshMatrix_update M hω]
  simp only [htop, hbot, Finset.mem_Ioc]
  by_cases h : L < k
  · have hb : ¬(L' < k ∧ k ≤ L) := fun H ↦ h.not_ge H.2
    rw [ite_eq_left h, ite_eq_right hb, ite_eq_left (show L < k ∧ k ≤ m from ⟨h, hkm⟩),
      sub_zero, ← mul_sub, add_sub_assoc', sub_sub_cancel]
  · have ht : ¬(L < k ∧ k ≤ m) := fun H ↦ h H.1
    rw [ite_eq_right h, ite_eq_left (show L' < k ∧ k ≤ L from ⟨hk, le_of_not_gt h⟩),
      ite_eq_right ht, sub_zero, ← sub_mul, add_sub_assoc', sub_sub_cancel]

end AnomalousScaling.Block
