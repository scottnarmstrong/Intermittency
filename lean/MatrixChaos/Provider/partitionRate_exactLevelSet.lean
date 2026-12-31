module

public import MatrixChaos.Frozen.Defs.exactLevelSet
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.lowerPartitionRate
public import MatrixChaos.Frozen.Defs.upperPartitionRate
public import MatrixChaos.Frozen.Defs.openCube
public import MatrixChaos.Frozen.Defs.cubeCells
public import MatrixChaos.Frozen.openCube_isOpen
public import MatrixChaos.Frozen.cubeCells_nonempty
public import MatrixChaos.Frozen.cubeCells_measurableSet
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import MatrixChaos.Common.Dimension.Box
import MatrixChaos.Common.Dimension.Hausdorff
import MatrixChaos.Common.Partition.Level
import MatrixChaos.Common.Partition.Rates

/-! Proof of `MatrixChaos.partitionRate_exactLevelSet`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

/-- Lemma 12.3 (`12-spectra.tex:27-31`), partition rates and the dimensions of exact level sets. -/
theorem partitionRate_exactLevelSet (hd : 2 ≤ d) (a : EuclideanSpace ℝ (Fin d)) {r : ℝ}
    (hr : 0 < r) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsLocallyFiniteMeasure μ] (α : ℝ)
    {q : ℝ} (hq : q ≠ 0) :
    let E := exactLevelSet μ α (openCube a r hr) (openCube_isOpen a r hr)
    let T := ((q * α : ℝ) : EReal) - lowerPartitionRate μ q (cubeCells a r hr) hq
      1 (by decide) (fun N _ => cubeCells_nonempty a r hr N)
        (fun N _ => cubeCells_measurableSet a r hr N)
    packingDim E ≤ T ∧ (T < 0 → E = ∅) ∧
      (E.Nonempty → upperPartitionRate μ q (cubeCells a r hr) hq
        1 (by decide) (fun N _ => cubeCells_nonempty a r hr N)
          (fun N _ => cubeCells_measurableSet a r hr N) ≤
        ((q * α : ℝ) : EReal) - hausdorffDim E) := by
  dsimp only
  let E := exactLevelSet μ α (openCube a r hr) (openCube_isOpen a r hr)
  let L := lowerPartitionRate μ q (cubeCells a r hr) hq
    1 (by decide) (fun N _ => cubeCells_nonempty a r hr N)
      (fun N _ => cubeCells_measurableSet a r hr N)
  let U := upperPartitionRate μ q (cubeCells a r hr) hq
    1 (by decide) (fun N _ => cubeCells_nonempty a r hr N)
      (fun N _ => cubeCells_measurableSet a r hr N)
  change packingDim E ≤ ((q * α : ℝ) : EReal) - L ∧
    (((q * α : ℝ) : EReal) - L < 0 → E = ∅) ∧
    (E.Nonempty → U ≤ ((q * α : ℝ) : EReal) - hausdorffDim E)
  have hsub {x y : EReal} (t : ℝ) :
      x ≤ (t : EReal) - y ↔ x + y ≤ (t : EReal) :=
    EReal.le_sub_iff_add_le (Or.inr (EReal.coe_ne_bot t)) (Or.inr (EReal.coe_ne_top t))
  have happrox (t : ℝ) (ht : q * α < t) :
      packingDim E + L ≤ (t : EReal) ∧ U + hausdorffDim E ≤ (t : EReal) := by
    let ε := (t - q * α) / |q|
    have hqabs : 0 < |q| := abs_pos.2 hq
    have hε : 0 < ε := div_pos (sub_pos.2 ht) hqabs
    have htε : q * α + |q| * ε = t := by
      dsimp [ε]
      rw [mul_comm |q|, div_mul_cancel₀ _ hqabs.ne']
      ring
    obtain ⟨A, hA, C, hC, hC', G, hG, hbounds⟩ :=
      exists_triadic_cover_exactLevelSet (by omega) a hr μ α q hε
    change (⋃ k, G k) = E at hG
    rw [htε] at hbounds
    have hbox (k : ℕ) : upperBoxDim (G k) ≤ (t : EReal) - L :=
      upperBoxDim_le_sub_lowerPartitionRate μ hq (cubeCells a r hr) (by decide : 0 < 1)
        (fun N _ => cubeCells_nonempty a r hr N) (fun N _ => cubeCells_measurableSet a r hr N)
        hA hC hC' (hbounds k)
    have hhaus (k : ℕ) : U ≤ (t : EReal) - hausdorffDim (G k) :=
      upperPartitionRate_le_sub_hausdorffDim μ hq (cubeCells a r hr) (by decide : 0 < 1)
        (fun N _ => cubeCells_nonempty a r hr N) (fun N _ => cubeCells_measurableSet a r hr N)
        hA hC (hbounds k)
    constructor
    · apply (hsub t).1
      rw [← hG, packingDim_iUnion]
      exact iSup_le fun k => (packingDim_le_upperBoxDim _).trans (hbox k)
    · rw [← hG, hausdorffDim_iUnion, add_comm]
      apply (hsub t).1
      exact iSup_le fun k => (hsub t).2 (by rw [add_comm]; exact (hsub t).1 (hhaus k))
  have hPack : packingDim E ≤ ((q * α : ℝ) : EReal) - L := by
    apply (hsub _).2
    exact EReal.le_of_forall_lt_iff_le.1 fun t ht => (happrox t (EReal.coe_lt_coe_iff.1 ht)).1
  refine ⟨hPack, ?_, fun _ => ?_⟩
  · intro hneg
    exact not_nonempty_iff_eq_empty.1 fun hE => hneg.not_ge ((packingDim_nonneg hE).trans hPack)
  · apply (hsub _).2
    exact EReal.le_of_forall_lt_iff_le.1 fun t ht => (happrox t (EReal.coe_lt_coe_iff.1 ht)).2

end MatrixChaos.Provider
