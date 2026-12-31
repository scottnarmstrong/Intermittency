module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import MatrixChaos.Frozen.Defs.hausdorffDim
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.packingDim
public import MatrixChaos.Frozen.Defs.upperLocalDim
import MatrixChaos.Common.Dimension.Box
import MatrixChaos.Frozen.local_and_global_dimensions
import MatrixChaos.Spectra.ExactDimension.Restriction

/-! # Local and global dimensions (Lemma 5.1)

Source: `sections/05-dimension.tex:9-21`. This is *Matrix multiplicative chaos*'s
`local_and_global_dimensions`, with the set of (2) intersected with `K`, and *Matrix multiplicative chaos*'s
`hausdorffDim_le_packingDim`. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.Provider

/-- Lemma 5.1 (local and global dimensions, `05-dimension.tex:9–15`). Let `μ` be a nonzero finite Borel
measure carried by a bounded Borel set `K ⊆ ℝ^d`, and `0 ≤ α ≤ β ≤ d`. (1) If `dim_loc(μ, ·) ≥ α` `μ`-almost
everywhere, every Borel `E` with `μ(E) > 0` has `dim_H E ≥ α`. (2) If `Dim_loc(μ, ·) ≤ β` `μ`-almost
everywhere, there is a Borel `E ⊆ K` with `μ(K ∖ E) = 0` and `dim_H E ≤ dim_P E ≤ β`. -/
theorem localDim_dims (d : ℕ) (μ : Measure (Vec d)) [IsFiniteMeasure μ] (K : Set (Vec d))
    (hK : MeasurableSet K) (hKb : Bornology.IsBounded K) (hμK : μ Kᶜ = 0) (hμ : μ ≠ 0)
    (α β : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ d) :
    ((∀ᵐ x ∂μ, (α : EReal) ≤ lowerLocalDim μ x) →
      ∀ E : Set (Vec d), MeasurableSet E → 0 < μ E → (α : EReal) ≤ hausdorffDim E) ∧
    ((∀ᵐ x ∂μ, upperLocalDim μ x ≤ β) →
      ∃ E ⊆ K, MeasurableSet E ∧ μ (K \ E) = 0 ∧ hausdorffDim E ≤ packingDim E ∧
        packingDim E ≤ β) := by
  -- That `K` is bounded and carries `μ`, and `β ≤ d`, are not needed.
  have := And.intro hKb (And.intro hμK hβ)
  refine ⟨(local_and_global_dimensions hμ hα).1, fun h ↦ ?_⟩
  obtain ⟨G, hG, hμG, hdim⟩ := (local_and_global_dimensions hμ (hα.trans hαβ)).2 h
  refine ⟨K ∩ G, Set.inter_subset_left, hK.inter hG, ?_, hausdorffDim_le_packingDim _,
    (packingDim_mono Set.inter_subset_right).trans hdim⟩
  rw [Set.sdiff_self_inter]
  exact measure_mono_null (Set.sdiff_subset_compl K G) hμG

end ScalarMultifractal.Provider
