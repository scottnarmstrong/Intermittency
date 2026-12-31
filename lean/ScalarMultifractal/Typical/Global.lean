module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import MatrixChaos.Frozen.Defs.upperLocalDim
public import Mathlib.MeasureTheory.Function.EssSup
import MatrixChaos.Common.Dimension.Box
import MatrixChaos.Common.Dimension.Hausdorff
import ScalarMultifractal.One.Blocks.DimMeasurable
import ScalarMultifractal.Typical.Dimensions

/-! # Local and global dimensions (Lemma 10.1)

Source: `sections/10-typical.tex:12-27`. Part (c) for the Hausdorff and for the packing dimensions is one argument: it uses
only (a), (b), the monotonicity of the dimension and the measurability of the local dimension. -/

public section

open MeasureTheory Filter Topology Homogenization
open AnomalousScaling MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal

namespace Typical

/-- Lemma 10.1(c) for a set function `D` and a local dimension `f` with the properties (a) and (b). -/
private theorem iInf_dim_eq {X : Type*} [MeasurableSpace X] {μ : Measure X} {D : Set X → EReal} {f : X → EReal}
    (hf : Measurable f) (hD : Monotone D) (ha : ∀ t : ℝ, D {x | f x ≤ t} ≤ t)
    (hb : ∀ (t : ℝ) (E : Set X), MeasurableSet E → 0 < μ E → (∀ᵐ x ∂μ, x ∈ E → (t : EReal) ≤ f x) → (t : EReal) ≤ D E) :
    (⨅ (G : Set X) (_ : MeasurableSet G) (_ : 0 < μ G), D G) = essInf f μ ∧
      (⨅ (G : Set X) (_ : MeasurableSet G) (_ : μ Gᶜ = 0), D G) = essSup f μ := by
  have hm (t : EReal) : MeasurableSet {x | f x ≤ t} := measurableSet_le hf measurable_const
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · refine EReal.le_of_forall_lt_iff_le.1 fun t ht ↦ (iInf₂_le_of_le _ (hm t) (iInf_le _ ?_)).trans (ha t)
    refine pos_iff_ne_zero.2 fun h0 ↦ ht.not_ge (le_essInf_of_ae_le _ ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx using (not_le.1 hx).le
  · refine le_iInf fun G ↦ le_iInf fun hG ↦ le_iInf fun hpos ↦ EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ ?_
    exact hb t G hG hpos ((ae_lt_of_lt_essInf ht).mono fun _ hx _ ↦ hx.le)
  · refine EReal.le_of_forall_lt_iff_le.1 fun t ht ↦ (iInf₂_le_of_le _ (hm t) (iInf_le _ ?_)).trans (ha t)
    exact mem_ae_iff.1 ((ae_lt_of_essSup_lt ht).mono fun _ hx ↦ hx.le)
  · refine le_iInf fun G ↦ le_iInf fun hG ↦ le_iInf fun h0 ↦ EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ ?_
    have hS : MeasurableSet {x | (t : EReal) ≤ f x} := measurableSet_le measurable_const hf
    refine (hb t (G ∩ {x | (t : EReal) ≤ f x}) (hG.inter hS) ?_ (ae_of_all _ fun x hx ↦ hx.2)).trans
      (hD Set.inter_subset_left)
    refine pos_iff_ne_zero.2 fun h ↦ ht.not_ge (essSup_le_of_ae_le _ ?_)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h, measure_eq_zero_iff_ae_notMem.1 h0] with x h1 h2
    exact (not_le.1 fun h3 ↦ h1 ⟨not_not.1 h2, h3⟩).le

end Typical

open Typical

/-- Lemma 10.1 (local and global dimensions, `10-typical.tex:12–27`). Let `μ` be a nonzero finite Borel measure on
`ℝ^d` with bounded support (carried by a bounded set `K`). (a) For `t ∈ ℝ`, `dim_H {dim_loc(μ, ·) ≤ t} ≤ t` and
`dim_P {Dim_loc(μ, ·) ≤ t} ≤ t`. (b) If `E` is Borel, `μ(E) > 0` and `Dim_loc(μ, x) ≥ t` for `μ`-a.e. `x ∈ E`, then
`dim_P E ≥ t`. (c) The lower and upper Hausdorff dimensions of `μ` are the essential infimum and supremum of
`dim_loc(μ, ·)`, and the packing ones those of `Dim_loc(μ, ·)`. -/
theorem localDim_globalDims (d : ℕ) (μ : Measure (Vec d)) [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    (K : Set (Vec d)) (hKb : Bornology.IsBounded K) (hμK : μ Kᶜ = 0) :
    (∀ t : ℝ, hausdorffDim {x | lowerLocalDim μ x ≤ t} ≤ t ∧
      packingDim {x | upperLocalDim μ x ≤ t} ≤ t) ∧
    (∀ (t : ℝ) (E : Set (Vec d)), MeasurableSet E → 0 < μ E →
      (∀ᵐ x ∂μ, x ∈ E → (t : EReal) ≤ upperLocalDim μ x) → (t : EReal) ≤ packingDim E) ∧
    lowerDimH μ hμ = essInf (lowerLocalDim μ) μ ∧ upperDimH μ hμ = essSup (lowerLocalDim μ) μ ∧
    lowerDimP μ hμ = essInf (upperLocalDim μ) μ ∧ upperDimP μ hμ = essSup (upperLocalDim μ) μ := by
  -- That a bounded set `K` carries `μ` is not needed.
  have := And.intro hKb hμK
  have hm := (One.Blocks.measurable_localDim (κ := fun _ : Unit ↦ μ) (fun _ ↦ inferInstance) measurable_const).comp
    (measurable_prodMk_left (x := ()))
  have hb (t : ℝ) (E : Set (Vec d)) (_ : MeasurableSet E) (hpos : 0 < μ E)
    (h : ∀ᵐ x ∂μ, x ∈ E → (t : EReal) ≤ upperLocalDim μ x) := le_packingDim_of_ae hpos h
  have hH := iInf_dim_eq (μ := μ) (f := lowerLocalDim μ) hm.fst (fun _ _ h ↦ hausdorffDim_mono h)
    hausdorffDim_lowerLocalDim_le fun _ _ hE hpos h ↦ le_hausdorffDim_of_ae hE hpos h
  have hP := iInf_dim_eq (μ := μ) (f := upperLocalDim μ) hm.snd (fun _ _ h ↦ packingDim_mono h)
    packingDim_upperLocalDim_le hb
  exact ⟨fun t ↦ ⟨hausdorffDim_lowerLocalDim_le t, packingDim_upperLocalDim_le t⟩, hb, hH.1, hH.2, hP.1, hP.2⟩

end ScalarMultifractal
