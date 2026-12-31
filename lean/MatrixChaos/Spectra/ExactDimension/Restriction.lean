module

public import MatrixChaos.Frozen.Defs.IsExactDimensional
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.upperDimP
public import Mathlib.MeasureTheory.Covering.Besicovitch
import MatrixChaos.Frozen.local_and_global_dimensions
import MatrixChaos.Common.Direction.BallRatio
import MatrixChaos.Common.Dimension.Hausdorff
import MatrixChaos.Common.Dimension.LowerBox

/-! # The Hausdorff and packing dimensions of a restricted exact-dimensional measure -/

public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace MatrixChaos

/-- Countable stability and the box bound compare Hausdorff and packing dimension. -/
theorem hausdorffDim_le_packingDim {X : Type*} [EMetricSpace X] (G : Set X) :
    hausdorffDim G ≤ packingDim G := by
  refine le_iInf fun T => le_iInf fun hT => ?_
  calc
    hausdorffDim G ≤ hausdorffDim (⋃ n, T n) := hausdorffDim_mono hT
    _ = ⨆ n, hausdorffDim (T n) := hausdorffDim_iUnion _
    _ ≤ ⨆ n, upperBoxDim (T n) := iSup_mono fun n =>
      (hausdorffDim_le_lowerBoxDim (T n)).trans liminf_le_limsup

/-- A Borel restriction of an exact-dimensional measure has the same local dimension
almost everywhere for the restriction. -/
theorem IsExactDimensional.restrict {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [ProperSpace X] [SecondCountableTopology X] [HasBesicovitchCovering X]
    {μ : Measure X} [IsLocallyFiniteMeasure μ] {s : ℝ} (h : IsExactDimensional μ s)
    {A : Set X} (hA : MeasurableSet A) : IsExactDimensional (μ.restrict A) s := by
  have heq := Direction.ae_localDim_withDensity (μ := μ) (f := A.indicator (1 : X → ℝ≥0∞))
    (Measurable.indicator (measurable_const (a := (1 : ℝ≥0∞))) hA) ENNReal.one_ne_top
    (fun x => indicator_le_self' (fun _ _ => bot_le) x)
  rw [withDensity_indicator_one hA] at heq
  filter_upwards [heq, ae_restrict_of_ae h] with x hx hs
  exact ⟨hx.1.trans hs.1, hx.2.trans hs.2⟩

/-- All four measure dimensions coincide for a nonzero finite exact-dimensional measure. -/
theorem IsExactDimensional.measureDimensions {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) (h : IsExactDimensional μ s) :
    lowerDimH μ hμ = (s : EReal) ∧ upperDimH μ hμ = (s : EReal) ∧
    lowerDimP μ hμ = (s : EReal) ∧ upperDimP μ hμ = (s : EReal) := by
  obtain ⟨hHaus, hPack⟩ := local_and_global_dimensions hμ hs
  have hH := hHaus (h.mono fun _ hx => hx.1.ge)
  obtain ⟨G, hG, hfull, hdim⟩ := hPack (h.mono fun _ hx => hx.2.le)
  have positive_of_full {T : Set X} (hT : MeasurableSet T) (hfull : μ Tᶜ = 0) : 0 < μ T := by
    have hu : μ univ ≠ 0 := fun hzero => hμ (Measure.measure_univ_eq_zero.mp hzero)
    have := measure_add_measure_compl hT (μ := μ)
    rw [hfull, add_zero] at this
    exact this ▸ pos_iff_ne_zero.2 hu
  have hHl : (s : EReal) ≤ lowerDimH μ hμ := by
    exact le_iInf fun T => le_iInf fun hT => le_iInf fun hp => hH T hT hp
  have hHu : lowerDimH μ hμ ≤ upperDimH μ hμ := by
    exact le_iInf fun T => le_iInf fun hT => le_iInf fun hf =>
      iInf_le_of_le T (iInf_le_of_le hT (iInf_le _ (positive_of_full hT hf)))
  have hPl : lowerDimH μ hμ ≤ lowerDimP μ hμ := by
    exact le_iInf fun T => le_iInf fun hT => le_iInf fun hp =>
      iInf_le_of_le T (iInf_le_of_le hT (iInf_le_of_le hp (hausdorffDim_le_packingDim T)))
  have hPu : upperDimH μ hμ ≤ upperDimP μ hμ := by
    exact le_iInf fun T => le_iInf fun hT => le_iInf fun hf =>
      iInf_le_of_le T (iInf_le_of_le hT (iInf_le_of_le hf (hausdorffDim_le_packingDim T)))
  have hPP : lowerDimP μ hμ ≤ upperDimP μ hμ := by
    exact le_iInf fun T => le_iInf fun hT => le_iInf fun hf =>
      iInf_le_of_le T (iInf_le_of_le hT (iInf_le _ (positive_of_full hT hf)))
  have hP : upperDimP μ hμ ≤ (s : EReal) :=
    iInf_le_of_le G (iInf_le_of_le hG (iInf_le_of_le hfull hdim))
  exact ⟨le_antisymm (hHu.trans (hPu.trans hP)) hHl,
    le_antisymm (hPu.trans hP) (hHl.trans hHu),
    le_antisymm (hPP.trans hP) (hHl.trans hPl),
    le_antisymm hP (hHl.trans (hHu.trans hPu))⟩

end MatrixChaos
