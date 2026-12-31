module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.inviscidSolution
import AnomalousScaling.Model.CellPartition.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.Prelim.CountGeo.Paths
import AnomalousScaling.Prelim.Pullback.Measurable
import IntermittentField.Exponents.Projections.Face
import IntermittentField.Ext.Increments.Measurable
import IntermittentField.Inviscid.Cells.Bound
import IntermittentField.Inviscid.Limit.Solution
import ScalarMultifractal.Oscillation.Depth.CellSum
import ScalarMultifractal.Oscillation.Depth.GradBounds
import ScalarMultifractal.Oscillation.Depth.Moments

/-!
# The oscillation moment of the cells near a compact set

`sections/06-pressure.tex:111` (proof of Proposition 6.5(a)): `V(m, K)^p = ∑_{I ∩ K ≠ ∅} |I| 𝔼 (3^m osc_I u_ξ)^p`, the
sum over the cells `I` of scale `-m` of `D` which meet `K`, is `oscMoment M ξ p m K`. The oscillations are a.e.
measurable, and the maximum principle bounds `V(m, K)` by `√d 3^m`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02 AnomalousScaling IntermittentField
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace ScalarMultifractal.Oscillation.Recursion

variable {d : ℕ}

/-- The indices of the cells of scale `-m` of `D` which meet `K`. -/
@[expose] def cellsNear (m : ℕ) (K : Set (Vec d)) : Set (Fin d → ℤ) :=
  {y | y ∈ cellIndex d (-(m : ℤ)) 0 ∧ (cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) ∩ K).Nonempty}

theorem finite_cellsNear (m : ℕ) (K : Set (Vec d)) : (cellsNear m K).Finite :=
  (finite_cellIndex d _ 0).subset fun _ hy ↦ hy.1

theorem cellsNear_mono (m : ℕ) {K K' : Set (Vec d)} (h : K ⊆ K') : cellsNear m K ⊆ cellsNear m K' :=
  fun _ hy ↦ ⟨hy.1, hy.2.mono (Set.inter_subset_inter_right _ h)⟩

/-- `V(m, K)^p = ∑_{I ∩ K ≠ ∅} |I| 𝔼 (3^m osc_I u_ξ)^p`, the sum over the cells of scale `-m`. -/
@[expose] noncomputable def oscMoment [NeZero d] (M : ABKModel d) (ξ : Vec d) (p : ℝ) (m : ℕ) (K : Set (Vec d)) : ℝ≥0∞ :=
  ∑ᶠ y ∈ cellsNear m K, volume (cube (latticePt (-(m : ℤ)) y) (-(m : ℤ))) *
    ∫⁻ ω, (ENNReal.ofReal ((3 : ℝ) ^ m) *
      Metric.ediam (inviscidSolution 0 ξ ω '' cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)))) ^ p ∂M.P.toMeasure

theorem oscMoment_eq_sum [NeZero d] (M : ABKModel d) (ξ : Vec d) (p : ℝ) (m : ℕ) (K : Set (Vec d)) :
    oscMoment M ξ p m K = ∑ y ∈ (finite_cellsNear m K).toFinset, volume (cube (latticePt (-(m : ℤ)) y) (-(m : ℤ))) *
      ∫⁻ ω, (ENNReal.ofReal ((3 : ℝ) ^ m) *
        Metric.ediam (inviscidSolution 0 ξ ω '' cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)))) ^ p ∂M.P.toMeasure :=
  finsum_mem_eq_finite_toFinset_sum _ _

/-- A cell of scale `-m` of `D` lies in `D`. -/
theorem cell_subset_unit {m : ℕ} {y : Fin d → ℤ} (hy : y ∈ cellIndex d (-(m : ℤ)) 0) :
    cube (latticePt (-(m : ℤ)) y) (-(m : ℤ)) ⊆ cube 0 0 := by
  have := (cube_cellPartition (show -(m : ℤ) ≤ 0 by omega) (0 : Vec d)).2.1 y hy
  rwa [zero_add] at this

/-- The oscillation of a random continuous function on a set is a.e. measurable. -/
private theorem aemeasurable_ediam_image {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {u : Ω → Vec d → ℝ}
    (hc : ∀ ω, Continuous (u ω)) (hm : ∀ x, AEMeasurable (fun ω ↦ u ω x) μ) (U : Set (Vec d)) :
    AEMeasurable (fun ω ↦ Metric.ediam (u ω '' U)) μ := by
  obtain ⟨t, htU, ht, hUt⟩ := (TopologicalSpace.IsSeparable.of_separableSpace U).exists_countable_dense_subset
  have h (ω : Ω) : Metric.ediam (u ω '' U) = ⨆ x ∈ t, ⨆ y ∈ t, edist (u ω x) (u ω y) := by
    refine le_antisymm ?_ ?_
    · refine (Metric.ediam_mono ((Set.image_mono hUt).trans (image_closure_subset_closure_image (hc ω)))).trans ?_
      rw [Metric.ediam_closure, Metric.ediam_image_le_iff]
      exact fun x hx y hy ↦ le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
    · exact iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦ Metric.edist_le_ediam_of_mem ⟨x, htU hx, rfl⟩ ⟨y, htU hy, rfl⟩
  simp only [h]
  exact AEMeasurable.biSup _ ht fun x _ ↦ AEMeasurable.biSup _ ht fun y _ ↦ (hm x).edist (hm y)

/-- The oscillations of `u_ξ` are a.e. measurable. -/
theorem exists_aemeasurable_ediam (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ (ξ : Vec d) (U : Set (Vec d)),
        AEMeasurable (fun ω ↦ Metric.ediam (inviscidSolution 0 ξ ω '' U)) M.P.toMeasure := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := ivlim_ae_existsUnique d hd cstar hc
  obtain ⟨γ₂, hγ₂, H₂⟩ := ivlim_ae_inviscidSolution d hd cstar hc
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun γ hγ hle M hM hrot ξ U ↦ ?_⟩
  obtain ⟨α, -, H₂⟩ := H₂ γ hγ (hle.trans (min_le_right _ _))
  obtain ⟨W, hW, hWu, -⟩ := inc_exists_measurable_solution
    ((H₁ γ hγ (hle.trans (min_le_left _ _)) M hM hrot).mono fun _ h ↦ h 0) ((H₂ M hM hrot).2.mono fun _ h ↦ h 0)
  refine aemeasurable_ediam_image (fun ω ↦ continuous_inviscidSolution 0 ξ ω) (fun x ↦ ?_) U
  exact ⟨fun ω ↦ W ω ξ x, hW.comp (g := fun z ↦ W z.1 z.2.1 z.2.2) (measurable_id.prodMk (measurable_const (a := (ξ, x)))),
    hWu.mono fun ω h ↦ (congrFun (h ξ) x).symm⟩

/-- **The maximum principle**: `V(m, K) ≤ √d 3^m` for every `m` and `K`. -/
theorem exists_oscMoment_crude (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ξ : Vec d, vecNorm ξ = 1 → ∀ p : ℝ, 1 ≤ p → ∀ (m : ℕ) (K : Set (Vec d)),
        oscMoment M ξ p m K ^ (1 / p) ≤ ENNReal.ofReal (√d * 3 ^ m) := by
  obtain ⟨γ₀, hγ₀, H⟩ := ivlim_ae_inviscidSolution d hd cstar hc
  refine ⟨γ₀, hγ₀, fun γ hγ hle M hM hrot ξ hξ p hp m K ↦ ?_⟩
  obtain ⟨α, -, H⟩ := H γ hγ hle
  rw [oscMoment_eq_sum]
  refine (Depth.rpow_sum_lintegral_le_of_le M.P.toMeasure (Depth.sum_volume_cells_le_one m fun y hy ↦
    ((finite_cellsNear m K).mem_toFinset.1 hy).1) (zero_lt_one.trans_le hp) (H := fun _ ↦ 1)
    (t := ENNReal.ofReal (√d * 3 ^ m)) ENNReal.ofReal_ne_top fun y hy ↦ ?_).trans (by simp)
  filter_upwards [(H M hM hrot).1] with ω hω
  have h := Depth.osc_le_of_abs_le (ivcells_sup_le (hω 0 ξ).1) m
    (cell_subset_unit ((finite_cellsNear m K).mem_toFinset.1 hy).1)
  rw [hξ] at h
  exact h.trans_eq (by rw [mul_one]; ring_nf)

end ScalarMultifractal.Oscillation.Recursion
