module

public import AnomalousScaling.Frozen.Defs.cube
public import ScalarMultifractal.One.Blocks.Restrict
public import ScalarMultifractal.One.Doubling.Limit
import AnomalousScaling.Model.Core.Facts
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import ScalarMultifractal.Dimension.Measures.Domination
import ScalarMultifractal.One.Pair.CellDim
import ScalarMultifractal.One.Pair.Similarity

/-! # The local dimensions on a doubling cell (Section 14.1, Step 6f)

Source: `sections/14b-one.tex:209-215`. If `τ(E ∩ I) ≤ c τ̃(E) + e` for all Borel sets `E`, then `τ` is
absolutely continuous with respect to `τ̃` on `I` up to a set of mass `e`, and there the local dimensions
of `τ` are those of `τ̃`. This treats the parts (a) and (b) of the conclusion at once, without the
dimensions of sets. -/

public section

open MeasureTheory Filter Topology Set Homogenization
open AnomalousScaling MatrixChaos
open scoped ENNReal NNReal

namespace ScalarMultifractal.One.Doubling

open Blocks

variable {d : ℕ}

/-- Two finite measures have the same local dimensions almost everywhere for the absolutely continuous
part of the one with respect to the other. -/
theorem exists_localDims_eq (τ ρ : Measure (Vec d)) [IsFiniteMeasure τ] [IsFiniteMeasure ρ] :
    ∃ N : Set (Vec d), MeasurableSet N ∧ ρ N = 0 ∧ ∀ E : Set (Vec d), MeasurableSet E →
      ρ {x ∈ E | localDims τ x = localDims ρ x} = 0 → τ (E \ N) = 0 := by
  obtain ⟨N, hN, hsing, hρN⟩ := Measure.mutuallySingular_singularPart τ ρ
  refine ⟨Nᶜ, hN.compl, hρN, fun E hE h0 ↦ ?_⟩
  let f := τ.rnDeriv ρ
  have hf : Measurable f := Measure.measurable_rnDeriv τ ρ
  have hg : Measurable fun x ↦ min (f x) 1 := hf.min measurable_const
  let κ := ρ.withDensity fun x ↦ min (f x) 1
  have hκρ : κ ≤ ρ := (withDensity_mono (ae_of_all _ fun x ↦ min_le_right _ _)).trans_eq withDensity_one
  have hκτ : κ ≤ τ := (withDensity_mono (ae_of_all _ fun x ↦ min_le_left _ _)).trans
    (Measure.withDensity_rnDeriv_le τ ρ)
  have hκE : κ E = 0 := by
    refine measure_mono_null_ae ?_ (Measure.absolutelyContinuous_of_le hκρ h0)
    filter_upwards [Dimension.Measures.ae_localDim_eq_of_le hκρ,
      Dimension.Measures.ae_localDim_eq_of_le hκτ] with x h1 h2 hx
    exact ⟨hx, Prod.ext (h2.1.symm.trans h1.1) (h2.2.symm.trans h1.2)⟩
  have hfE : ρ.withDensity f E = 0 := by
    rw [withDensity_apply _ hE, lintegral_eq_zero_iff hg] at hκE
    rw [withDensity_apply _ hE, lintegral_eq_zero_iff hf]
    filter_upwards [hκE] with x hx
    rcases min_eq_iff.1 (show min (f x) 1 = 0 from hx) with h | h
    · exact h.1
    · exact absurd h.1 one_ne_zero
  rw [sdiff_compl]
  have : τ.HaveLebesgueDecomposition ρ := Measure.haveLebesgueDecomposition_of_sigmaFinite τ ρ
  have hadd := congrArg (fun m : Measure (Vec d) ↦ m (E ∩ N)) (τ.haveLebesgueDecomposition_add ρ)
  refine hadd.trans ?_
  rw [Measure.add_apply]
  exact add_eq_zero.2 ⟨measure_mono_null inter_subset_right hsing, measure_mono_null inter_subset_left hfE⟩

/-- **The local dimensions on a good cell.** If the local dimensions of `τ'` are in `S` almost everywhere
on `A_*` and `τ` is dominated on the cell `Ψ(A_*)` by the image of `τ'` up to the mass `e`, then the local
dimensions of `τ` are in `S` on the cell up to the mass `e`. -/
theorem measureReal_localDims_le {τ τ' : Measure (Vec d)} [IsFiniteMeasure τ] [IsFiniteMeasure τ']
    {S : Set (EReal × EReal)} (hS : MeasurableSet S) {x : Vec d} {l : ℤ}
    (hτ' : τ' (cube 0 (-2) ∩ localDims τ' ⁻¹' Sᶜ) = 0) {c e : ℝ}
    (h : ∀ E : Set (Vec d), MeasurableSet E →
      τ.real (E ∩ cube x l) ≤ c * τ'.real (zoom x (l + 2) ⁻¹' E) + e) :
    τ.real (cube x l ∩ localDims τ ⁻¹' Sᶜ) ≤ e := by
  have hz := (continuous_zoom x (l + 2)).measurable
  have hr : (0 : ℝ) < 3 ^ (l + 2) := by positivity
  let ρ := τ'.map (zoom x (l + 2))
  have hdim (z : Vec d) : localDims ρ (zoom x (l + 2) z) = localDims τ' z := by
    have := Pair.localDim_map_of_dist (μ := τ') hz hr (fun z z' ↦ by
      rw [zoom, zoom, dist_add_left, dist_smul₀, Real.norm_of_nonneg hr.le]) z
    exact Prod.ext this.1 this.2
  have hE : MeasurableSet (cube x l ∩ localDims τ ⁻¹' Sᶜ) :=
    (measurableSet_cube x l).inter (Pair.measurable_localDims τ hS.compl)
  have hEρ : MeasurableSet (cube x l ∩ localDims ρ ⁻¹' Sᶜ) :=
    (measurableSet_cube x l).inter (Pair.measurable_localDims ρ hS.compl)
  obtain ⟨N, hN, hρN, H⟩ := exists_localDims_eq τ ρ
  have h0 : τ ((cube x l ∩ localDims τ ⁻¹' Sᶜ) \ N) = 0 := by
    refine H _ hE (measure_mono_null (t := cube x l ∩ localDims ρ ⁻¹' Sᶜ) (fun y hy ↦ ?_) ?_)
    · refine ⟨hy.1.1, ?_⟩
      have := hy.1.2
      rwa [mem_preimage, hy.2] at this
    · rw [Measure.map_apply hz hEρ]
      refine measure_mono_null (t := cube 0 (-2) ∩ localDims τ' ⁻¹' Sᶜ) (fun z hz ↦ ⟨?_, ?_⟩) hτ'
      · have h1 : zoom x (l + 2) z ∈ cube x l := hz.1
        rw [mem_cube_iff_norm_sub_lt, zoom, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le] at h1
        rw [mem_cube_iff_norm_sub_lt, sub_zero]
        have h2 : (3 : ℝ) ^ l = 3 ^ (l + 2) * 3 ^ (-2 : ℤ) := by rw [← zpow_add₀ three_ne_zero]; congr 1; ring
        rw [h2] at h1
        nlinarith
      · have h1 : localDims ρ (zoom x (l + 2) z) ∈ Sᶜ := hz.2
        rwa [hdim] at h1
  have h1 := h N hN
  rw [← map_measureReal_apply hz hN, measureReal_def (μ := τ'.map _), hρN, ENNReal.toReal_zero, mul_zero,
    zero_add] at h1
  refine le_trans ?_ h1
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  calc τ (cube x l ∩ localDims τ ⁻¹' Sᶜ) ≤ τ ((cube x l ∩ localDims τ ⁻¹' Sᶜ) \ N ∪ N ∩ cube x l) :=
        measure_mono fun y hy ↦ by
          by_cases hyN : y ∈ N
          · exact Or.inr ⟨hyN, hy.1⟩
          · exact Or.inl ⟨hy, hyN⟩
    _ ≤ _ := (measure_union_le _ _).trans_eq (by rw [h0, zero_add])

end ScalarMultifractal.One.Doubling
