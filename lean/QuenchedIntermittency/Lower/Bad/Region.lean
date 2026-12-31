module

public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.latticePt
public import Mathlib.MeasureTheory.Measure.Basic
import AnomalousScaling.Model.Core.Facts
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import IntermittentField.Inviscid.Coarse.Geometry
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # The spatial union of bad base cells

Step 3 of Theorem 3.1 defines the bad region (`05-lower.tex:26`). Step 4 uses
Markov's inequality for its volume (`05-lower.tex:36`).
-/

@[expose] public section

open MeasureTheory Homogenization AnomalousScaling
open scoped Classical ENNReal

namespace QuenchedIntermittency

variable {d : ℕ}

/-- The interior region `Ω₀(U)` is the union of scale-`s` cells of `U` whose
sup-norm distance from its boundary is at least one cell side. -/
def lowInteriorRegion (U : Set (Vec d)) (s : ℤ) : Set (Vec d) :=
  ⋃ z : Fin d → ℤ, ⋃ (_ : latticePt s z ∈ U)
    (_ : ∀ x ∈ cube (latticePt s z) s, ∀ y ∈ frontier U, (3 : ℝ) ^ s ≤ dist x y),
    cube (latticePt s z) s

/-- The spatial bad region is the union of the scale-`L` cells with centres
in `Ω₀` for which the bad-cell event occurs. -/
def lowBadRegion {Ω : Type*} (L : ℤ) (Ω₀ : Set (Vec d))
    (bad : (Fin d → ℤ) → Set Ω) (ω : Ω) : Set (Vec d) :=
  ⋃ z : Fin d → ℤ, ⋃ (_ : latticePt L z ∈ Ω₀) (_ : ω ∈ bad z), cube (latticePt L z) L

/-- A base cell of `Ω₀` is contained in the spatial bad region exactly on
its bad-cell event. -/
theorem qilowB_cell_subset_bad_region_iff {Ω : Type*} (L : ℤ) {Ω₀ : Set (Vec d)}
    {z : Fin d → ℤ} (hz : latticePt L z ∈ Ω₀) (bad : (Fin d → ℤ) → Set Ω) (ω : Ω) :
    cube (latticePt L z) L ⊆ lowBadRegion L Ω₀ bad ω ↔ ω ∈ bad z := by
  constructor
  · intro h
    have hm := h (TwoLevel.twoRem_centre_mem_cube (latticePt L z) L)
    obtain ⟨z', hz'⟩ := Set.mem_iUnion.1 hm
    obtain ⟨_, hω, hx⟩ := Set.mem_iUnion₂.1 hz'
    have he : z = z' := by
      by_contra hn
      exact Set.disjoint_left.1 (IntermittentField.ivcoarse_cube_disjoint L hn)
        (TwoLevel.twoRem_centre_mem_cube (latticePt L z) L) hx
    simpa only [he] using hω
  · intro hω x hx
    exact Set.mem_iUnion.2 ⟨z, Set.mem_iUnion₂.2 ⟨hz, hω, hx⟩⟩

/-- Markov's inequality for the bad region. A uniform probability bound `q` on
the base cells yields the bound `q / a` for exceeding the fraction `a` of the
volume of `U`. The probabilities of distinct base cells need no independence. -/
theorem qilowB_bad_region_volume {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (ν : Measure (Vec d)) (L : ℤ) {Ω₀ U : Set (Vec d)}
    (hfin : {z : Fin d → ℤ | latticePt L z ∈ Ω₀}.Finite)
    (hU : ∀ z, latticePt L z ∈ Ω₀ → cube (latticePt L z) L ⊆ U)
    (hU₀ : ν U ≠ 0) (hUtop : ν U ≠ ⊤)
    (bad : (Fin d → ℤ) → Set Ω) (hbad : ∀ z, MeasurableSet (bad z))
    {q a : ℝ≥0∞} (hq : ∀ z, latticePt L z ∈ Ω₀ → μ (bad z) ≤ q)
    (ha₀ : a ≠ 0) (hatop : a ≠ ⊤) :
    μ {ω | a * ν U < ν (lowBadRegion L Ω₀ bad ω)} ≤ q / a := by
  let S := hfin.toFinset
  let P (z : Fin d → ℤ) := cube (latticePt L z) L
  let F (ω : Ω) := ∑ z ∈ S, (bad z).indicator (fun _ ↦ ν (P z)) ω
  have hdis : Set.PairwiseDisjoint Set.univ P := fun i _ j _ hij ↦
    IntermittentField.ivcoarse_cube_disjoint L hij
  have hmeas : ∀ z, MeasurableSet (P z) := fun z ↦ measurableSet_cube _ _
  have hF : Measurable F :=
    Finset.measurable_sum _ fun z _ ↦ measurable_const.indicator (hbad z)
  have hEq ω : ν (lowBadRegion L Ω₀ bad ω) = F ω := by
    have hu : lowBadRegion L Ω₀ bad ω = ⋃ z ∈ S.filter (fun z ↦ ω ∈ bad z), P z := by
      ext x
      simp only [lowBadRegion, Set.mem_iUnion, Finset.mem_filter, S, Set.Finite.mem_toFinset, P,
        Set.mem_ofPred_eq, exists_prop]
      tauto
    rw [hu, measure_biUnion_finset (fun i _ j _ hij ↦ hdis (Set.mem_univ i) (Set.mem_univ j) hij) (fun z _ ↦ hmeas z)]
    simp only [F, Finset.sum_filter, Set.indicator_apply]
  have hsum : ∑ z ∈ S, ν (P z) ≤ ν U := by
    rw [← measure_biUnion_finset (fun i _ j _ hij ↦ hdis (Set.mem_univ i) (Set.mem_univ j) hij) (fun z _ ↦ hmeas z)]
    exact measure_mono (Set.iUnion₂_subset fun z hz ↦ hU z (hfin.mem_toFinset.1 hz))
  have hi : ∫⁻ ω, F ω ∂μ ≤ q * ν U := by
    rw [lintegral_finsetSum _ (fun z _ ↦ measurable_const.indicator (hbad z))]
    calc
      _ ≤ ∑ z ∈ S, ν (P z) * q := Finset.sum_le_sum fun z hz ↦ by
        rw [lintegral_indicator_const (hbad z)]
        exact mul_le_mul_of_nonneg_left (hq z (hfin.mem_toFinset.1 hz)) bot_le
      _ ≤ _ := by
        rw [← Finset.sum_mul, mul_comm _ q]
        exact mul_le_mul_of_nonneg_left hsum bot_le
  calc
    _ ≤ μ {ω | a * ν U ≤ F ω} := measure_mono fun ω hω ↦ by
      change a * ν U < _ at hω
      rw [hEq ω] at hω
      exact hω.le
    _ ≤ (∫⁻ ω, F ω ∂μ) / (a * ν U) :=
      meas_ge_le_lintegral_div hF.aemeasurable (mul_ne_zero ha₀ hU₀) (ENNReal.mul_ne_top hatop hUtop)
    _ ≤ q / a := by
      refine (ENNReal.div_le_div_right hi _).trans_eq ?_
      rw [ENNReal.mul_div_mul_right _ _ hU₀ hUtop]

end QuenchedIntermittency
