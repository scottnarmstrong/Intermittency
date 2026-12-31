module

public import QuenchedIntermittency.Lower.Bad.Region
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import AnomalousScaling.Model.Core.Facts
import IntermittentField.Inviscid.Coarse.Geometry

/-! # Energy in the bad region

Step 4 of Theorem 3.1 applies the small-cube estimate to the disjoint
bad base cells, using the bound on their total volume. -/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped ENNReal Pointwise

namespace QuenchedIntermittency

/-- A common bound on the integral over each bad cell can be summed
using the volume of their union. Here `E` is the bound per unit volume. -/
theorem qilowC_bad_region_energy {d : ℕ} {Ω : Type*} (L : ℤ)
    {Ω₀ U : Set (Vec d)} (hfin : {z : Fin d → ℤ | latticePt L z ∈ Ω₀}.Finite)
    (bad : (Fin d → ℤ) → Set Ω) (ω : Ω) (f : Vec d → ℝ)
    {E a : ℝ} (hE : 0 ≤ E) (ha : 0 ≤ a) (hU : volume U ≠ ⊤)
    (hvol : volume (lowBadRegion L Ω₀ bad ω) ≤ ENNReal.ofReal a * volume U)
    (hcell : ∀ z, latticePt L z ∈ Ω₀ → ω ∈ bad z →
      IntegrableOn f (cube (latticePt L z) L) ∧
        ∫ x in cube (latticePt L z) L, f x ≤ E * volume.real (cube (latticePt L z) L)) :
    IntegrableOn f (lowBadRegion L Ω₀ bad ω) ∧
      ∫ x in lowBadRegion L Ω₀ bad ω, f x ≤ E * a * volume.real U := by
  let I := {z : Fin d → ℤ | latticePt L z ∈ Ω₀ ∧ ω ∈ bad z}
  let : Fintype I := (hfin.subset fun _ hz ↦ hz.1).fintype
  let C (z : I) := cube (latticePt L z.1) L
  have hregion : lowBadRegion L Ω₀ bad ω = ⋃ z : I, C z := by
    ext x
    simp only [lowBadRegion, Set.mem_iUnion, exists_prop, SetCoe.exists, Set.mem_ofPred_eq, I, C]
    exact ⟨fun ⟨z, hz, hb, hx⟩ ↦ ⟨z, ⟨hz, hb⟩, hx⟩, fun ⟨z, ⟨hz, hb⟩, hx⟩ ↦ ⟨z, hz, hb, hx⟩⟩
  have hdis : Pairwise (fun i j : I ↦ Disjoint (C i) (C j)) := fun i j hij ↦
    IntermittentField.ivcoarse_cube_disjoint L (fun hij' ↦ hij (Subtype.ext hij'))
  have hm (i : I) : MeasurableSet (C i) := measurableSet_cube _ _
  have hi (i : I) : IntegrableOn f (C i) := (hcell i.1 i.2.1 i.2.2).1
  have hv : volume.real (⋃ z : I, C z) = ∑ z : I, volume.real (C z) := by
    rw [measureReal_def, measure_iUnion hdis hm, tsum_fintype, ENNReal.toReal_sum]
    · rfl
    · exact fun z _ ↦ (volume_cube_lt_top (latticePt L z.1) L).ne
  have hvr : volume.real (⋃ z : I, C z) ≤ a * volume.real U := by
    rw [← hregion, measureReal_def]
    have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU) hvol
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at H
  rw [hregion]
  refine ⟨integrableOn_finite_iUnion.2 hi, ?_⟩
  rw [integral_iUnion_fintype hm hdis hi]
  calc
    _ ≤ ∑ z : I, E * volume.real (C z) := Finset.sum_le_sum fun z _ ↦ (hcell z.1 z.2.1 z.2.2).2
    _ = E * volume.real (⋃ z : I, C z) := by rw [← Finset.mul_sum, hv]
    _ ≤ E * a * volume.real U := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hvr hE

end QuenchedIntermittency
