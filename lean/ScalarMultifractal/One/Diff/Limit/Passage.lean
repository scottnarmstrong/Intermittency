module

public import AnomalousScaling.Frozen.Defs.latticePt
public import AnomalousScaling.Prelim.Pullback.Measurable
public import IntermittentField.Frozen.Defs.cellOf
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Split.Basic
import ScalarMultifractal.One.Pair.Failure
import ScalarMultifractal.One.Pair.Partition

/-! # The mass of the bad cells at zero viscosity (Section 14.2, Step 8)

Source: `sections/14b-one.tex:558-573`, for one realization of the shells. The masses of finitely many cells converge
along the sequence of viscosities, and a bad cell where the density does not drop is marked at all small viscosities of
the sequence. -/

public section

open MeasureTheory Filter Topology Set Homogenization
open AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Diff.Limit

variable {d : ℕ}

/-- The mass of the bad cells is at most the mass of the density event and the lower limit of the marked masses. -/
theorem measure_bad_le {τ : Measure (Vec d)}
    (hτ : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0) {L : ℤ} {ρ : ℕ → Measure (Vec d)}
    (hlim : ∀ p ∈ cellIndex d L (-2),
      Tendsto (fun m ↦ ρ m (cube (latticePt L p) L)) atTop (𝓝 (τ (cube (latticePt L p) L))))
    {Bad Dens : Set (Vec d)} (hBad : ∀ x y, cellOf L x = cellOf L y → x ∈ Bad → y ∈ Bad)
    (hDens : ∀ x y, cellOf L x = cellOf L y → x ∈ Dens → y ∈ Dens) {w : ℕ → (Fin d → ℤ) → ℝ≥0∞}
    (h : ∀ p ∈ cellIndex d L (-2), τ (cube (latticePt L p) L) ≠ 0 → latticePt L p ∈ Bad → latticePt L p ∉ Dens →
      ∀ᶠ m in atTop, 1 ≤ w m p) (hL : L ≤ -2) :
    τ (cube 0 (-2) ∩ Bad) ≤ τ (cube 0 (-2) ∩ Dens) + liminf (fun m ↦
      ∑ p ∈ (finite_cellIndex d L (-2)).toFinset, ρ m (cube (latticePt L p) L) * w m p) atTop := by
  classical
  have hc (p : Fin d → ℤ) : cellOf L (latticePt L p : Vec d) = p := gnsplit_cellOf_latticePt L p
  set Z := (finite_cellIndex d L (-2)).toFinset with hZ
  let P := Z.filter fun p ↦ τ (cube (latticePt L p) L) ≠ 0 ∧ latticePt L p ∈ Bad ∧ latticePt L p ∉ Dens
  have h1 : τ (cube 0 (-2) ∩ Bad) ≤ τ ((cube 0 (-2) ∩ Dens) ∪ ⋃ p ∈ P, cube (latticePt L p) L) := by
    refine measure_mono_ae ?_
    filter_upwards [Pair.ae_cellOf_eq_iff hτ, Pair.ae_measure_cube_ne_zero hτ] with x h2 h3 hx
    by_cases hD : x ∈ Dens
    · exact .inl ⟨hx.1, hD⟩
    exact .inr (mem_iUnion₂.2 ⟨cellOf L x, Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 (gndesc_cellOf_mem hL hx.1), h3 L, hBad _ _ (hc _).symm hx.2,
      fun h4 ↦ hD (hDens _ _ (hc _) h4)⟩, (h2 L _).1 rfl⟩)
  have h2 : ∑ p ∈ P, τ (cube (latticePt L p) L) ≤ liminf (fun m ↦
      ∑ p ∈ Z, ρ m (cube (latticePt L p) L) * w m p) atTop := by
    have h3 : Tendsto (fun m ↦ ∑ p ∈ P, ρ m (cube (latticePt L p) L)) atTop
        (𝓝 (∑ p ∈ P, τ (cube (latticePt L p) L))) := tendsto_finsetSum _ fun p hp ↦
      hlim p ((Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 hp).1)
    rw [← h3.liminf_eq]
    refine liminf_le_liminf ?_
    have h4 : ∀ᶠ m in atTop, ∀ p ∈ P, 1 ≤ w m p := P.eventually_all.2 fun p hp ↦ by
      obtain ⟨hp, h5, h6, h7⟩ := Finset.mem_filter.1 hp
      exact h p ((Set.Finite.mem_toFinset _).1 hp) h5 h6 h7
    filter_upwards [h4] with m hm
    exact (Finset.sum_le_sum fun p hp ↦ le_mul_of_one_le_right zero_le (hm p hp)).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
  exact h1.trans ((measure_union_le _ _).trans (add_le_add le_rfl ((measure_biUnion_finset_le _ _).trans h2)))

end ScalarMultifractal.One.Diff.Limit
