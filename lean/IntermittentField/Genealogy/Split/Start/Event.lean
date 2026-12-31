module

public import IntermittentField.Genealogy.Descent.Strip
public import IntermittentField.Frozen.Defs.cellOf
import IntermittentField.Genealogy.Config.Cells
import IntermittentField.Genealogy.Split.Start.Dens

/-! # The event 𝓔 of Step 4 of Lemma 9.2 (`06:86`)

`gnsplitClassEvent cl t r` is the set of starting points `u` for which, for every class (the marks with the same label
`cl i`), the points `x_i = u + r_i` lie in one cell of scale `t - 2` (`t = s_*`). It is measurable, and
`P[𝓔ᶜ] ≤ Σ_{i ∼ j} d K ‖r_i - r_j‖ 3^{-(t-2)}` by (e.gen.strip) (`gndesc_strip_ae`). -/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open scoped ENNReal

namespace IntermittentField

variable {d k : ℕ} {ι : Type*}

/-- The event 𝓔: the points of each class lie in one cell of scale `t - 2`. -/
@[expose] def gnsplitClassEvent (cl : Fin k → ι) (t : ℤ) (r : Fin k → Vec d) : Set (Vec d) :=
  {u | ∀ i j, cl i = cl j → cellOf (t - 2) (u + r i) = cellOf (t - 2) (u + r j)}

/-- 𝓔 is measurable. -/
theorem measurableSet_gnsplitClassEvent (cl : Fin k → ι) (t : ℤ) (r : Fin k → Vec d) :
    MeasurableSet (gnsplitClassEvent cl t r) := by
  simp only [gnsplitClassEvent, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun h ↦ ?_
  exact measurableSet_eq_fun ((gnsplit_measurable_cellOf _).comp (measurable_id.add_const _))
      ((gnsplit_measurable_cellOf _).comp (measurable_id.add_const _))

/-- (e.gen.strip) for the classes: `μ[𝓔ᶜ] ≤ Σ_{cl i = cl j} d K ‖r_i - r_j‖ 3^{-(t-2)}`, for `U ∼ μ` with density
at most `K |□_{m-2}|⁻¹` and `U + r_i ∈ □_{m-2}` a.s., `t ≤ m`. -/
theorem gnsplit_event_compl_le [DecidableEq ι] [Fintype ι] (cl : Fin k → ι) {μ : Measure (Vec d)} {K : ℝ} (hK : 0 ≤ K)
    {m t : ℤ} (ht : t ≤ m)
    (hdens : μ ≤ (ENNReal.ofReal K / volume (cube (0 : Vec d) (m - 2))) • volume.restrict (cube (0 : Vec d) (m - 2)))
    (r : Fin k → Vec d) (hr : ∀ i, ∀ᵐ u ∂μ, u + r i ∈ cube (0 : Vec d) (m - 2)) :
    μ (gnsplitClassEvent cl t r)ᶜ ≤ ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ cl i = cl j),
      ENNReal.ofReal (d * K * ‖r i - r j‖ * (3 : ℝ) ^ (-(t - 2))) := by
  have hc : (gnsplitClassEvent cl t r)ᶜ ⊆ ⋃ i, ⋃ j ∈ Finset.univ.filter (fun j ↦ cl i = cl j),
      {u | cellOf (t - 2) (u + r j) ≠ cellOf (t - 2) (u + r j + (r i - r j))} := fun u hu ↦ by
    simp only [gnsplitClassEvent, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hu
    obtain ⟨i, j, hij, hne⟩ := hu
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨i, j, hij, by simpa [add_assoc] using Ne.symm hne⟩
  refine (measure_mono hc).trans ((measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
  refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hμj : μ.map (· + r j) ≤ (ENNReal.ofReal K / volume (cube (0 : Vec d) (m - 2))) •
      volume.restrict (cube (0 : Vec d) (m - 2)) := gnsplit_map_add_dens hdens _ (hr j)
  have := gndesc_strip_ae (P := μ) (x := fun u ↦ u + r j) (measurable_add_const _).aemeasurable hK
    (by omega : t - 2 ≤ m - 2) hμj (r i - r j) (by
      filter_upwards [hr i] with u hu using by simpa using hu)
  exact this

/-- `P[𝓔ᶜ] → 0` (`06:86`) if `d K ‖r_i - r_j‖ 3^{-(t-2)} → 0` for the pairs of one class. -/
theorem gnsplit_event_compl_tendsto [DecidableEq ι] [Fintype ι] (cl : Fin k → ι) {μ : ℕ → Measure (Vec d)} {K : ℝ}
    (hK : 0 ≤ K) {m t : ℕ → ℤ} (ht : ∀ N, t N ≤ m N)
    (hdens : ∀ N, μ N ≤ (ENNReal.ofReal K / volume (cube (0 : Vec d) (m N - 2))) •
      volume.restrict (cube (0 : Vec d) (m N - 2)))
    (r : ℕ → Fin k → Vec d) (hr : ∀ N i, ∀ᵐ u ∂μ N, u + r N i ∈ cube (0 : Vec d) (m N - 2))
    (hlim : ∀ i j, cl i = cl j →
      Tendsto (fun N ↦ d * K * ‖r N i - r N j‖ * (3 : ℝ) ^ (-(t N - 2))) atTop (𝓝 0)) :
    Tendsto (fun N ↦ μ N (gnsplitClassEvent cl (t N) (r N))ᶜ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
    (fun N ↦ gnsplit_event_compl_le cl hK (ht N) (hdens N) (r N) (hr N))
  have := tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun i _ ↦
    tendsto_finsetSum (Finset.univ.filter fun j ↦ cl i = cl j) fun j hj ↦
      ENNReal.tendsto_ofReal (hlim i j (Finset.mem_filter.1 hj).2)
  simpa using this

end IntermittentField
