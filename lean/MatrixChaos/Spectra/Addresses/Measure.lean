module

public import MatrixChaos.Spectra.Addresses.Intervals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Topology.MetricSpace.Cauchy

/-! # The image of the address law

The sampled point is the limit of the centers of the sampled cells. Ball masses of
the image measure are bounded by cylinder masses, including at shared faces.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra.Addresses

variable {ι : ℕ → Type*} {b : ℕ} [NeZero b] [Unique (ι 0)]
variable {children : ∀ n, ι n × Fin b ≃ ι (n + 1)} {mass : ∀ n, ι n → ℝ≥0}
variable (consistent : ∀ n i, ∑ j, mass (n + 1) (children n (i, j)) = mass n i)
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable (center : ∀ n, ι n → X)

/-- The limit of the centers along a sampled address. -/
noncomputable def addressPoint (t : Ico (0 : ℝ) (mass 0 default : ℝ)) : X :=
  haveI : Nonempty X := ⟨center 0 default⟩
  limUnder atTop fun n => center n (addressIndex consistent n t)

/-- The pushforward of the interval law to the space containing the cells. -/
noncomputable def addressMeasure : Measure X :=
  (addressVolume (mass 0 default)).map (addressPoint consistent center)

variable {consistent center}
variable {cell : ∀ n, ι n → Set X} {diam : ℕ → ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
theorem tendsto_addressPoint_and_mem [CompleteSpace X]
    (closed : ∀ n i, IsClosed (cell n i))
    (nested : ∀ n i j, cell (n + 1) (children n (i, j)) ⊆ cell n i)
    (center_mem : ∀ n i, center n i ∈ cell n i)
    (dist_bound : ∀ n i, ∀ x ∈ cell n i, ∀ y ∈ cell n i, dist x y ≤ diam n)
    (diam_zero : Tendsto diam atTop (𝓝 0))
    (t : Ico (0 : ℝ) (mass 0 default : ℝ)) :
    Tendsto (fun n => center n (addressIndex consistent n t)) atTop
      (𝓝 (addressPoint consistent center t)) ∧
      ∀ n, addressPoint consistent center t ∈ cell n (addressIndex consistent n t) := by
  let Q n := cell n (addressIndex consistent n t)
  have hanti : Antitone Q := by
    apply antitone_nat_of_succ_le
    intro k
    obtain ⟨⟨i, j⟩, hij⟩ := (children k).surjective (addressIndex consistent (k + 1) t)
    have hparent := addressIndex_parent consistent k t
    rw [← hij, Equiv.symm_apply_apply] at hparent
    simpa only [Q, ← hij, ← hparent] using nested k i j
  have hmem {k l : ℕ} (hkl : k ≤ l) : center l (addressIndex consistent l t) ∈ Q k :=
    hanti hkl (center_mem l _)
  have hc : CauchySeq (fun k => center k (addressIndex consistent k t)) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨k, hk⟩ := (diam_zero.eventually (eventually_lt_nhds hε)).exists
    exact ⟨k, fun l hkl m hkm => (dist_bound k _ _ (hmem hkl) _ (hmem hkm)).trans_lt hk⟩
  have ht : Tendsto (fun n => center n (addressIndex consistent n t)) atTop
      (𝓝 (addressPoint consistent center t)) := by
    rw [addressPoint]
    exact hc.tendsto_limUnder
  exact ⟨ht, fun n => (closed n _).mem_of_tendsto ht (eventually_atTop.2 ⟨n, fun _ => hmem⟩)⟩

theorem measurable_addressPoint [∀ n, Countable (ι n)]
    (h : ∀ t : Ico (0 : ℝ) (mass 0 default : ℝ),
      Tendsto (fun n => center n (addressIndex consistent n t)) atTop
        (𝓝 (addressPoint consistent center t))) :
    Measurable (addressPoint consistent center) := by
  refine measurable_of_tendsto_metrizable ?_ (tendsto_pi_nhds.2 h)
  intro n s hs
  have he : (fun t => center n (addressIndex consistent n t)) ⁻¹' s =
      ⋃ i : {i : ι n // center n i ∈ s}, {t | addressIndex consistent n t = i.val} := by
    ext t
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ht => ⟨_, ht, rfl⟩, by rintro ⟨i, hi, rfl⟩; exact hi⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => addressFiber_measurable consistent n i

omit [BorelSpace X] in
theorem addressMeasure_apply (h : Measurable (addressPoint consistent center))
    {S : Set X} (hS : MeasurableSet S) :
    addressMeasure consistent center S =
      addressVolume (mass 0 default) (addressPoint consistent center ⁻¹' S) := by
  rw [addressMeasure, Measure.map_apply h hS]

omit [BorelSpace X] in
theorem addressMeasure_univ (h : Measurable (addressPoint consistent center)) :
    addressMeasure consistent center univ = (mass 0 default : ℝ≥0∞) := by
  rw [addressMeasure_apply h MeasurableSet.univ, preimage_univ, addressVolume_univ]

omit [BorelSpace X] in
/-- If all points of a test set come from a specified collection of depth-`n` cells, its
image mass is bounded by the sum of their cylinder masses. -/
theorem addressMeasure_le_sum (h : Measurable (addressPoint consistent center))
    {S : Set X} (hS : MeasurableSet S) {n : ℕ} (J : Finset (ι n))
    (hcover : ∀ t, addressPoint consistent center t ∈ S → addressIndex consistent n t ∈ J) :
    addressMeasure consistent center S ≤ ∑ j ∈ J, (mass n j : ℝ≥0∞) := by
  rw [addressMeasure_apply h hS]
  calc
    _ ≤ addressVolume (mass 0 default) (⋃ j ∈ J, {t | addressIndex consistent n t = j}) :=
      measure_mono fun t ht => mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨hcover t ht, rfl⟩⟩
    _ ≤ _ := (measure_biUnion_finset_le _ _).trans_eq
      (Finset.sum_congr rfl fun j _ => addressVolume_fiber consistent n j)

end MatrixChaos.Spectra.Addresses
