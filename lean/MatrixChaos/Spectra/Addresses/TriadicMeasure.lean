module

public import MatrixChaos.Spectra.Addresses.Measure
public import MatrixChaos.Spectra.Addresses.Subdivision
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import MatrixChaos.Common.Partition.Scales
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The triadic address measure

A common grid face may have more than one address. The image measure is
therefore estimated by a sum of address-cylinder masses.
-/

public section

open Set Metric MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra.Addresses

instance triadicRootUnique (d : ℕ) : Unique (TriadicIndex d 0) where
  default := fun _ => 0
  uniq k := by
    funext i
    apply Fin.ext
    simp

theorem volume_address_coordinate_face {d : ℕ} (i : Fin d) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x i = c} = 0 := by
  let H : Set (Fin d → ℝ) := {x | x i = c}
  change volume (WithLp.ofLp ⁻¹' H) = 0
  have hH : (volume : Measure (Fin d → ℝ)) H = 0 := by
    rw [volume_pi]
    exact Measure.pi_hyperplane (fun _ : Fin d => (volume : Measure ℝ)) i c
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage (NullMeasurableSet.of_null hH), hH]

/-- At a subdivision step, nullity of the finitely many child grid faces makes the
measures of the closed children add up to the measure of their parent. -/
theorem measure_triadicCell_eq_sum_children_of_null_faces
    {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) (n : ℕ) (k : TriadicIndex d n)
    (hface : ∀ (i : Fin d) (j : Fin (3 ^ (n + 1))),
      μ {x | x i = a i + r / 3 ^ (n + 1) * ((j : ℝ) + 1)} = 0) :
    μ (triadicCell a hr n k) =
      ∑ j, μ (triadicCell a hr (n + 1) (triadicChildren d n (k, j))) := by
  rw [triadicCell_eq_iUnion_children, measure_iUnion₀, tsum_fintype]
  · intro j l hjl
    have hne : triadicChildren d n (k, j) ≠ triadicChildren d n (k, l) :=
      (triadicChildren d n).injective.ne (fun h => hjl (congrArg Prod.snd h))
    obtain ⟨i, m, hm⟩ := triadicCell_inter_subset_coordinate_face a hr hne
    exact measure_mono_null hm (hface i m)
  · intro j
    exact (triadicCell_isClosed a hr (n + 1) _).measurableSet.nullMeasurableSet

variable {d : ℕ} {a : EuclideanSpace ℝ (Fin d)} {r : ℝ} {mass : ∀ n, TriadicIndex d n → ℝ≥0}
variable (consistent : ∀ n k, ∑ j, mass (n + 1) (triadicChildren d n (k, j)) = mass n k)

theorem triadicAddress_spec (hr : 0 < r) :
    Measurable (addressPoint consistent (triadicCenter a r)) ∧
      ∀ t n, addressPoint consistent (triadicCenter a r) t ∈
        triadicCell a hr n (addressIndex consistent n t) := by
  let A : ℝ≥0 := ⟨r, hr.le⟩
  have ht : Tendsto (fun n : ℕ => r / 3 ^ n) atTop (𝓝 0) :=
    (NNReal.continuous_coe.tendsto 0).comp
      ((tendsto_nhdsWithin_iff.1 (tendsto_triadicRadius (show 0 < A from hr))).1)
  have ht' : Tendsto (fun n : ℕ => Real.sqrt d * (r / 3 ^ n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul (Real.sqrt d)
  have hpoint (t : Ico (0 : ℝ) (mass 0 default : ℝ)) :=
    tendsto_addressPoint_and_mem (consistent := consistent) (triadicCell_isClosed a hr)
      (triadicCell_subset_parent a hr) (triadicCenter_mem_cell a hr)
      (fun _ _ _ hx _ hy => dist_le_triadicCell_side_diagonal hx hy) ht' t
  exact ⟨measurable_addressPoint (fun t => (hpoint t).1), fun t => (hpoint t).2⟩

/-- Only neighbor cylinders can contribute mass to a ball of one cell side
centered at any point in the cell. -/
theorem triadicAddress_ballMass_le_neighbors (hr : 0 < r) {n : ℕ}
    {k : TriadicIndex d n} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ triadicCell a hr n k) :
    addressMeasure consistent (triadicCenter a r) (ball x (r / 3 ^ n)) ≤
      ∑ j ∈ triadicNeighbors n k, (mass n j : ℝ≥0∞) := by
  obtain ⟨hmeas, hmem⟩ := triadicAddress_spec (a := a) consistent hr
  apply addressMeasure_le_sum hmeas isOpen_ball.measurableSet
  intro t ht
  apply mem_triadicNeighbors_of_dist_lt hx (hmem t n)
  rw [dist_comm]
  exact mem_ball.1 ht

end MatrixChaos.Spectra.Addresses
