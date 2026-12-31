module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Half-open cubes and their parity classes for the spatial increment estimate. -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace MatrixChaos.Energy

variable {d : ℕ}

private noncomputable def cubeIndex (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : ℤ :=
  ⌊x i / r⌋

private def halfOpenCube (r : ℝ) (z : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  WithLp.ofLp ⁻¹' (Set.pi univ fun i => Ico (r * z i) (r * ((z i : ℝ) + 1)))

private theorem mem_halfOpenCube_iff {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin d)} {z : Fin d → ℤ} :
    x ∈ halfOpenCube r z ↔ cubeIndex r x = z := by
  simp only [halfOpenCube, mem_preimage, mem_pi, mem_univ, true_implies]
  constructor
  · intro h
    funext i
    exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hr).2 (by simpa only [mul_comm] using (h i).1),
      (div_lt_iff₀ hr).2 (by simpa only [mul_comm] using (h i).2)⟩
  · intro h i
    have hi := Int.floor_eq_iff.mp (congrFun h i)
    exact ⟨(by simpa only [mul_comm] using (le_div_iff₀ hr).1 hi.1),
      (by simpa only [mul_comm] using (div_lt_iff₀ hr).1 hi.2)⟩

private theorem halfOpenCube_measurable (r : ℝ) (z : Fin d → ℤ) :
    MeasurableSet (halfOpenCube r z) :=
  ((measurableSet_pi (Set.to_countable _)).2 (Or.inl fun _ _ => measurableSet_Ico)).preimage
    (PiLp.volume_preserving_ofLp _).measurable

private theorem halfOpenCube_volume {r : ℝ} (hr : 0 < r) (z : Fin d → ℤ) :
    volume (halfOpenCube r z) = ENNReal.ofReal (r ^ d) := by
  rw [halfOpenCube, (PiLp.volume_preserving_ofLp _).measure_preimage
    ((measurableSet_pi (Set.to_countable _)).2 (Or.inl fun _ _ => measurableSet_Ico)).nullMeasurableSet,
    Real.volume_pi_Ico]
  simp only [mul_add, mul_one, add_sub_cancel_left, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.ofReal_pow hr.le]

private def cubeColor (z : Fin d → ℤ) (i : Fin d) : Fin 2 :=
  ⟨(z i % 2).toNat, by omega⟩

private theorem halfOpenCube_sep {r : ℝ} (hr : 0 < r) {z w : Fin d → ℤ}
    (hne : z ≠ w) (hc : cubeColor z = cubeColor w)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ halfOpenCube r z) (hy : y ∈ halfOpenCube r w) :
    r ≤ ‖x - y‖ := by
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ w i := Function.ne_iff.mp hne
  have hp := congrArg Fin.val (congrFun hc i)
  change (z i % 2).toNat = (w i % 2).toNat at hp
  have hgap : z i + 2 ≤ w i ∨ w i + 2 ≤ z i := by omega
  have hx' := hx i (mem_univ i)
  have hy' := hy i (mem_univ i)
  change r * (z i : ℝ) ≤ x i ∧ x i < r * ((z i : ℝ) + 1) at hx'
  change r * (w i : ℝ) ≤ y i ∧ y i < r * ((w i : ℝ) + 1) at hy'
  refine le_trans ?_ (PiLp.norm_apply_le (x - y) i)
  change r ≤ |x i - y i|
  rcases hgap with h | h
  · have h' : (z i : ℝ) + 2 ≤ (w i : ℝ) := by exact_mod_cast h
    have h'' := mul_le_mul_of_nonneg_left h' hr.le
    exact (by linarith only [hx'.2, hy'.1, h''] : r ≤ -(x i - y i)).trans (neg_le_abs _)
  · have h' : (w i : ℝ) + 2 ≤ (z i : ℝ) := by exact_mod_cast h
    have h'' := mul_le_mul_of_nonneg_left h' hr.le
    exact (by linarith only [hx'.1, hy'.2, h''] : r ≤ x i - y i).trans (le_abs_self _)

/-- Partition a bounded set into finitely many pieces of volume at most r^d, colored by
coordinate parities. Distinct pieces of the same color have distance at least r. -/
theorem exists_energy_spatial_partition {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : MeasurableSet A) (hb : Bornology.IsBounded A) {r : ℝ} (hr : 0 < r) :
    ∃ (indices : Finset (Fin d → ℤ)) (piece : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)))
      (color : (Fin d → ℤ) → (Fin d → Fin 2)),
      (∀ z, MeasurableSet (piece z)) ∧ (⋃ z ∈ indices, piece z) = A ∧
      (∀ z w, z ≠ w → Disjoint (piece z) (piece w)) ∧
      (∀ z, volume (piece z) ≤ ENNReal.ofReal (r ^ d)) ∧
      ∀ z w, z ≠ w → color z = color w →
        ∀ x ∈ piece z, ∀ y ∈ piece w, r ≤ ‖x - y‖ := by
  classical
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let indices := Fintype.piFinset fun _ : Fin d => Finset.Icc ⌊-R / r⌋ ⌊R / r⌋
  refine ⟨indices, fun z => A ∩ halfOpenCube r z, cubeColor, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact hA.inter (halfOpenCube_measurable r z)
  · ext x
    simp only [mem_iUnion, mem_inter_iff]
    refine ⟨fun ⟨z, _, hx, _⟩ => hx, fun hx => ⟨cubeIndex r x, ?_, hx, (mem_halfOpenCube_iff hr).2 rfl⟩⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hn : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hR hx
    have hi : |x i| ≤ R := (PiLp.norm_apply_le x i).trans hn
    exact ⟨Int.floor_le_floor (div_le_div_of_nonneg_right (neg_le_of_abs_le hi) hr.le),
      Int.floor_le_floor (div_le_div_of_nonneg_right (le_of_abs_le hi) hr.le)⟩
  · intro z w hzw
    refine Set.disjoint_left.2 fun x hx hy => hzw ?_
    exact ((mem_halfOpenCube_iff hr).1 hx.2).symm.trans ((mem_halfOpenCube_iff hr).1 hy.2)
  · intro z
    exact (measure_mono inter_subset_right).trans_eq (halfOpenCube_volume hr z)
  · intro z w hzw hcol x hx y hy
    exact halfOpenCube_sep hr hzw hcol hx.2 hy.2

end MatrixChaos.Energy
