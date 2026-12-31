module

public import MatrixChaos.Frozen.Defs.cubeCells
public import MatrixChaos.Frozen.Defs.openCube
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import MatrixChaos.Common.Partition.Cells
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.OuterMeasure.Basic

/-! # Bounding a covering number by a partition sum -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ}

private theorem coveringNumber_mul_le_sum_of_nearby_cells
    {X : Type*} [PseudoMetricSpace X] {G : Set X} {Q : Finset (Set X)}
    {R : ℝ≥0} {w : ℝ≥0∞} (mass : Set X → ℝ≥0∞)
    (h : ∀ x ∈ G, ∃ U ∈ Q, w ≤ mass U ∧ U.Nonempty ∧ U ⊆ Metric.closedBall x R) :
    (Metric.coveringNumber (2 * R) G : ℝ≥0∞) * w ≤ ∑ U ∈ Q, mass U := by
  classical
  let S := Q.filter fun U => w ≤ mass U ∧ U.Nonempty ∧
    ∃ x ∈ G, U ⊆ Metric.closedBall x R
  have hS (U : S) : ∃ x ∈ G, (U : Set X) ⊆ Metric.closedBall x R :=
    (Finset.mem_filter.1 U.2).2.2.2
  choose x hx hxball using hS
  let C := S.attach.image x
  have hCG : (C : Set X) ⊆ G := by
    intro y hy
    obtain ⟨U, _, rfl⟩ := Finset.mem_image.1 hy
    exact hx U
  have hCov : Metric.IsCover (2 * R) G (C : Set X) := by
    apply Metric.isCover_iff_subset_iUnion_closedBall.2
    intro y hy
    obtain ⟨U, hUQ, hw, hne, hUy⟩ := h y hy
    let V : S := ⟨U, Finset.mem_filter.2 ⟨hUQ, hw, hne, y, hy, hUy⟩⟩
    refine mem_iUnion.2 ⟨x V, mem_iUnion.2 ⟨Finset.mem_image_of_mem x (Finset.mem_attach _ _), ?_⟩⟩
    obtain ⟨z, hz⟩ := hne
    have hz₁ := Metric.mem_closedBall.1 (hUy hz)
    have hz₂ := Metric.mem_closedBall.1 (hxball V hz)
    apply Metric.mem_closedBall.2
    rw [NNReal.coe_mul, NNReal.coe_two, two_mul]
    exact (dist_triangle y z (x V)).trans (add_le_add ((dist_comm y z).le.trans hz₁) hz₂)
  have hc : Metric.coveringNumber (2 * R) G ≤ S.card := by
    refine (hCov.coveringNumber_le_encard hCG).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (Finset.card_image_le.trans_eq Finset.card_attach : C.card ≤ S.card)
  calc
    (Metric.coveringNumber (2 * R) G : ℝ≥0∞) * w ≤ (S.card : ℝ≥0∞) * w := by
      exact mul_le_mul' (by exact_mod_cast hc) le_rfl
    _ = ∑ _ ∈ S, w := by simp
    _ ≤ ∑ U ∈ S, mass U :=
      Finset.sum_le_sum fun U hU => (Finset.mem_filter.1 hU).2.1
    _ ≤ ∑ U ∈ Q, mass U :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => zero_le

/-- Uniform ball mass bounds give a lower bound for the partition sum in terms of
the covering number at six times the cell diagonal. -/
theorem coveringNumber_mul_le_cubeCells_sum (hd : 0 < d)
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (N : ℕ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (q : ℝ)
    {G : Set (EuclideanSpace ℝ (Fin d))} {b c : ℝ≥0∞} :
    let t := r / 3 ^ N
    let R : ℝ≥0 := ⟨3 * Real.sqrt d * t, by positivity⟩
    (∀ x ∈ G, Metric.ball x t ⊆ openCube a r hr) →
    (∀ x ∈ G, b ≤ μ (Metric.ball x t)) →
    (∀ x ∈ G, μ (Metric.ball x R) ≤ c) →
    (Metric.coveringNumber (2 * R) G : ℝ≥0∞) *
      (if 0 < q then (b / (3 : ℝ≥0∞) ^ d) ^ q else c ^ q) ≤
      ∑ Q ∈ cubeCells a r hr N, μ Q ^ q := by
  classical
  dsimp only
  intro hG hb hc
  apply coveringNumber_mul_le_sum_of_nearby_cells
  intro x hx
  have ht : 0 < r / (3 : ℝ) ^ N := by positivity
  have hxU := hG x hx (Metric.mem_ball_self ht)
  by_cases hq' : 0 < q
  · rw [ite_eq_left hq']
    obtain ⟨S, hSQ, hSc, hball, hnear⟩ := exists_cubeCells_cover_ball hr hd N (hG x hx)
    let T := S.filter Set.Nonempty
    have hballT : Metric.ball x (r / 3 ^ N) ⊆ ⋃ Q ∈ T, Q := by
      intro y hy
      obtain ⟨Q, hQ, hyQ⟩ := mem_iUnion₂.1 (hball hy)
      exact mem_iUnion₂.2 ⟨Q, Finset.mem_filter.2 ⟨hQ, y, hyQ⟩, hyQ⟩
    have hT : T.Nonempty := by
      obtain ⟨Q, hQ, _⟩ := mem_iUnion₂.1 (hballT (Metric.mem_ball_self ht))
      exact ⟨Q, hQ⟩
    obtain ⟨Q, hQ, hmax⟩ := T.exists_max_image μ hT
    have hQS := (Finset.mem_filter.1 hQ).1
    refine ⟨Q, hSQ hQS, ?_, (Finset.mem_filter.1 hQ).2,
      (hnear Q hQS).trans Metric.ball_subset_closedBall⟩
    apply ENNReal.rpow_le_rpow _ hq'.le
    apply (ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (by simp))).2
    calc
      b ≤ μ (Metric.ball x (r / 3 ^ N)) := hb x hx
      _ ≤ μ (⋃ V ∈ T, V) := measure_mono hballT
      _ ≤ ∑ V ∈ T, μ V := measure_biUnion_finset_le _ _
      _ ≤ ∑ _ ∈ T, μ Q := Finset.sum_le_sum hmax
      _ = μ Q * (T.card : ℝ≥0∞) := by simp [mul_comm]
      _ ≤ μ Q * (3 : ℝ≥0∞) ^ d := by
        gcongr
        exact_mod_cast (Finset.card_filter_le _ _).trans hSc
  · rw [ite_eq_right hq']
    obtain ⟨Q, hQ, hxQ, hnear⟩ := exists_cubeCells_mem_subset_ball hr hd N hxU
    refine ⟨Q, hQ, ?_, ⟨x, hxQ⟩, hnear.trans Metric.ball_subset_closedBall⟩
    rw [← neg_neg q] at ⊢
    simp only [ENNReal.rpow_neg c (-q), ENNReal.rpow_neg (μ Q) (-q)]
    exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow
      ((measure_mono hnear).trans (hc x hx)) (neg_nonneg.2 (le_of_not_gt hq')))

end MatrixChaos
