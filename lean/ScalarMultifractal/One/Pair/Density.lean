module

public import ScalarMultifractal.One.Pair.Partition
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Inviscid.Balance.Rigid.Avg
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Regular

/-! # Density along the cells of a point (Section 14.1, Step 3)

Source: `sections/14b-one.tex:142`. If at `τ`-almost every point of an open set `U` a Borel set `E` has
at least the proportion `c > 0` of the mass of infinitely many cells of the point, then `E` has full
mass in `U`. The first such cells inside a small neighbourhood of `U \ E` are disjoint; this replaces
the martingale convergence theorem of the source. -/

public section

open MeasureTheory Filter Topology Set Homogenization AnomalousScaling IntermittentField
open scoped ENNReal

namespace ScalarMultifractal.One.Pair

variable {d : ℕ}

/-- The first good cells are disjoint. -/
private theorem mul_measure_firstCells_le (τ : Measure (Vec d)) {E : Set (Vec d)}
    (hE : MeasurableSet E) (c : ℝ≥0∞) {n : ℕ → ℤ} (hn : Antitone n) (G : ℕ → Set (Fin d → ℤ))
    (hG : ∀ k, ∀ z ∈ G k, c * τ (halfCell (n k) z) ≤ τ (halfCell (n k) z ∩ E)) :
    c * τ {x | ∃ k, cellOf (n k) x ∈ G k} ≤ τ ({x | ∃ k, cellOf (n k) x ∈ G k} ∩ E) := by
  let S (k : ℕ) : Set (Vec d) := {x | cellOf (n k) x ∈ G k ∧ ∀ j < k, cellOf (n j) x ∉ G j}
  have hSm (k : ℕ) : MeasurableSet (S k) := by
    have h (j : ℕ) : MeasurableSet {x : Vec d | cellOf (n j) x ∈ G j} :=
      gndesc_measurable_cellOf (n j) .of_discrete
    have : S k = {x | cellOf (n k) x ∈ G k} ∩ ⋂ j ∈ Iio k, {x | cellOf (n j) x ∈ G j}ᶜ := by
      ext x; simp [S]
    rw [this]
    exact (h k).inter (.biInter (to_countable _) fun j _ ↦ (h j).compl)
  have hU : {x | ∃ k, cellOf (n k) x ∈ G k} = ⋃ k, S k := by
    classical
    ext x
    rw [mem_iUnion]
    exact ⟨fun h ↦ ⟨Nat.find h, Nat.find_spec h, fun j hj ↦ Nat.find_min h hj⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, hk.1⟩⟩
  have hd : Pairwise (Function.onFun Disjoint S) := by
    intro j k hjk
    refine disjoint_left.2 fun x hj hk ↦ ?_
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hk.2 j h hj.1
    · exact hj.2 k h hk.1
  have hS (k : ℕ) : c * τ (S k) ≤ τ (S k ∩ E) := by
    rw [measure_eq_tsum_halfCell (n k) (hSm k), measure_eq_tsum_halfCell (n k) ((hSm k).inter hE),
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun z ↦ ?_
    rcases (S k ∩ halfCell (n k) z).eq_empty_or_nonempty with he | ⟨x, hx, hxz⟩
    · rw [he, measure_empty, mul_zero]
      exact zero_le
    have hxz' : cellOf (n k) x = z := hxz
    have hsub : halfCell (n k) z ⊆ S k := fun y hy ↦ by
      have hyx : cellOf (n k) y = cellOf (n k) x := (show _ = _ from hy).trans hxz'.symm
      refine ⟨hyx ▸ hx.1, fun j hj ↦ ?_⟩
      rw [ivbal_cellOf_mono (hn hj.le) hyx]
      exact hx.2 j hj
    rw [inter_eq_self_of_subset_right hsub, inter_right_comm, inter_eq_self_of_subset_right hsub]
    exact hG k z (hxz' ▸ hx.1)
  rw [hU, measure_iUnion hd hSm, iUnion_inter, measure_iUnion
    (fun j k h ↦ (hd h).mono inter_subset_left inter_subset_left) fun k ↦ (hSm k).inter hE,
    ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum hS

/-- **Density along cells.** -/
theorem measure_diff_eq_zero_of_frequently {τ : Measure (Vec d)} [IsFiniteMeasure τ]
    (hτ : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0)
    {U E : Set (Vec d)} (hU : IsOpen U) (hE : MeasurableSet E) {c : ℝ≥0∞} (hc : c ≠ 0) {n : ℕ → ℤ}
    (hn : Antitone n) (hn' : Tendsto n atTop atBot)
    (h : ∀ᵐ x ∂τ.restrict U, ∃ᶠ k in atTop, c * τ (cube (latticePt (n k) (cellOf (n k) x)) (n k)) ≤
      τ (cube (latticePt (n k) (cellOf (n k) x)) (n k) ∩ E)) : τ (U \ E) = 0 := by
  have hN : MeasurableSet (U \ E) := hU.measurableSet.diff hE
  by_contra hpos
  -- a small neighbourhood
  have hlt : τ (U \ E) < τ (U \ E) + c * τ (U \ E) :=
    ENNReal.lt_add_right (measure_ne_top _ _) (mul_ne_zero hc hpos)
  obtain ⟨V, hV, hVo, hVlt⟩ := (U \ E).exists_isOpen_lt_of_lt _ hlt
  let G (k : ℕ) : Set (Fin d → ℤ) := {z | halfCell (n k) z ⊆ V ∩ U ∧
    c * τ (halfCell (n k) z) ≤ τ (halfCell (n k) z ∩ E)}
  let S : Set (Vec d) := {x | ∃ k, cellOf (n k) x ∈ G k}
  have hSV : S ⊆ V ∩ U := fun x ⟨k, hk⟩ ↦ hk.1 (mem_halfCell_self _ x)
  have h1 : τ (U \ E) ≤ τ S := by
    refine measure_mono_ae ?_
    have h' := (ae_restrict_iff' hU.measurableSet).1 h
    filter_upwards [h'] with x hx hxN
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hVo.inter hU) x ⟨hV hxN, hxN.1⟩
    have hsmall : ∀ᶠ k in atTop, (3 : ℝ) ^ n k < r := by
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr (show (3 : ℝ)⁻¹ < 1 by norm_num)
      filter_upwards [hn'.eventually_le_atBot (-(N : ℤ))] with k hk
      refine (zpow_le_zpow_right₀ (by norm_num) hk).trans_lt ?_
      rwa [zpow_neg, zpow_natCast, ← inv_pow]
    obtain ⟨k, hk, hkr⟩ := ((hx hxN.1).and_eventually hsmall).exists
    refine ⟨k, (halfCell_subset_closedBall _ x).trans ((Metric.closedBall_subset_ball hkr).trans hball), ?_⟩
    rwa [measure_halfCell hτ, measure_halfCell_inter hτ]
  have h2 : c * τ S ≤ τ (S ∩ E) := mul_measure_firstCells_le τ hE c hn G fun k z hz ↦ hz.2
  have h3 : τ (U \ E) + τ (S ∩ E) ≤ τ V := by
    rw [← measure_union' (disjoint_left.2 fun x hx hx' ↦ hx.2 hx'.2) hN]
    exact measure_mono (union_subset hV fun x hx ↦ (hSV hx.1).1)
  have h4 : c * τ (U \ E) ≤ τ (S ∩ E) := (mul_le_mul_right h1 c).trans h2
  exact (((add_le_add_right h4 _).trans h3).trans_lt hVlt).false

end ScalarMultifractal.One.Pair
