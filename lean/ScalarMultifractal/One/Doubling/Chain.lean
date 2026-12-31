module

public import AnomalousScaling.Frozen.Defs.cellAvg
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import ScalarMultifractal.One.Pair.FailCount
import AnomalousScaling.TwoLevel.B4.AssemblyBasics
import IntermittentField.Genealogy.Config.Law
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Hierarchical.Ref
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Genealogy.Split.Start.Geom
import ScalarMultifractal.Increments.Rates
import ScalarMultifractal.One.Pair.Exceptional
import ScalarMultifractal.Thin.Block.Tiles

/-! # Doubling cells with a good copy at almost every point (Section 14.1, Steps 6b and 6c)

Source: `sections/14b-one.tex:166-184`. If in the chains of `200 k` blocks more than one eighth of the
cells have a property, except with probability `C e^{-k}`, then at almost every point for the measure
infinitely many cells have the property, lie well inside their large cube and satisfy the density
condition: the cells near a face and the light cells are at most one sixteenth each, and the exceptional
leaves carry no mass by the lower bound of the local dimension. -/

public section

open MeasureTheory Filter Topology Set Homogenization AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.One.Doubling

open Blocks Pair

variable {d : ℕ}

private theorem cube_add_subset_iff (c a b : Vec d) (k l : ℤ) :
    cube (c + a) k ⊆ cube (c + b) l ↔ cube a k ⊆ cube b l := by
  have h (a : Vec d) (k : ℤ) : cube (c + a) k = (fun y ↦ y - c) ⁻¹' cube a k := by
    ext y
    rw [mem_preimage, gnhier_cube_translate y, gnhier_cube_translate (y - c), sub_sub]
  rw [h, h]
  exact Function.Surjective.preimage_subset_preimage_iff fun y ↦ ⟨y + c, add_sub_cancel_right y c⟩

private theorem isInner_add (b g j : ℕ) (u : Fin d → ℤ) (p : Vec d) :
    IsInner b g j (latticePt (-2) u + p) ↔ IsInner b g j p := by
  have h1 : blockTop b g j ≤ -2 := by rw [blockTop_eq]; omega
  have h2 := (blockScale_le_blockTop b g j).trans h1
  rw [IsInner, IsInner, gnsplit_latticePt_cellOf_add h1, gnsplit_latticePt_cellOf_add h2, cube_add_subset_iff]

/-- The leaves of a chain in the cell `u` of scale `-2`. -/
private theorem cellOf_mem_image {m : ℤ} (hm : m ≤ -2) (x : Vec d) :
    cellOf m x ∈ (Thin.Block.cellFin d m (-2)).image
      fun w ↦ (3 ^ (-2 - m).toNat : ℤ) • cellOf (-2) x + w := by
  set u := cellOf (-2) x
  let p : Vec d := x - latticePt (-2) u
  have hx : x = latticePt (-2) u + p := (add_sub_cancel _ _).symm
  have h1 : latticePt m (cellOf m x) = latticePt m ((3 ^ (-2 - m).toNat : ℤ) • u + cellOf m p) := by
    rw [gn_latticePt_add hm]
    conv_lhs => rw [hx]
    exact gnsplit_latticePt_cellOf_add hm u p
  have h2 : cellOf m x = (3 ^ (-2 - m).toNat : ℤ) • u + cellOf m p := by
    rw [← gnsplit_cellOf_latticePt m (cellOf m x), h1, gnsplit_cellOf_latticePt]
  have h3 : cellOf (-2) p = 0 := by
    have h4 := gnsplit_latticePt_cellOf_add (d := d) (le_refl (-2)) u p
    rw [← hx] at h4
    have h5 : latticePt (-2) (cellOf (-2) p) = (0 : Vec d) := (add_eq_left (a := latticePt (-2) u)).1 h4.symm
    rw [← gnsplit_cellOf_latticePt (-2) (cellOf (-2) p), h5]
    funext i
    simp [cellOf]
  refine Finset.mem_image.2 ⟨cellOf m p, Thin.Block.mem_cellFin.2 ?_, h2.symm⟩
  rw [Increments.mem_cellIndex_iff_latticePt]
  have h6 := cube_cellOf_subset hm p (TwoLevel.twoRem_centre_mem_cube _ _)
  rwa [h3, show (latticePt (-2) (0 : Fin d → ℤ) : Vec d) = 0 by ext i; simp [latticePt]] at h6

open Classical in
/-- The sum of the probabilities of the exceptional leaves in a cell of scale `-2`. -/
private theorem sum_exceptional_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {b g : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hgeo : ∀ k : ℕ, (cellAvg (cellIndex d (blockTop b g k) (-2)) fun y ↦
      if k < 16 * (Finset.univ.filter fun j : Fin k ↦
        ¬ IsInner b g j (latticePt (blockTop b g k) y.1)).card then (1 : ℝ) else 0) ≤ Real.exp (-(3 * k)))
    {E : (Fin d → ℤ) → Set Ω} (u : Fin d → ℤ) (k : ℕ)
    (hE : ∀ z, 200 * k < 16 * {j ∈ Finset.range (200 * k) |
        ¬ IsInner b g j (latticePt (blockTop b g (200 * k)) z)}.card ∨
      P (E z) ≤ ENNReal.ofReal (C * Real.exp (-k))) :
    ∑ z ∈ (Thin.Block.cellFin d (blockTop b g (200 * k)) (-2)).image
      (fun w ↦ (3 ^ (-2 - blockTop b g (200 * k)).toNat : ℤ) • u + w), P (E z) ≤
      ENNReal.ofReal ((1 + C) * 3 ^ (d * (k * (200 * (b + g + 3)))) * Real.exp (-k)) := by
  have hm2 : blockTop b g (200 * k) ≤ -2 := by rw [blockTop_eq]; omega
  rw [Finset.sum_image fun w _ w' _ h ↦ add_left_cancel h, show k * (200 * (b + g + 3)) = 200 * k * (b + g + 3) by ring]
  refine sum_measure_cells_le (E := fun w ↦ E ((3 ^ (-2 - blockTop b g (200 * k)).toNat : ℤ) • u + w)) hC
    (Real.exp_le_exp.2 (neg_le_neg ?_)) (hgeo _) fun w _ ↦ (hE _).imp_left fun h ↦ ?_
  · push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · rw [gn_latticePt_add hm2] at h
    simpa only [isInner_add] using h

open Classical in
/-- **Infinitely many good cells at almost every point.** `G j z ω` is a property of the cell `z` of the
scale `r_j` of the block `j`. -/
theorem ae_frequently_of_count {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : Ω → Measure (Vec d)} (hτ : ∀ ω, IsFiniteMeasure (τ ω)) {b g : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hdim : ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω,
      (((d : ℝ) - 1 / (2 * (200 * (b + g + 3) : ℕ) * Real.log 3) : ℝ) : EReal) < lowerLocalDim (τ ω) x)
    (hgeo : ∀ k : ℕ, (cellAvg (cellIndex d (blockTop b g k) (-2)) fun y ↦
      if k < 16 * (Finset.univ.filter fun j : Fin k ↦
        ¬ IsInner b g j (latticePt (blockTop b g k) y.1)).card then (1 : ℝ) else 0) ≤ Real.exp (-(3 * k)))
    {G : ℕ → (Fin d → ℤ) → Ω → Prop}
    (hG : ∀ (x : Vec d) (k : ℕ), P {ω | 50 * {j ∈ Finset.range (200 * k) |
      G j (cellOf (blockScale b g j) x) ω}.card < 7 * (200 * k)} ≤ ENNReal.ofReal (C * Real.exp (-k))) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω, ∃ᶠ j in atTop, G j (cellOf (blockScale b g j) x) ω ∧ IsInner b g j x ∧
      ¬ IsLight (2 ^ 32) (τ ω) (blockTop b g j) (blockScale b g j) x := by
  let pt (k : ℕ) (z : Fin d → ℤ) : Vec d := latticePt (blockTop b g (200 * k)) z
  let E (k : ℕ) (z : Fin d → ℤ) : Set Ω :=
    {ω | 200 * k < 16 * {j ∈ Finset.range (200 * k) | ¬ IsInner b g j (pt k z)}.card ∨
      50 * {j ∈ Finset.range (200 * k) | G j (cellOf (blockScale b g j) (pt k z)) ω}.card < 7 * (200 * k)}
  have hscale (k : ℕ) : -2 - ((k * (200 * (b + g + 3)) : ℕ) : ℤ) = blockTop b g (200 * k) := by
    rw [blockTop_eq]; congr 2; ring
  have hE (k : ℕ) (z : Fin d → ℤ) : 200 * k < 16 * {j ∈ Finset.range (200 * k) |
        ¬ IsInner b g j (latticePt (blockTop b g (200 * k)) z)}.card ∨
      P (E k z) ≤ ENNReal.ofReal (C * Real.exp (-k)) := by
    by_cases h : 200 * k < 16 * {j ∈ Finset.range (200 * k) |
        ¬ IsInner b g j (latticePt (blockTop b g (200 * k)) z)}.card
    · exact Or.inl h
    · exact Or.inr ((measure_mono fun ω hω ↦ Or.resolve_left hω h).trans (hG (pt k z) k))
  have H (u : Fin d → ℤ) := ae_eventually_notMem_exceptional (H := 200 * (b + g + 3)) (by positivity) hdim
    (U := {x | cellOf (-2) x = u})
    (fun k ↦ (Thin.Block.cellFin d (blockTop b g (200 * k)) (-2)).image
      fun w ↦ (3 ^ (-2 - blockTop b g (200 * k)).toNat : ℤ) • u + w)
    (fun k x hx ↦ by
      obtain rfl := hx
      rw [hscale]
      exact cellOf_mem_image (by rw [blockTop_eq]; omega) x) E
    (fun k ↦ sum_exceptional_le hC hgeo u k (hE k))
  filter_upwards [ae_all_iff.2 H] with ω hω
  have := hτ ω
  filter_upwards [ae_all_iff.2 hω, ae_card_isLight_le (τ ω) (blockScale_le_blockTop b g)
    (fun j ↦ (blockTop_succ b g j).trans_le (sub_le_self _ zero_le_one))] with x hx hlight
  by_contra hnot
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (not_frequently.1 hnot)
  have h200 : Tendsto (fun k : ℕ ↦ 200 * k) atTop atTop := tendsto_id.const_mul_atTop' (by norm_num)
  obtain ⟨k, hk, hl, hkJ⟩ := ((hx _ rfl).and ((h200.eventually hlight).and (eventually_ge_atTop (J + 1)))).exists
  rw [hscale] at hk
  obtain ⟨h1, h2⟩ := not_or.1 hk
  rw [not_lt] at h1 h2
  have hc : cellOf (blockTop b g (200 * k)) (pt k (cellOf (blockTop b g (200 * k)) x)) =
      cellOf (blockTop b g (200 * k)) x := gnsplit_cellOf_latticePt _ _
  have e1 : {j ∈ Finset.range (200 * k) | ¬ IsInner b g j (pt k (cellOf (blockTop b g (200 * k)) x))} =
      {j ∈ Finset.range (200 * k) | ¬ IsInner b g j x} :=
    Finset.filter_congr fun j hj ↦ not_congr (isInner_congr (Finset.mem_range.1 hj) hc)
  have e2 : {j ∈ Finset.range (200 * k) |
      G j (cellOf (blockScale b g j) (pt k (cellOf (blockTop b g (200 * k)) x))) ω} =
      {j ∈ Finset.range (200 * k) | G j (cellOf (blockScale b g j) x) ω} :=
    Finset.filter_congr fun j hj ↦ by
      have := blockTop_le_blockScale (b := b) (g := g) (Finset.mem_range.1 hj)
      rw [gnsplit_cellOf_cellOf (by linarith)]
  rw [e1] at h1
  rw [e2] at h2
  have hsub : {j ∈ Finset.range (200 * k) | G j (cellOf (blockScale b g j) x) ω} ⊆
      Finset.range J ∪ ({j ∈ Finset.range (200 * k) | ¬ IsInner b g j x} ∪
        {j ∈ Finset.range (200 * k) | IsLight (2 ^ 32) (τ ω) (blockTop b g j) (blockScale b g j) x}) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.1 hj
    by_contra hn
    simp only [Finset.mem_union, Finset.mem_filter, hj1, true_and, not_or, not_not, Finset.mem_range,
      not_lt] at hn
    exact hJ j hn.1 ⟨hj2, hn.2.1, hn.2.2⟩
  have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  rw [Finset.card_range] at hcard
  omega

end ScalarMultifractal.One.Doubling
