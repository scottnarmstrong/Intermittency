module

public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cellOf
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import ScalarMultifractal.One.Blocks.Scales
public import ScalarMultifractal.One.Pair.CellLaw
public import ScalarMultifractal.One.Pair.Light
public import ScalarMultifractal.Thin.Block.Tiles
import IntermittentField.Genealogy.Descent.Point
import IntermittentField.Genealogy.Split.Basic
import IntermittentField.Inviscid.Balance.Rigid.Avg
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import ScalarMultifractal.Increments.Rates
import ScalarMultifractal.One.Blocks.Sums
import ScalarMultifractal.One.Pair.Exceptional
import ScalarMultifractal.One.Pair.Partition

/-! # The blocks which fail at zero viscosity (Section 14.1, Step 2f and the claim of Step 2)

Source: `sections/14b-one.tex:127-139`. The chains of cells are deterministic, and the count of the failures
at zero viscosity satisfies the bound of the counts at the viscosities `ν_n`. The exceptional cells carry no mass
for infinitely many levels. The light blocks and the blocks near a face are counted separately. -/

public section

open MeasureTheory Filter Topology Set Homogenization AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.One.Pair

open Blocks

variable {d : ℕ}

/-- The block `j` of the chain of `x` lies well inside its large cube. -/
@[expose] def IsInner (b g j : ℕ) (x : Vec d) : Prop :=
  cube (latticePt (blockScale b g j) (cellOf (blockScale b g j) x)) (blockScale b g j + 2 + b) ⊆
    cube (latticePt (blockTop b g j) (cellOf (blockTop b g j) x)) (blockTop b g j)

/-- The block `j` of the chain of `x` fails at zero viscosity: it is inner, is not light, and its
normalized measure is not in `F`. -/
@[expose] def IsFailure (F : Set (Measure (Vec d))) (τ : Measure (Vec d)) (b g j : ℕ) (x : Vec d) : Prop :=
  IsInner b g j x ∧ τ (cube (latticePt (blockScale b g j) (cellOf (blockScale b g j) x)) (blockScale b g j)) ≠ 0 ∧
    ¬ IsLight (2 ^ 32) τ (blockTop b g j) (blockScale b g j) x ∧
    cellLaw τ (blockScale b g j) (cellOf (blockScale b g j) x) ∉ F

theorem blockTop_eq (b g j : ℕ) : blockTop b g j = -2 - ((j * (b + g + 3) : ℕ) : ℤ) := by
  simp only [blockTop]; push_cast; ring

theorem blockScale_eq (b g j : ℕ) : blockScale b g j = -2 - ((j * (b + g + 3) + (b + g + 2) : ℕ) : ℤ) := by
  simp only [blockScale, blockTop]; push_cast; ring

theorem blockScale_le_blockTop (b g j : ℕ) : blockScale b g j ≤ blockTop b g j := by
  simp only [blockScale]; omega

theorem blockTop_antitone (b g : ℕ) : Antitone (blockTop b g) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  rw [blockTop_succ]
  linarith [blockScale_le_blockTop b g j]

theorem blockTop_le_blockScale {b g j k : ℕ} (h : j < k) : blockTop b g k ≤ blockScale b g j - 1 :=
  (blockTop_antitone b g h).trans_eq (blockTop_succ b g j)

/-- The cells of a chain down to the level `k` depend only on the cell of the level `k`. -/
theorem isInner_congr {b g j k : ℕ} (h : j < k) {x y : Vec d}
    (hxy : cellOf (blockTop b g k) x = cellOf (blockTop b g k) y) : IsInner b g j x ↔ IsInner b g j y := by
  have h1 := blockTop_le_blockScale (b := b) (g := g) h
  rw [IsInner, IsInner, ivbal_cellOf_mono (by linarith) hxy, ivbal_cellOf_mono (blockTop_antitone b g h.le) hxy]

theorem isFailure_congr {F : Set (Measure (Vec d))} {τ : Measure (Vec d)} {b g j k : ℕ} (h : j < k)
    {x y : Vec d} (hxy : cellOf (blockTop b g k) x = cellOf (blockTop b g k) y) :
    IsFailure F τ b g j x ↔ IsFailure F τ b g j y := by
  have h1 := blockTop_le_blockScale (b := b) (g := g) h
  rw [IsFailure, IsFailure, isInner_congr h hxy, IsLight, IsLight,
    ivbal_cellOf_mono (show _ ≤ blockScale b g j by linarith) hxy, ivbal_cellOf_mono (blockTop_antitone b g h.le) hxy]

private theorem card_cellFin_blockTop (d b g k : ℕ) :
    ((Thin.Block.cellFin d (blockTop b g k) (-2)).card : ℝ) = 3 ^ (d * (k * (b + g + 3))) := by
  have h : blockTop b g k ≤ -2 := by rw [blockTop_eq]; omega
  have h' : (-2 - blockTop b g k).toNat = k * (b + g + 3) := by rw [blockTop_eq]; omega
  rw [Thin.Block.card_cellFin d h, h']
  push_cast; rfl

open Classical in
/-- **The sum of the probabilities over the cells of `A_*`**: the cells with many blocks which are not inner are few,
and in the others the probability is at most `C t`. -/
theorem sum_measure_cells_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {b g k : ℕ}
    {C t : ℝ} (hC : 0 ≤ C) (ht : Real.exp (-(3 * k)) ≤ t)
    (hgeo : (cellAvg (cellIndex d (blockTop b g k) (-2)) fun y ↦
      if k < 16 * (Finset.univ.filter fun j : Fin k ↦
        ¬ IsInner b g j (latticePt (blockTop b g k) y.1)).card then (1 : ℝ) else 0) ≤ Real.exp (-(3 * k)))
    {E : (Fin d → ℤ) → Set Ω} (hE : ∀ z ∈ Thin.Block.cellFin d (blockTop b g k) (-2),
      k < 16 * {j ∈ Finset.range k | ¬ IsInner b g j (latticePt (blockTop b g k) z)}.card ∨
        P (E z) ≤ ENNReal.ofReal (C * t)) :
    ∑ z ∈ Thin.Block.cellFin d (blockTop b g k) (-2), P (E z) ≤
      ENNReal.ofReal ((1 + C) * 3 ^ (d * (k * (b + g + 3))) * t) := by
  have ht0 : 0 ≤ t := (Real.exp_nonneg _).trans ht
  let bad (z : Fin d → ℤ) : Prop := k < 16 * {j ∈ Finset.range k | ¬ IsInner b g j (latticePt (blockTop b g k) z)}.card
  have h : (cellAvg (cellIndex d (blockTop b g k) (-2)) fun y ↦ if bad y then (1 : ℝ) else 0) ≤ t := by
    refine le_of_eq_of_le (congrArg _ (funext fun y ↦ if_congr ?_ rfl rfl)) (hgeo.trans ht)
    rw [card_filter_fin k fun j ↦ ¬ IsInner b g j (latticePt (blockTop b g k) y.1)]
  rw [Thin.Block.cellAvg_eq_sum (blockTop b g k) (-2) fun z ↦ if bad z then (1 : ℝ) else 0,
    card_cellFin_blockTop, div_le_iff₀' (by positivity)] at h
  have h2 (z) (hz : z ∈ Thin.Block.cellFin d (blockTop b g k) (-2)) :
      P (E z) ≤ ENNReal.ofReal ((if bad z then (1 : ℝ) else 0) + C * t) := by
    by_cases hb : bad z
    · refine prob_le_one.trans ?_
      rw [ite_eq_left hb, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))
    · rw [ite_eq_right hb, zero_add]
      exact (hE z hz).resolve_left hb
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_cellFin_blockTop]
  linarith

open Classical in
/-- **The exceptional cells.** If the chains with many failures have probability at most `4 e^{-k}`, then
almost surely at almost every point the chain has few failures and few blocks which are not inner. -/
theorem ae_eventually_card_failure_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : Ω → Measure (Vec d)} {F : Set (Measure (Vec d))} {b g : ℕ}
    (hdim : ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω,
      (((d : ℝ) - 1 / (2 * (b + g + 3 : ℕ) * Real.log 3) : ℝ) : EReal) < lowerLocalDim (τ ω) x)
    (hgeo : ∀ k : ℕ, (cellAvg (cellIndex d (blockTop b g k) (-2)) fun y ↦
      if k < 16 * (Finset.univ.filter fun j : Fin k ↦
        ¬ IsInner b g j (latticePt (blockTop b g k) y.1)).card then (1 : ℝ) else 0) ≤ Real.exp (-(3 * k)))
    (hfail : ∀ k : ℕ, ∀ x ∈ cube (0 : Vec d) (-2),
      P {ω | 3 * k < 16 * {j ∈ Finset.range k | IsFailure F (τ ω) b g j x}.card} ≤
        ENNReal.ofReal (4 * Real.exp (-k))) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂τ ω, x ∈ cube (0 : Vec d) (-2) → ∀ᶠ k : ℕ in atTop,
      16 * {j ∈ Finset.range k | ¬ IsInner b g j x}.card ≤ k ∧
      16 * {j ∈ Finset.range k | IsFailure F (τ ω) b g j x}.card ≤ 3 * k := by
  let pt (k : ℕ) (z : Fin d → ℤ) : Vec d := latticePt (blockTop b g k) z
  let bad (k : ℕ) (z : Fin d → ℤ) : Prop := k < 16 * {j ∈ Finset.range k | ¬ IsInner b g j (pt k z)}.card
  let E (k : ℕ) (z : Fin d → ℤ) : Set Ω := {ω | bad k z ∨
    3 * k < 16 * {j ∈ Finset.range k | IsFailure F (τ ω) b g j (pt k z)}.card}
  let I (k : ℕ) := Thin.Block.cellFin d (blockTop b g k) (-2)
  have hle (k : ℕ) : blockTop b g k ≤ -2 := by rw [blockTop_eq]; omega
  have hsum (k : ℕ) : ∑ z ∈ I k, P (E k z) ≤
      ENNReal.ofReal (5 * 3 ^ (d * (k * (b + g + 3))) * Real.exp (-k)) := by
    have h := sum_measure_cells_le (P := P) (E := E k) zero_le_four (Real.exp_le_exp.2 (neg_le_neg
      (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))) (hgeo k) fun z hz ↦ ?_
    · rwa [show (1 + 4 : ℝ) = 5 by norm_num] at h
    · refine or_iff_not_imp_left.2 fun hb ↦ (measure_mono fun ω hω ↦ ?_).trans (hfail k (pt k z)
        (Increments.mem_cellIndex_iff_latticePt.1 (Thin.Block.mem_cellFin.1 hz)))
      exact Or.resolve_left hω hb
  have hI (k : ℕ) (x) (hx : x ∈ cube (0 : Vec d) (-2)) :
      cellOf (-2 - ((k * (b + g + 3) : ℕ) : ℤ)) x ∈ I k := by
    rw [← blockTop_eq]
    exact Thin.Block.mem_cellFin.2 (gndesc_cellOf_mem (hle k) hx)
  filter_upwards [ae_eventually_notMem_exceptional (Nat.succ_pos _) hdim I hI E hsum] with ω hω
  filter_upwards [hω] with x hx hxA
  filter_upwards [hx hxA] with k hk
  rw [← blockTop_eq] at hk
  obtain ⟨h1, h2⟩ := not_or.1 hk
  have hc : cellOf (blockTop b g k) (pt k (cellOf (blockTop b g k) x)) = cellOf (blockTop b g k) x :=
    gnsplit_cellOf_latticePt _ _
  constructor
  · refine le_of_eq_of_le ?_ (not_lt.1 h1)
    congr 2
    exact Finset.filter_congr fun j hj ↦ not_congr (isInner_congr (Finset.mem_range.1 hj) hc.symm)
  · refine le_of_eq_of_le ?_ (not_lt.1 h2)
    congr 2
    exact Finset.filter_congr fun j hj ↦ isFailure_congr (Finset.mem_range.1 hj) hc.symm

open Classical in
/-- **The claim of Step 2 for one realization.** If the light blocks, the blocks which are not inner and
the failures are few, then at least half of the blocks have their normalized measure in `F`. -/
theorem le_two_mul_card {F : Set (Measure (Vec d))} {τ : Measure (Vec d)} {b g k : ℕ} {x : Vec d}
    (hpos : ∀ j, τ (cube (latticePt (blockScale b g j) (cellOf (blockScale b g j) x)) (blockScale b g j)) ≠ 0)
    (h1 : 16 * {j ∈ Finset.range k | ¬ IsInner b g j x}.card ≤ k)
    (h2 : 16 * {j ∈ Finset.range k | IsFailure F τ b g j x}.card ≤ 3 * k)
    (h3 : 16 * {j ∈ Finset.range k | IsLight (2 ^ 32) τ (blockTop b g j) (blockScale b g j) x}.card ≤ k) :
    k ≤ 2 * {j ∈ Finset.range k | cellLaw τ (blockScale b g j) (cellOf (blockScale b g j) x) ∈ F}.card := by
  have h : Finset.range k ⊆
      {j ∈ Finset.range k | cellLaw τ (blockScale b g j) (cellOf (blockScale b g j) x) ∈ F} ∪
      ({j ∈ Finset.range k | ¬ IsInner b g j x} ∪ ({j ∈ Finset.range k | IsFailure F τ b g j x} ∪
        {j ∈ Finset.range k | IsLight (2 ^ 32) τ (blockTop b g j) (blockScale b g j) x})) := by
    intro j hj
    by_contra hn
    simp only [Finset.mem_union, Finset.mem_filter, hj, true_and, not_or, not_not] at hn
    exact hn.2.2.1 ⟨hn.2.1, hpos j, hn.2.2.2, hn.1⟩
  have h4 := Finset.card_le_card h
  have h5 := h4.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
  rw [Finset.card_range] at h5
  omega

end ScalarMultifractal.One.Pair
