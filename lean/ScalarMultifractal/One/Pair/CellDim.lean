module

public import ScalarMultifractal.One.Blocks.Restrict
public import ScalarMultifractal.One.Pair.CellLaw
import AnomalousScaling.Model.Core.Facts
import ScalarMultifractal.Dimension.Measures.Domination
import ScalarMultifractal.One.Blocks.DimMeasurable
import ScalarMultifractal.One.Pair.Density
import ScalarMultifractal.One.Pair.Similarity

/-! # Local dimensions of the normalized measures (Section 14.1, Step 3)

Source: `sections/14b-one.tex:140-141`. The chart of a cell `Q` preserves local dimensions, so the mass which
`p_Q` gives to the points with local dimensions in `S` is the density of `{L(τ, ·) ∈ S}` in `Q`. If it is
bounded below at infinitely many cells of almost every point, then `L(τ, ·) ∈ S` almost everywhere. -/

public section

open MeasureTheory Filter Topology Set Homogenization AnomalousScaling IntermittentField MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.One.Pair

open Blocks

variable {d : ℕ}

theorem measurable_localDims (p : Measure (Vec d)) [IsFiniteMeasure p] : Measurable (localDims p) := by
  have h : Measurable fun q : Unit × Vec d ↦ (lowerLocalDim p q.2, upperLocalDim p q.2) :=
    measurable_localDim (κ := fun _ : Unit ↦ p) (fun _ ↦ ‹_›) measurable_const
  have h1 : Measurable fun x : Vec d ↦ ((), x) := measurable_prodMk_left
  have h2 := h.comp h1
  intro S hS
  exact h2 hS

/-- A constant factor does not change the local dimensions. -/
theorem ae_localDims_smul {μ : Measure (Vec d)} [IsFiniteMeasure μ] {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ⊤) : ∀ᵐ x ∂μ, localDims (c • μ) x = localDims μ x := by
  have : IsFiniteMeasure (c • μ) := Measure.smul_finite μ hc
  rcases le_total 1 c with h | h
  · have hle : μ ≤ c • μ := Measure.le_iff.2 fun E _ ↦ by
      rw [Measure.smul_apply, smul_eq_mul]
      exact le_mul_of_one_le_left' h
    filter_upwards [Dimension.Measures.ae_localDim_eq_of_le hle] with x hx
    exact Prod.ext hx.1.symm hx.2.symm
  · have hle : c • μ ≤ μ := Measure.le_iff.2 fun E _ ↦ by
      rw [Measure.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_left' h
    have h' := Dimension.Measures.ae_localDim_eq_of_le hle
    filter_upwards [(Measure.ae_ennreal_smul_measure_iff hc0).1 h'] with x hx
    exact Prod.ext hx.1 hx.2

private theorem dist_cellMap (m : ℤ) (z : Fin d → ℤ) (x x' : Vec d) :
    dist (cellMap m z x) (cellMap m z x') = ((3 : ℝ) ^ m)⁻¹ * dist x x' := by
  have h : cellMap m z x - cellMap m z x' = ((3 : ℝ) ^ m)⁻¹ • (x - x') := by
    ext i
    simp only [cellMap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [dist_eq_norm, h, norm_smul, dist_eq_norm, Real.norm_of_nonneg (by positivity)]

/-- `L(p_Q, Φ_Q(x)) = L(τ, x)` at almost every point of `Q`. -/
theorem ae_localDims_cellLaw {τ : Measure (Vec d)} [IsFiniteMeasure τ] {m : ℤ} {z : Fin d → ℤ}
    (h : τ (cube (latticePt m z) m) ≠ 0) :
    ∀ᵐ x ∂τ.restrict (cube (latticePt m z) m), localDims (cellLaw τ m z) (cellMap m z x) = localDims τ x := by
  have h1 := ae_localDims_smul (μ := (τ.restrict (cube (latticePt m z) m)).map (cellMap m z))
    (ENNReal.inv_ne_zero.2 (measure_ne_top τ _)) (ENNReal.inv_ne_top.2 h)
  filter_upwards [ae_of_ae_map (measurable_cellMap m z).aemeasurable h1,
    Dimension.Measures.ae_localDim_eq_of_le (Measure.restrict_le_self (μ := τ) (s := cube (latticePt m z) m))]
    with x hx hx'
  have h2 := localDim_map_of_dist (μ := τ.restrict (cube (latticePt m z) m)) (measurable_cellMap m z)
    (inv_pos.2 (zpow_pos three_pos m)) (dist_cellMap m z) x
  exact hx.trans (Prod.ext (h2.1.trans hx'.1) (h2.2.trans hx'.2))

/-- The mass of `{L(p_Q, ·) ∈ S}` for `p_Q` is the density of `{L(τ, ·) ∈ S}` in `Q`. -/
theorem mul_measure_le_of_le_cellLaw {τ : Measure (Vec d)} [IsFiniteMeasure τ] {m : ℤ} {z : Fin d → ℤ}
    (h : τ (cube (latticePt m z) m) ≠ 0) {S : Set (EReal × EReal)} (hS : MeasurableSet S) {c : ℝ≥0∞}
    (hc : c ≤ cellLaw τ m z {y | localDims (cellLaw τ m z) y ∈ S}) :
    c * τ (cube (latticePt m z) m) ≤ τ (cube (latticePt m z) m ∩ {x | localDims τ x ∈ S}) := by
  have := isProbabilityMeasure_cellLaw h
  have hm : MeasurableSet {y | localDims (cellLaw τ m z) y ∈ S} := measurable_localDims _ hS
  rw [cellLaw_apply τ m z hm] at hc
  have hm' : MeasurableSet {x | localDims τ x ∈ S} := measurable_localDims τ hS
  have he : τ (cube (latticePt m z) m ∩ cellMap m z ⁻¹' {y | localDims (cellLaw τ m z) y ∈ S}) =
      τ (cube (latticePt m z) m ∩ {x | localDims τ x ∈ S}) := by
    rw [inter_comm, inter_comm (cube _ _), ← Measure.restrict_apply (measurable_cellMap m z hm),
      ← Measure.restrict_apply hm']
    refine measure_congr (eventuallyEqSet_iff.2 ((ae_localDims_cellLaw h).mono fun x hx ↦ ?_))
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, hx]
  rw [he] at hc
  refine (mul_le_mul_left hc _).trans_eq ?_
  rw [mul_right_comm, ENNReal.inv_mul_cancel h (measure_ne_top τ _), one_mul]

/-- **The density argument.** If the normalized measures of infinitely many cells of almost every point of
`U` give mass at least `c` to the points with local dimensions in `S`, then `L(τ, ·) ∈ S` almost everywhere
in `U`. -/
theorem ae_localDims_mem_of_frequently {τ : Measure (Vec d)} [IsFiniteMeasure τ]
    (hτ : ∀ (n : ℤ) (z : Fin d → ℤ), τ (frontier (cube (latticePt n z) n)) = 0) {U : Set (Vec d)}
    (hU : IsOpen U) {S : Set (EReal × EReal)} (hS : MeasurableSet S) {c : ℝ≥0∞} (hc : c ≠ 0) {n : ℕ → ℤ}
    (hn : Antitone n) (hn' : Tendsto n atTop atBot)
    (h : ∀ᵐ x ∂τ.restrict U, ∃ᶠ k in atTop, τ (cube (latticePt (n k) (cellOf (n k) x)) (n k)) ≠ 0 →
      c ≤ cellLaw τ (n k) (cellOf (n k) x) {y | localDims (cellLaw τ (n k) (cellOf (n k) x)) y ∈ S}) :
    ∀ᵐ x ∂τ.restrict U, localDims τ x ∈ S := by
  have h0 := measure_diff_eq_zero_of_frequently hτ hU (measurable_localDims τ hS) hc hn hn'
    (h.mono fun x hx ↦ hx.mono fun k hk ↦ ?_)
  · have hm : MeasurableSet {x | localDims τ x ∉ S} := (measurable_localDims τ hS).compl
    rw [ae_iff, Measure.restrict_apply hm, inter_comm]
    exact h0
  · by_cases hq : τ (cube (latticePt (n k) (cellOf (n k) x)) (n k)) = 0
    · rw [hq, mul_zero]
      exact zero_le
    · exact mul_measure_le_of_le_cellLaw hq hS (hk hq)

end ScalarMultifractal.One.Pair
