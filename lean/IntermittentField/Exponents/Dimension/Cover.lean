module

public import IntermittentField.Exponents.Dimension.Cells
public import IntermittentField.Frozen.Defs.IsEnergyMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# The restricted trace measure `μ_tr` on the cells

For a positive semidefinite matrix-valued measure `m` whose cell boundaries are null,
`μ_tr = |tr m|` restricted to `Ā_*` gives mass at most `tr m (Q)` to the (closed, half-open) cells
`Q ∈ 𝒞_{-N}(A_*)` and mass `0` to the grid cells which miss `A_*`
(`sections/08-exponents.tex:312-314`: "the boundaries of all cells are null, so
`μ_tr(Q) = |Q| tr 𝕐_Q`"). The total variation of a nonnegative signed measure `s` is at most the
measure `ν E = ofReal (s E)` (`sections/01-statements.tex:221`).
-/

public section

open MeasureTheory Homogenization
open AnomalousScaling
open scoped ENNReal

namespace IntermittentField.Dimension

variable {d : ℕ}

/-- A nonnegative signed measure is the measure `ν` with `ν E = ofReal (s E)`, and its total
variation is at most `ν`. -/
private theorem exists_measure_ge_totalVariation {α : Type*} [MeasurableSpace α] (s : SignedMeasure α)
    (hs : ∀ E, MeasurableSet E → 0 ≤ s E) :
    ∃ ν : Measure α, (∀ E, MeasurableSet E → ν E = ENNReal.ofReal (s E)) ∧
      s.totalVariation ≤ ν := by
  have hpos : 0 ≤[Set.univ] s := by
    rw [VectorMeasure.restrict_le_restrict_iff _ _ MeasurableSet.univ]
    exact fun j hj _ => by simpa using hs j hj
  have hν : ∀ E, MeasurableSet E →
      s.toMeasureOfZeroLE Set.univ MeasurableSet.univ hpos E = ENNReal.ofReal (s E) := fun E hE => by
    rw [SignedMeasure.toMeasureOfZeroLE_apply s hpos MeasurableSet.univ hE]
    have e : ENNReal.ofReal (s E) = ENNReal.ofReal (s (Set.univ ∩ E)) := by rw [Set.univ_inter]
    rw [e]
    exact (ENNReal.ofReal_eq_coe_nnreal _).symm
  refine ⟨s.toMeasureOfZeroLE Set.univ MeasurableSet.univ hpos, hν, ?_⟩
  rw [SignedMeasure.totalVariation_eq_variation]
  refine VectorMeasure.variation_le_of_forall_enorm_le fun E hE => ?_
  rw [hν E hE, Real.enorm_of_nonneg (hs E hE)]

/-- The trace of a matrix-valued vector measure, as a signed measure. -/
noncomputable abbrev trMeasure (m : VectorMeasure (Vec d) (Mat d)) : SignedMeasure (Vec d) :=
  m.mapRange (Matrix.traceAddMonoidHom (Fin d) ℝ) continuous_id.matrix_trace

/-- `μ_tr`: the total variation of `tr m` restricted to `Ā_*`. -/
noncomputable abbrev trMass (m : VectorMeasure (Vec d) (Mat d)) : Measure (Vec d) :=
  (trMeasure m).totalVariation.restrict (closure (cube 0 (-2)))

theorem trMeasure_apply (m : VectorMeasure (Vec d) (Mat d)) (E : Set (Vec d)) :
    trMeasure m E = Matrix.trace (m E) := by
  exact VectorMeasure.mapRange_apply m continuous_id.matrix_trace

variable {m : VectorMeasure (Vec d) (Mat d)}

/-- `μ_tr` of a set `S` is at most `tr m T` when `S ∩ Ā_* ⊆ T`, for `T` measurable. -/
private theorem trMass_le (hpsd : ∀ E, MeasurableSet E → (m E).PosSemidef) {S T : Set (Vec d)}
    (hT : MeasurableSet T) (h : S ∩ closure (cube 0 (-2)) ⊆ T) :
    trMass m S ≤ ENNReal.ofReal (Matrix.trace (m T)) := by
  obtain ⟨ν, hν, hle⟩ := exists_measure_ge_totalVariation (trMeasure m) fun E hE => by
    rw [trMeasure_apply]; exact (hpsd E hE).trace_nonneg
  rw [Measure.restrict_apply' isClosed_closure.measurableSet, ← trMeasure_apply, ← hν T hT]
  exact (hle _).trans (measure_mono h)

/-- A null frontier makes the closed ball and the open ball equal for `m`. -/
private theorem m_closedBall (c : Vec d) {r : ℝ} (hr : 0 < r) (hfr : m (frontier (Metric.ball c r)) = 0) :
    m (Metric.closedBall c r) = m (Metric.ball c r) := by
  have hd : Disjoint (Metric.ball c r) (frontier (Metric.ball c r)) := by
    simpa [Metric.isOpen_ball.interior_eq] using disjoint_interior_frontier (s := Metric.ball c r)
  rw [← closure_ball c hr.ne', closure_eq_interior_union_frontier, Metric.isOpen_ball.interior_eq,
    VectorMeasure.of_union hd Metric.isOpen_ball.measurableSet isClosed_frontier.measurableSet,
    hfr, add_zero]

/-- The mass of a grid cell which is a cell of `A_*`. -/
theorem trMass_hcell_le (hpsd : ∀ E, MeasurableSet E → (m E).PosSemidef) {n : ℕ} {z : Fin d → ℤ}
    (hfr : m (frontier (Metric.ball (latticePt (-((n : ℤ) + 2)) z)
      ((3 : ℝ) ^ (-((n : ℤ) + 2)) / 2))) = 0) :
    trMass m (hcell d n z) ≤
      ENNReal.ofReal (Matrix.trace (m (cube (latticePt (-((n : ℤ) + 2)) z) (-((n : ℤ) + 2))))) := by
  rw [cube_eq_ball, ← m_closedBall _ (by positivity) hfr]
  exact trMass_le hpsd Metric.isClosed_closedBall.measurableSet
    (Set.inter_subset_left.trans (hcell_subset_closedBall n z))

/-- The grid cells which miss `A_*` carry no mass: they meet `Ā_*` only on its null boundary. -/
theorem trMass_hcell_eq_zero (hpsd : ∀ E, MeasurableSet E → (m E).PosSemidef) {n : ℕ}
    {z : Fin d → ℤ} (hz : z ∉ cellIndex d (-((n : ℤ) + 2)) (-2))
    (hA : m (frontier (Metric.ball (0 : Vec d) ((3 : ℝ) ^ (-2 : ℤ) / 2))) = 0) :
    trMass m (hcell d n z) = 0 := by
  refine nonpos_iff_eq_zero.1 ((trMass_le hpsd (T := frontier (Metric.ball (0 : Vec d) ((3 : ℝ) ^ (-2 : ℤ) / 2)))
    isClosed_frontier.measurableSet ?_).trans_eq ?_)
  · intro x ⟨hx1, hx2⟩
    rw [cube_eq_ball, closure_ball _ (by positivity), ← closure_ball _ (by positivity)] at hx2
    rw [frontier, Metric.isOpen_ball.interior_eq]
    exact ⟨hx2, fun hb => hz (mem_cellIndex_of_mem_hcell hx1 (by rw [cube_eq_ball]; exact hb))⟩
  · rw [hA]; simp

/-- The total mass of `μ_tr` is at most `tr m (A_*)`. -/
theorem trMass_univ_le (hpsd : ∀ E, MeasurableSet E → (m E).PosSemidef)
    (hA : m (frontier (Metric.ball (0 : Vec d) ((3 : ℝ) ^ (-2 : ℤ) / 2))) = 0) :
    trMass m Set.univ ≤ ENNReal.ofReal (Matrix.trace (m (cube 0 (-2)))) := by
  rw [cube_eq_ball, ← m_closedBall _ (by positivity) hA]
  exact trMass_le hpsd Metric.isClosed_closedBall.measurableSet (by
    rw [Set.univ_inter, closure_cube_eq])

end IntermittentField.Dimension
