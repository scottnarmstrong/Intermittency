module

public import IntermittentField.Inviscid.Measure.Total

/-!
# The trace `τ^ν` as a `Measure`

`ivmeasA_trace M ν ω` is the finite measure `ivmeasA_dens · dx` on `D`; on measurable sets it is
`ivmeasA_tau`. It is carried by `D̄` and has total mass `≤ d R_ν²` (Lemma 7.1(i)).
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology Metric
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- The trace `τ^ν` as a measure on `Vec d`. -/
@[expose] noncomputable def ivmeasA_trace (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    Measure (Vec d) :=
  (volume.restrict (ball (0 : Vec d) (1 / 2))).withDensity (ivmeasA_dens M ν ω)

/-- On measurable sets the measure `ivmeasA_trace` is `ivmeasA_tau`. -/
theorem ivmeasA_trace_apply (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d)
    {E : Set (Vec d)} (hE : MeasurableSet E) : ivmeasA_trace M ν ω E = ivmeasA_tau M ν ω E := by
  unfold ivmeasA_trace ivmeasA_tau
  rw [withDensity_apply' _ _, Measure.restrict_restrict hE, ivmeasA_cube_zero, Set.inter_comm]

/-- The trace measure is finite, of mass at most `d R_ν²`. -/
theorem ivmeasA_trace_univ_le (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    ivmeasA_trace M ν ω Set.univ ≤ ENNReal.ofReal (d * ivpre_R M ν ω ^ 2) := by
  rw [ivmeasA_trace_apply M ν ω MeasurableSet.univ]; exact ivmeasA_tau_le M ν ω _

instance (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    IsFiniteMeasure (ivmeasA_trace M ν ω) :=
  ⟨lt_of_le_of_lt (ivmeasA_trace_univ_le M ν ω) ENNReal.ofReal_lt_top⟩

/-- The trace measure is carried by `D̄`. -/
theorem ivmeasA_trace_compl (M : ABKModel d) (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) :
    ivmeasA_trace M ν ω (closedBall (0 : Vec d) (1 / 2))ᶜ = 0 := by
  rw [ivmeasA_trace_apply M ν ω isClosed_closedBall.measurableSet.compl]
  unfold ivmeasA_tau
  rw [ivmeasA_cube_zero]
  have h : (closedBall (0 : Vec d) (1 / 2))ᶜ ∩ ball (0 : Vec d) (1 / 2) = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy ↦ hy.1 (ball_subset_closedBall hy.2)
  rw [h]; simp

end IntermittentField
