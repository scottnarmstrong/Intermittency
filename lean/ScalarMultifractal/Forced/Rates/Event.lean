module

public import AnomalousScaling.Frozen.Defs.cube
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import SpontaneousStochasticity.Interfaces.Energyform
import IntermittentField.Exponents.Dimension.Cells
import IntermittentField.Inviscid.Bridge.Cutoff
import ScalarMultifractal.Forced.Measure.Converge
import SpontaneousStochasticity.Closed.EventSupport

/-!
# The event of positive dissipation in a window

`sections/02-results.tex:269` and `sections/14-forced.tex:163` (printed Section 13). `∫ χ dμ_θ` is a
random variable for the completed law, so the event `{∫ χ dμ_θ > 0}` is null measurable; and on it
one cube of a countable family, with closure in `{χ > 0}`, has positive mass.
-/

public section

open MeasureTheory Homogenization TopologicalSpace Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField
open SpontaneousStochasticity SpontaneousStochasticity.Interfaces.Energyform

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- If `∫ χ dμ > 0`, one of the cubes with centres in a dense sequence and triadic side lengths has
closure in `{χ > 0}` and positive mass. -/
theorem exists_cube_measure_pos {μ : Measure (Vec d)} {χ : Vec d → ℝ} (hχ : Continuous χ)
    (h : 0 < ∫ x, χ x ∂μ) :
    ∃ (i : ℕ) (m : ℤ), closure (cube (denseSeq (Vec d) i) m) ⊆ {x | 0 < χ x} ∧
      0 < μ (cube (denseSeq (Vec d) i) m) := by
  have ho : IsOpen {x | 0 < χ x} := isOpen_lt continuous_const hχ
  have hμ : μ {x | 0 < χ x} ≠ 0 := fun h0 ↦ h.not_ge (integral_nonpos_of_ae
    ((measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx ↦ not_lt.1 hx))
  obtain ⟨x, hx, hpos⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure hμ
  rw [ho.nhdsWithin_eq hx] at hpos
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 ho x hx
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (1 / 3 : ℝ) < 1)
  have hk' : (3 : ℝ) ^ (-(k : ℤ)) < δ := by rwa [zpow_neg, zpow_natCast, ← one_div, ← one_div_pow]
  have h3 : (0 : ℝ) < 3 ^ (-(k : ℤ)) := by positivity
  obtain ⟨i, hi⟩ := (denseRange_denseSeq (Vec d)).exists_dist_lt x (half_pos h3)
  refine ⟨i, -(k : ℤ), ?_, hpos _ ?_⟩
  · rw [Dimension.closure_cube_eq]
    refine fun y hy ↦ hball (Metric.mem_ball.2 ?_)
    have := dist_triangle y (denseSeq (Vec d) i) x
    rw [Metric.mem_closedBall] at hy
    rw [dist_comm x] at hi
    linarith only [this, hy, hi, hk']
  · rw [Dimension.cube_eq_ball]
    exact Metric.isOpen_ball.mem_nhds hi

/-- **`∫ χ dμ_θ` is measurable for the completed law**, for every `χ ∈ C_c^∞`: it is the limit in
probability of the viscous dissipations, which are measurable. -/
theorem aemeasurable_integral_dissipationMeasure (hd : 2 ≤ d) {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32)
    {P : ProbabilityMeasure (ShellSequence d)} {lam : ℝ} (hlam : 0 < lam)
    {f : Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d)))}
    {μθ : (ℤ → ShellField d) → Measure (Vec d)}
    {g : {v : ℝ // 0 < v} → (ℤ → ShellField d) → Lp ℝ 2 (volume.restrict (Set.univ : Set (Vec d))) ×
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (Vec d))}
    (hg : ∀ᵐ ω ∂P.toMeasure, ∃ hω : ShellField.negateSequence ω ∈ OmegaReg d γ, ∀ ν,
      isWholeSpaceWeakResolvent hγ ⟨_, hω⟩ ν lam f (g ν ω))
    {χ : Vec d → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)
    (hlim : TendstoInMeasure P.toMeasure (fun ν ω ↦ ∫ x, χ x * (ν.1 * ‖(g ν ω).2 x‖ ^ 2))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (fun ω ↦ ∫ x, χ x ∂μθ ω)) :
    AEMeasurable (fun ω ↦ ∫ x, χ x ∂μθ ω) P.toMeasure := by
  have : (comap (Subtype.val : {v : ℝ // 0 < v} → ℝ) (𝓝[>] (0 : ℝ))).NeBot :=
    Closed.closedCube_positiveViscosity_neBot
  exact hlim.aemeasurable (aemeasurable_dissipation hd hγ hlam hg hχ hχc)

end ScalarMultifractal.Forced
