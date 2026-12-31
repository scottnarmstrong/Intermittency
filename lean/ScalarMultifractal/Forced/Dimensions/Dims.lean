module

public import AnomalousScaling.Frozen.Defs.latticePt
public import MatrixChaos.Frozen.Defs.lowerDimH
public import MatrixChaos.Frozen.Defs.lowerDimP
public import MatrixChaos.Frozen.Defs.lowerLocalDim
public import MatrixChaos.Frozen.Defs.upperDimH
public import MatrixChaos.Frozen.Defs.upperDimP
public import MatrixChaos.Frozen.Defs.upperLocalDim
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.OpenPos
import ScalarMultifractal.Dimension.Measures.Domination
import ScalarMultifractal.Dimension.Upper.DimUpper
import ScalarMultifractal.Dimension.Upper.TwoSided
import ScalarMultifractal.Frozen.traceMeasure_apply

/-! # From local dimensions to the dimensions of a measure and of its restrictions

Source: *The multifractal structure*, `sections/14-forced.tex:257`, the second half of "Dimensions"
in the proof of Proposition 13.6(c), for one sample. The local dimensions of `μ|_O` are those of `μ`
at almost every point, so the bounds pass to every open `O`. -/

public section

open MeasureTheory Filter Topology Homogenization AnomalousScaling MatrixChaos
open scoped ENNReal

namespace ScalarMultifractal.Forced

variable {d : ℕ}

/-- Every finite measure is the trace of a matrix measure. -/
private theorem exists_traceMeasure_eq [NeZero d] (μ : Measure (Vec d)) [IsFiniteMeasure μ] :
    ∃ (A : VectorMeasure (Vec d) (Mat d)) (hA : ∀ E, MeasurableSet E → (A E).PosSemidef),
      traceMeasure A hA = μ := by
  let φ : ℝ →+ Mat d := AddMonoidHom.mk' (fun c ↦ (c * (d : ℝ)⁻¹) • (1 : Mat d)) fun a b ↦ by
    rw [add_mul, add_smul]
  have hφ : Continuous φ := (continuous_id.mul_const _).smul continuous_const
  have he {E : Set (Vec d)} (hE : MeasurableSet E) :
      μ.toSignedMeasure.mapRange φ hφ E = (μ.real E * (d : ℝ)⁻¹) • (1 : Mat d) := by
    rw [VectorMeasure.mapRange_apply, Measure.toSignedMeasure_apply_measurable hE]
    rfl
  have hA (E : Set (Vec d)) (hE : MeasurableSet E)
    : (μ.toSignedMeasure.mapRange φ hφ E).PosSemidef := by
    rw [he hE]
    exact Matrix.PosSemidef.one.smul (by positivity)
  refine ⟨_, hA, Measure.ext fun E hE ↦ ?_⟩
  rw [traceMeasure_apply hA hE, he hE, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul,
    inv_mul_cancel_right₀ (Nat.cast_ne_zero.2 (NeZero.ne d)), ofReal_measureReal]

/-- **The dimensions of a measure and of its restrictions** from bounds for the local dimensions,
for one sample: if `a ≤ dim_loc(μ, ·)` and `Dim_loc(μ, ·) ≤ b < d` almost everywhere and `μ ≠ 0`,
then `μ` is singular and the four Hausdorff and packing dimensions of `μ` and of `μ|_O`, for every
open `O` with `μ(O) > 0`, lie in `[a, b]`. -/
theorem dimensions_restrict_of_ae [NeZero d] {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hbd : b < d) (hlow : ∀ᵐ x ∂μ, (a : EReal) ≤ lowerLocalDim μ x)
    (hup : ∀ᵐ x ∂μ, upperLocalDim μ x ≤ b) :
    μ ⟂ₘ volume ∧
    (∀ D ∈ ({lowerDimH μ hμ, upperDimH μ hμ, lowerDimP μ hμ, upperDimP μ hμ} : Set EReal),
      (a : EReal) ≤ D ∧ D ≤ b) ∧
    ∀ O : Set (Vec d), IsOpen O → 0 < μ O → ∃ hO : μ.restrict O ≠ 0,
      ∀ D ∈ ({lowerDimH (μ.restrict O) hO, upperDimH (μ.restrict O) hO, lowerDimP (μ.restrict O) hO,
        upperDimP (μ.restrict O) hO} : Set EReal), (a : EReal) ≤ D ∧ D ≤ b := by
  refine ⟨?_, Dimension.Upper.dimensions_mem_of_ae hμ ha hb hlow hup, fun O _ hO ↦ ?_⟩
  · obtain ⟨A, hA, rfl⟩ := exists_traceMeasure_eq μ
    exact (Dimension.Upper.upper_dimensions_of_ae_le hA hμ hb hbd hup).2.2.2.2
  have hloc := Dimension.Measures.ae_localDim_eq_of_le (Measure.restrict_le_self (μ := μ) (s := O))
  refine ⟨fun h ↦ hO.ne' (Measure.restrict_eq_zero.1 h),
    Dimension.Upper.dimensions_mem_of_ae _ ha hb ?_ ?_⟩
  · filter_upwards [hloc, ae_restrict_of_ae hlow] with x h1 h2
    rwa [h1.1]
  · filter_upwards [hloc, ae_restrict_of_ae hup] with x h1 h2
    rwa [h1.2]

/-- A continuous function `f ≠ 0` which vanishes at infinity is not constant on a large ball: there
is a smooth `χ ≥ 0` with compact support such that `f` is not almost everywhere constant on a
connected component of `{χ > 0}`. -/
theorem exists_test_not_const (hd : 0 < d) {f : Vec d → ℝ} (hf : Continuous f)
    (hf0 : Tendsto f (cocompact (Vec d)) (𝓝 0)) (hne : f ≠ 0) :
    ∃ χ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ x, 0 ≤ χ x) ∧ ∃ x₀, 0 < χ x₀ ∧
      ¬∃ c : ℝ, ∀ᵐ y ∂volume.restrict (connectedComponentIn {y | 0 < χ y} x₀), f y = c := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, f y₀ ≠ f x₀ := (hf0.eventually_ne (Ne.symm hx₀)).exists
  let R : ℝ := max ‖x₀‖ ‖y₀‖ + 1
  have hx : x₀ ∈ Metric.ball (0 : Vec d) R :=
    mem_ball_zero_iff.2 (lt_add_of_le_of_pos (le_max_left _ _) one_pos)
  have hy : y₀ ∈ Metric.ball (0 : Vec d) R :=
    mem_ball_zero_iff.2 (lt_add_of_le_of_pos (le_max_right _ _) one_pos)
  obtain ⟨χ, hχU, hχ, hχ01⟩ :=
    (Metric.isOpen_ball (x := (0 : Vec d)) (ε := R)).exists_contDiff_support_eq (n := ⊤)
  have h0 (x : Vec d) : 0 ≤ χ x := (hχ01 ⟨x, rfl⟩).1
  have hset : {y | 0 < χ y} = Metric.ball 0 R := by
    rw [← hχU]
    ext y
    exact (h0 y).lt_iff_ne'
  refine ⟨χ, hχ, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    (hχU.trans_subset Metric.ball_subset_closedBall), h0, x₀, by rwa [← hset] at hx, ?_⟩
  rintro ⟨c, hc⟩
  rw [hset, (convex_ball (0 : Vec d) R).isPreconnected.connectedComponentIn hx] at hc
  have h := Measure.eqOn_open_of_ae_eq hc Metric.isOpen_ball hf.continuousOn continuousOn_const
  exact hy₀ ((h hy).trans (h hx).symm)

end ScalarMultifractal.Forced
