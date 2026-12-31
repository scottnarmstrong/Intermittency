module

public import MatrixChaos.Composition.Double.Cells.Average
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Prod

/-! # Cell averages of a random field (`sections/07-pf-composition.tex:73`)

For a random matrix field `X ω y`, continuous in `y` and measurable in `ω`, the cell average is a
random matrix, and a moment bound for `X ω y - B ω` uniform over the cube passes to
`cellAverage (X ω) c u - B ω` (Jensen for each `ω`, then Tonelli).
-/

public section

open MeasureTheory Matrix
open scoped ENNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private theorem cells_measurable_frobNorm {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, Measurable fun a => M a i j) :
    Measurable fun a => frobNorm (M a) := by
  have : (fun a => frobNorm (M a)) = fun a => Real.sqrt (∑ i, ∑ j, M a i j * M a i j) := by
    funext a; simp only [frobNorm, frob_eq_sum_entries]
  rw [this]
  exact (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    (hM i j).mul (hM i j)).sqrt

/-- `(ω, y) ↦ X ω y i j` is jointly measurable. -/
private theorem cells_measurable_uncurry {X : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hXc : ∀ ω, Continuous (X ω)) (hXm : ∀ y i j, Measurable fun ω => X ω y i j) (i j : Fin d) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × Ω => X p.2 p.1 i j :=
  measurable_uncurry_of_continuous_of_measurable (u := fun y ω => X ω y i j)
    (fun ω => (continuous_apply j).comp ((continuous_apply i).comp (hXc ω))) (fun y => hXm y i j)

/-- The cell average of a random field is a random matrix. -/
theorem measurable_cellAverage_apply {X : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hXc : ∀ ω, Continuous (X ω)) (hXm : ∀ y i j, Measurable fun ω => X ω y i j)
    (c : EuclideanSpace ℝ (Fin d)) (u : ℝ) (i j : Fin d) :
    Measurable fun ω => cellAverage (X ω) c u i j := by
  simp only [cellAverage_apply]
  refine Measurable.const_mul ?_ _
  exact ((cells_measurable_uncurry hXc hXm i j).stronglyMeasurable.integral_prod_left'
    (μ := Measure.restrict volume (cellCube c u))).measurable

private theorem lintegral_frobNorm_cellAverage_sub_pow_le [SFinite P]
    {X : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hXc : ∀ ω, Continuous (X ω))
    (hXm : ∀ y i j, Measurable fun ω => X ω y i j) {B : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ i j, Measurable fun ω => B ω i j) (n : ℕ) (c : EuclideanSpace ℝ (Fin d)) (u : ℝ)
    {M : ℝ≥0∞} (hM : ∀ y ∈ cellCube c u,
      ∫⁻ ω, ENNReal.ofReal (frobNorm (X ω y - B ω) ^ n) ∂P ≤ M) :
    ∫⁻ ω, ENNReal.ofReal (frobNorm (cellAverage (X ω) c u - B ω) ^ n) ∂P ≤ M := by
  have hsub (ω) : Continuous fun y => X ω y - B ω := (hXc ω).sub continuous_const
  have hcont (ω) : Continuous fun y => frobNorm (X ω y - B ω) ^ n := by
    have := (continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one).comp (hsub ω)
    simpa only [Real.rpow_one, Function.comp_def] using this.fun_pow n
  have hpt (ω) : ENNReal.ofReal (frobNorm (cellAverage (X ω) c u - B ω) ^ n) ≤
      ENNReal.ofReal (Real.exp (d * u)) *
        ∫⁻ y in cellCube c u, ENNReal.ofReal (frobNorm (X ω y - B ω) ^ n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hcont ω).continuousOn.integrableOn_compact (isCompact_cellCube c u))
      (Filter.Eventually.of_forall fun y => pow_nonneg (frobNorm_nonneg _) _), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have := frobNorm_cellAverage_pow_le (F := fun y => X ω y - B ω) (hsub ω) n c u
    rwa [cellAverage_sub_const (hXc ω)] at this
  have hmeas : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (frobNorm (X p.1 p.2 - B p.1) ^ n) := by
    refine ENNReal.measurable_ofReal.comp ((cells_measurable_frobNorm fun i j => ?_).pow_const n)
    exact ((cells_measurable_uncurry hXc hXm i j).comp measurable_swap).sub
      ((hB i j).comp measurable_fst)
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (d * u)) *
        (∫⁻ y in cellCube c u, ENNReal.ofReal (frobNorm (X ω y - B ω) ^ n)) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (d * u)) *
        ∫⁻ y in cellCube c u, (∫⁻ ω, ENNReal.ofReal (frobNorm (X ω y - B ω) ^ n) ∂P) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lintegral_swap hmeas.aemeasurable]
    _ ≤ ENNReal.ofReal (Real.exp (d * u)) * ∫⁻ y in cellCube c u, M := by
      exact mul_le_mul_right (setLIntegral_mono' (isCompact_cellCube c u).measurableSet hM) _
    _ = M := by
      have h1 : ENNReal.ofReal (Real.exp (d * u)) * volume (cellCube c u) = 1 := by
        rw [volume_cellCube, ← ENNReal.ofReal_pow (Real.exp_pos _).le,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_nat_mul, ← Real.exp_add]
        simp
      rw [setLIntegral_const, mul_left_comm, h1, mul_one]

/-- **Jensen and Tonelli.** A moment bound for `X ω y - B ω`, uniform over the cube, passes to
the cell average. -/
theorem integral_frobNorm_cellAverage_sub_pow_le [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hXc : ∀ ω, Continuous (X ω))
    (hXm : ∀ y i j, Measurable fun ω => X ω y i j) {B : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hB : ∀ i j, Measurable fun ω => B ω i j) (n : ℕ) (c : EuclideanSpace ℝ (Fin d)) (u : ℝ)
    {M : ℝ} (hM : ∀ y ∈ cellCube c u,
      Integrable (fun ω => frobNorm (X ω y - B ω) ^ n) P ∧
        ∫ ω, frobNorm (X ω y - B ω) ^ n ∂P ≤ M) :
    Integrable (fun ω => frobNorm (cellAverage (X ω) c u - B ω) ^ n) P ∧
      ∫ ω, frobNorm (cellAverage (X ω) c u - B ω) ^ n ∂P ≤ M := by
  have hc : c ∈ cellCube c u := fun k => by simp; positivity
  have hM0 : 0 ≤ M := (integral_nonneg fun ω => pow_nonneg (frobNorm_nonneg _) _).trans (hM c hc).2
  have hl := lintegral_frobNorm_cellAverage_sub_pow_le (P := P) hXc hXm hB n c u
    (M := ENNReal.ofReal M) fun y hy => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hM y hy).1
        (Filter.Eventually.of_forall fun ω => pow_nonneg (frobNorm_nonneg _) _)]
      exact ENNReal.ofReal_le_ofReal (hM y hy).2
  have hmeas : Measurable fun ω => frobNorm (cellAverage (X ω) c u - B ω) ^ n :=
    (cells_measurable_frobNorm fun i j =>
      (measurable_cellAverage_apply hXc hXm c u i j).sub (hB i j)).pow_const n
  have h0 (ω : Ω) : 0 ≤ frobNorm (cellAverage (X ω) c u - B ω) ^ n :=
    pow_nonneg (frobNorm_nonneg _) _
  refine ⟨⟨hmeas.aestronglyMeasurable, ?_⟩, ?_⟩
  · simp only [HasFiniteIntegral, Real.enorm_of_nonneg (h0 _)]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall h0) hmeas.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hM0 hl

end MatrixChaos
