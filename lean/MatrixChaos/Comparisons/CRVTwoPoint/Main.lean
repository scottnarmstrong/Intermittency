module

public import MatrixChaos.Comparisons.CRVTwoPoint.Model
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Comparisons.CRVTwoPoint.Tilt
import MatrixChaos.Triadic.Mart.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # The two-point function of an arbitrary pair

For a pair `(X, Y)` with data `(s, k)` on any probability space, `tr(e^X e^Y)` and `tr e^X` are
integrable, `E[tr(e^X e^Y)] = crvTwoPoint d θ s k · (d⁻¹ E[tr e^X])²`, and `E[tr e^X]` is positive
and depends on `s` only. The same is stated for the values of a field `IsCRVField`. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Comparisons

variable {d : ℕ}

/-- `tr(e^A e^B) ≥ 0` for symmetric matrices `A`, `B`. -/
theorem trace_exp_mul_exp_nonneg {A B : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A) (hB : Bᵀ = B) :
    0 ≤ (NormedSpace.exp A * NormedSpace.exp B).trace := by
  have h (M : Matrix (Fin d) (Fin d) ℝ) (hM : Mᵀ = M) : ∃ N : Matrix (Fin d) (Fin d) ℝ,
      Nᵀ = N ∧ NormedSpace.exp M = N * N := by
    refine ⟨NormedSpace.exp ((2⁻¹ : ℝ) • M), ?_, ?_⟩
    · rw [← Matrix.exp_transpose, transpose_smul, hM]
    · rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
      norm_num
  obtain ⟨a, ha, hAa⟩ := h A hA
  obtain ⟨b, hb, hBb⟩ := h B hB
  have e : (NormedSpace.exp A * NormedSpace.exp B).trace = ((a * b)ᵀ * (a * b)).trace := by
    rw [hAa, hBb, transpose_mul, ha, hb, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e, Matrix.trace]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  exact Finset.sum_nonneg fun j _ => mul_self_nonneg _

private theorem trace_exp_pos (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = A) :
    0 < (NormedSpace.exp A).trace := by
  rw [crvExp_eq hd, trace_smul, smul_eq_mul]
  exact mul_pos (crvJ_pos hd A) (zero_lt_one.trans_le (one_le_trace_crvH hd hA))

private theorem abs_exp_entry_le (A : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    |NormedSpace.exp A i j| ≤ 2 * Real.exp (2 * frobNorm A) := by
  have h1 := (abs_apply_le_frobNorm (NormedSpace.exp A - NormedSpace.exp 0) i j).trans
    (Triadic.frobNorm_exp_sub_le A 0)
  have h0 : frobNorm (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by simp [frobNorm, frob]
  have hA := frobNorm_nonneg A
  rw [sub_zero, h0, add_zero, NormedSpace.exp_zero, Matrix.sub_apply] at h1
  have h2 : |(1 : Matrix (Fin d) (Fin d) ℝ) i j| ≤ 1 := by
    rw [one_apply]; split_ifs <;> simp
  have h3 : frobNorm A * Real.exp (frobNorm A) ≤ Real.exp (2 * frobNorm A) := by
    rw [two_mul, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (frobNorm A)])
      (Real.exp_pos _).le
  have h4 : 1 ≤ Real.exp (2 * frobNorm A) := Real.one_le_exp (by positivity)
  have h5 := abs_add_le (NormedSpace.exp A i j - (1 : Matrix (Fin d) (Fin d) ℝ) i j)
    ((1 : Matrix (Fin d) (Fin d) ℝ) i j)
  rw [sub_add_cancel] at h5
  linarith

private theorem continuous_trace_exp_mul_exp :
    Continuous fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      (NormedSpace.exp p.1 * NormedSpace.exp p.2).trace :=
  ((Triadic.continuous_matrixExp.comp continuous_fst).mul
    (Triadic.continuous_matrixExp.comp continuous_snd)).matrix_trace

private theorem continuous_trace_exp_fst :
    Continuous fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      (NormedSpace.exp p.1).trace :=
  (Triadic.continuous_matrixExp.comp continuous_fst).matrix_trace

namespace IsCRVPair

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → Matrix (Fin d) (Fin d) ℝ}
  {θ s k : ℝ}

/-- `tr(e^X e^Y)` is integrable. -/
theorem integrable_trace_exp_mul_exp (h : IsCRVPair P X Y θ s k) (hd : 2 ≤ d)
    (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) :
    Integrable (fun ω => (NormedSpace.exp (X ω) * NormedSpace.exp (Y ω)).trace) P := by
  have hsec := crv_secondCountable_matrix (d := d)
  have hk := h.abs_le (by omega)
  have hm := continuous_trace_exp_mul_exp (d := d).measurable
  refine ((h.identDistrib (isCRVPair_crvModel hd hθ hk)).comp hm).integrable_iff.2 ?_
  refine ((integrable_exp_crvModel hd hθ (2 * (2 * √s))).const_mul (d ^ 2 * (2 * 2))).mono'
    (hm.comp (measurable_crvCoupling s k)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  obtain ⟨h1, h2⟩ := frobNorm_crvCoupling_le hk z
  refine (crv_abs_trace_mul_le (by positivity) (abs_exp_entry_le (crvCoupling s k z).1)
    (abs_exp_entry_le (crvCoupling s k z).2)).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)

/-- `tr e^X` is integrable. -/
theorem integrable_trace_exp (h : IsCRVPair P X Y θ s k) (hd : 2 ≤ d)
    (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) :
    Integrable (fun ω => (NormedSpace.exp (X ω)).trace) P := by
  have hsec := crv_secondCountable_matrix (d := d)
  have hk := h.abs_le (by omega)
  have hm := continuous_trace_exp_fst (d := d).measurable
  refine ((h.identDistrib (isCRVPair_crvModel hd hθ hk)).comp hm).integrable_iff.2 ?_
  refine ((integrable_exp_crvModel hd hθ (2 * √s)).const_mul (d * 2)).mono'
    (hm.comp (measurable_crvCoupling s k)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  refine (crv_abs_trace_le (abs_exp_entry_le (crvCoupling s k z).1)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (by linarith [(frobNorm_crvCoupling_le hk z).1])) (by positivity)

/-- `E[tr e^X] > 0`. -/
theorem integral_trace_exp_pos (h : IsCRVPair P X Y θ s k) (hd : 2 ≤ d)
    (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) :
    0 < ∫ ω, (NormedSpace.exp (X ω)).trace ∂P := by
  have hP := h.gaussian.isProbabilityMeasure
  have hpos : ∀ᵐ ω ∂P, 0 < (NormedSpace.exp (X ω)).trace :=
    h.symm_left.mono fun ω hω => trace_exp_pos (by omega) hω
  rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun ω hω => hω.le)
    (h.integrable_trace_exp hd hθ)]
  have hs : ∀ᵐ ω ∂P, ω ∈ Function.support fun ω => (NormedSpace.exp (X ω)).trace :=
    hpos.mono fun ω hω => hω.ne'
  refine pos_iff_ne_zero.2 fun h0 => ?_
  obtain ⟨ω, h1, h2⟩ := (hs.and (measure_eq_zero_iff_ae_notMem.1 h0)).exists
  exact h2 h1

/-- `E[tr e^X]` depends on `s` (and `θ`) only. -/
theorem integral_trace_exp_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {X' Y' : Ω' → Matrix (Fin d) (Fin d) ℝ} {k' : ℝ} (h : IsCRVPair P X Y θ s k)
    (h' : IsCRVPair P' X' Y' θ s k') :
    ∫ ω, (NormedSpace.exp (X ω)).trace ∂P = ∫ ω, (NormedSpace.exp (X' ω)).trace ∂P' := by
  have hsec := crv_secondCountable_matrix (d := d)
  exact ((h.diag.identDistrib h'.diag).comp continuous_trace_exp_fst.measurable).integral_eq

/-- **The two-point function of a pair**: `E[tr(e^X e^Y)] = F(s, k) (d⁻¹ E[tr e^X])²`, where
`F = crvTwoPoint d θ`. -/
theorem integral_trace_exp_mul_exp (h : IsCRVPair P X Y θ s k) (hd : 2 ≤ d)
    (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) :
    ∫ ω, (NormedSpace.exp (X ω) * NormedSpace.exp (Y ω)).trace ∂P =
      crvTwoPoint d θ s k * ((d : ℝ)⁻¹ * ∫ ω, (NormedSpace.exp (X ω)).trace ∂P) ^ 2 := by
  have hsec := crv_secondCountable_matrix (d := d)
  have hk := h.abs_le (by omega)
  have hs : |s| ≤ s := (abs_of_nonneg ((abs_nonneg k).trans hk)).le
  have h1 := ((h.identDistrib (isCRVPair_crvModel hd hθ hk)).comp
    continuous_trace_exp_mul_exp.measurable).integral_eq
  have h2 := h.integral_trace_exp_eq (isCRVPair_crvModel hd hθ hs)
  have h3 := h.integral_trace_exp_pos hd hθ
  have hd' : (0 : ℝ) < d := by positivity
  rw [crvTwoPoint, ← h2, div_mul_cancel₀ _ (by positivity)]
  exact h1

end IsCRVPair

/-- `F(s, k) ≥ 0` for `|k| ≤ s`. -/
theorem crvTwoPoint_nonneg (hd : 2 ≤ d) {θ : ℝ} (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1)))
    {s k : ℝ} (hk : |k| ≤ s) : 0 ≤ crvTwoPoint d θ s k := by
  have h := isCRVPair_crvModel hd hθ hk
  refine div_nonneg (integral_nonneg_of_ae ?_) (sq_nonneg _)
  filter_upwards [h.symm_left, h.symm_right] with z h1 h2
  exact trace_exp_mul_exp_nonneg h1 h2

/-- The two-point function of a field of [CRV13], normalized as in `crvMass`. -/
theorem _root_.MatrixChaos.IsCRVField.integral_trace_exp_mul_exp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {θ : ℝ}
    {Keps : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsCRVField P X θ Keps) (hd : 2 ≤ d)
    (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1))) (x y : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (NormedSpace.exp (X ω x) * NormedSpace.exp (X ω y)).trace ∂P =
      crvTwoPoint d θ (Keps 0) (Keps (x - y)) *
        ((d : ℝ)⁻¹ * ∫ ω, (NormedSpace.exp (X ω 0)).trace ∂P) ^ 2 := by
  rw [(h.isCRVPair x y).integral_trace_exp_mul_exp hd hθ,
    (h.isCRVPair x y).integral_trace_exp_eq (h.isCRVPair 0 0)]

end MatrixChaos.Comparisons
