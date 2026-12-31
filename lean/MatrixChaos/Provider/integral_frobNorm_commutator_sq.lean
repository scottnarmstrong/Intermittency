module

public import MatrixChaos.Frozen.Defs.frobNorm
public import MatrixChaos.Frozen.Defs.HasCov
public import MatrixChaos.Frozen.Defs.isoTensor
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import MatrixChaos.Commutator.Moment.Fourth

/-! Proof of `MatrixChaos.integral_frobNorm_commutator_sq`: Proposition 5.2, (e.cmp.comm) second part: `[X₁, X₀]` is
skew-symmetric and `E|[X₁, X₀]|_F² = 2 d³ κ₀² σ_S⁴ / ((d - 1)(d + 2))`. -/

/-! For symmetric `X₁`, `X₀` one has `|[X₁, X₀]|_F² = 2 tr(X₁² X₀²) - 2 tr(X₁ X₀ X₁ X₀)`
(`sections/11-pf-comparisons.tex:28`); the two expectations are fourth moments. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X₀ X₁ : Ω → Matrix (Fin d) (Fin d) ℝ}

private theorem frobNorm_commutator_sq {a b : Matrix (Fin d) (Fin d) ℝ} (ha : aᵀ = a)
    (hb : bᵀ = b) :
    frobNorm (a * b - b * a) ^ 2 =
      2 * (a * a * (b * b)).trace - 2 * (a * b * (a * b)).trace := by
  have h0 : 0 ≤ frob (a * b - b * a) (a * b - b * a) := by
    simp only [frob, trace, diag_apply, mul_apply, transpose_apply]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [frobNorm, Real.sq_sqrt h0, frob, transpose_sub, transpose_mul, transpose_mul, ha, hb]
  have h₁ : (a * b * (b * a)).trace = (a * a * (b * b)).trace := by
    rw [← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have h₂ : (b * a * (a * b)).trace = (a * a * (b * b)).trace := by
    rw [trace_mul_comm, ← h₁]
  have h₃ : (b * a * (b * a)).trace = (a * b * (a * b)).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
    h₁, h₂, h₃]
  ring

/-- Proposition 5.2, (e.cmp.comm) second part and the clause after it: `[X₁, X₀]` is
skew-symmetric and `E[|[X₁, X₀]|_F²] = 2 d³ κ₀² σ_S⁴ / ((d - 1)(d + 2))`. -/
theorem integral_frobNorm_commutator_sq (hd : 2 ≤ d) {σS2 κ₀ : ℝ} (hS : 0 < σS2)
    (hκ₀ : 0 < κ₀) (_hG₀ : HasGaussianLaw X₀ P) (_hG₁ : HasGaussianLaw X₁ P)
    (hc₀ : HasCov P X₀ (κ₀ • isoTensor d σS2 0)) (hc₁ : HasCov P X₁ (κ₀ • isoTensor d σS2 0))
    (hind : IndepFun X₀ X₁ P) (hp₀ : ∀ ω, (X₀ ω)ᵀ = X₀ ω ∧ (X₀ ω).trace = 0)
    (hp₁ : ∀ ω, (X₁ ω)ᵀ = X₁ ω ∧ (X₁ ω).trace = 0) :
    (∀ ω, (X₁ ω * X₀ ω - X₀ ω * X₁ ω)ᵀ = -(X₁ ω * X₀ ω - X₀ ω * X₁ ω)) ∧
    Integrable (fun ω => frobNorm (X₁ ω * X₀ ω - X₀ ω * X₁ ω) ^ 2) P ∧
    ∫ ω, frobNorm (X₁ ω * X₀ ω - X₀ ω * X₁ ω) ^ 2 ∂P =
      2 * (d : ℝ) ^ 3 * κ₀ ^ 2 * σS2 ^ 2 / (((d : ℝ) - 1) * (d + 2)) := by
  have _ : IsProbabilityMeasure P := inferInstance -- binder of the statement
  have hA := Commutator.integral_trace_sq_mul_sq hd hc₀ hc₁ hind
  have hB := Commutator.integral_trace_mul_mul_self hd hc₀ hc₁ hind
  have heq : (fun ω => frobNorm (X₁ ω * X₀ ω - X₀ ω * X₁ ω) ^ 2) = fun ω =>
      2 * (X₁ ω * X₁ ω * (X₀ ω * X₀ ω)).trace - 2 * (X₁ ω * X₀ ω * (X₁ ω * X₀ ω)).trace :=
    funext fun ω => frobNorm_commutator_sq (hp₁ ω).1 (hp₀ ω).1
  refine ⟨fun ω => ?_, ?_, ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, (hp₀ ω).1, (hp₁ ω).1, neg_sub]
  · rw [heq]
    exact (hA.1.const_mul 2).sub (hB.1.const_mul 2)
  · rw [heq, integral_sub (hA.1.const_mul 2) (hB.1.const_mul 2), integral_const_mul,
      integral_const_mul, hA.2, hB.2]
    have h2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have h1 : (d : ℝ) - 1 ≠ 0 := by linarith
    have h3 : (d : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

end MatrixChaos.Provider
