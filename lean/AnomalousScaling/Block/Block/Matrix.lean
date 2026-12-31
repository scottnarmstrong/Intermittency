module

public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Matrix.Normed
import AnomalousScaling.Block.Block.Moments
import Algsuperdiff.Assumptions.ShellField.J2Observable
import Mathlib.Probability.Independence.Integration

/-!
# The lagged factor of two independent fresh matrices

The matrix estimates in the proof of AZ Proposition 3.13(b) (`sections/10-block.tex:25-45`),
for `A = T'`, `B = T_z` and the one-shell part `Γ` of one of them.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization Book.Ch02
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Block

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem blk_matrixOperatorNorm_smul (c : ℝ) (A : Mat d) :
    matrixOperatorNorm (c • A) = |c| * matrixOperatorNorm A := by
  unfold matrixOperatorNorm
  rw [map_smul, norm_smul, Real.norm_eq_abs]

private theorem blk_matrixOperatorNorm_add_le (A B : Mat d) :
    matrixOperatorNorm (A + B) ≤ matrixOperatorNorm A + matrixOperatorNorm B := by
  unfold matrixOperatorNorm
  rw [map_add]
  exact norm_add_le _ _

theorem blk_aestronglyMeasurable_norm {A : Ω → Mat d} (hA : AEMeasurable A μ) :
    AEStronglyMeasurable (fun ω ↦ matrixOperatorNorm (A ω)) μ :=
  (Algsuperdiff.Frozen.Assumptions.ShellField.continuous_matrixOperatorNorm.measurable
    |>.comp_aemeasurable hA).aestronglyMeasurable

/-- A continuous operation on two a.e. measurable matrices is a.e. measurable. -/
theorem blk_aemeasurable_pair (F : Mat d → Mat d → Mat d)
    (hF : Continuous fun q : Mat d × Mat d ↦ F q.1 q.2) {A B : Ω → Mat d}
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) :
    AEMeasurable (fun ω ↦ F (A ω) (B ω)) μ := by
  have h : Continuous fun q : (Fin d → Fin d → ℝ) × (Fin d → Fin d → ℝ) ↦
      (F q.1 q.2 : Fin d → Fin d → ℝ) := hF
  have h' : Measurable fun q : Mat d × Mat d ↦ F q.1 q.2 := h.measurable
  exact h'.comp_aemeasurable (hA.prodMk hB)

/-- `E (I + A)(I + B) = I` for two independent centred matrices. -/
theorem blk_integral_product [IsProbabilityMeasure μ] {A B : Ω → Mat d} (h : IndepFun A B μ)
    (hA : ∀ a c, Integrable (fun ω ↦ A ω a c) μ ∧ ∫ ω, A ω a c ∂μ = 0)
    (hB : ∀ a c, Integrable (fun ω ↦ B ω a c) μ ∧ ∫ ω, B ω a c ∂μ = 0) :
    ∫ ω, (1 + A ω) * (1 + B ω) ∂μ = 1 := by
  have hev (a c : Fin d) : Measurable fun M : Mat d ↦ M a c :=
    (measurable_pi_apply c).comp (measurable_pi_apply a)
  have hind (a c e : Fin d) : IndepFun (fun ω ↦ A ω a e) (fun ω ↦ B ω e c) μ :=
    h.comp (hev a e) (hev e c)
  have hprod (a c e : Fin d) : Integrable (fun ω ↦ A ω a e * B ω e c) μ :=
    (hind a c e).integrable_mul (hA a e).1 (hB e c).1
  have he (a c : Fin d) : (fun ω ↦ ((1 + A ω) * (1 + B ω)) a c) = fun ω ↦
      (1 : Mat d) a c + A ω a c + B ω a c + ∑ e, A ω a e * B ω e c := by
    funext ω
    rw [add_mul, one_mul, mul_add, mul_one]
    simp only [Matrix.add_apply, Matrix.mul_apply]
    ring
  have h1 (a c : Fin d) : Integrable (fun ω ↦ (1 : Mat d) a c + A ω a c) μ :=
    (integrable_const _).add (hA a c).1
  have h2 (a c : Fin d) : Integrable (fun ω ↦ (1 : Mat d) a c + A ω a c + B ω a c) μ :=
    (h1 a c).add (hB a c).1
  have h3 (a c : Fin d) : Integrable (fun ω ↦ ∑ e, A ω a e * B ω e c) μ :=
    integrable_finsetSum _ fun e _ ↦ hprod a c e
  have hint (a c : Fin d) : Integrable (fun ω ↦ ((1 + A ω) * (1 + B ω)) a c) μ := by
    rw [he]
    exact (h2 a c).add (h3 a c)
  have hval (a c : Fin d) : ∫ ω, ((1 + A ω) * (1 + B ω)) a c ∂μ = (1 : Mat d) a c := by
    have h0 : ∫ ω, ∑ e, A ω a e * B ω e c ∂μ = 0 := by
      rw [integral_finsetSum _ fun e _ ↦ hprod a c e]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [(hind a c e).integral_fun_mul_eq_mul_integral (hA a e).1.aestronglyMeasurable
        (hB e c).1.aestronglyMeasurable, (hA a e).2, zero_mul]
    rw [he, integral_add (h2 a c) (h3 a c), integral_add (h1 a c) (hB a c).1,
      integral_add (integrable_const _) (hA a c).1, integral_const, (hA a c).2, (hB a c).2,
      h0, probReal_univ, one_smul, add_zero, add_zero, add_zero]
  funext a c
  have hF (a : Fin d) : Integrable (fun ω ↦ (((1 + A ω) * (1 + B ω) : Mat d) a)) μ :=
    Integrable.of_eval fun c ↦ hint a c
  exact (congrFun (eval_integral hF a) c).trans ((eval_integral (hint a) c).trans (hval a c))

/-- The estimates of AZ Proposition 3.13(b) for `P = (I + A)(I + B)` and the increment `Δ`,
which is `(I + A) Γ` or `Γ (I + B)`. -/
theorem blk_matrix_estimates [NeZero d] [IsProbabilityMeasure μ] {A B Γ Δ : Ω → Mat d}
    {s b p : ℝ} (hb : 0 < b) (hbs : b ≤ s) (hp : 1 ≤ p) (hsmall : 96 * p * s ^ 2 ≤ 1)
    (hsmall' : (96 * p * s) ^ 2 ≤ 1)
    (hA : AEMeasurable A μ) (hB : AEMeasurable B μ) (hΓ : AEMeasurable Γ μ)
    (eA : ∫⁻ ω, ENNReal.ofReal (Real.exp (‖matrixOperatorNorm (A ω)‖ ^ 2 / s ^ 2)) ∂μ ≤ 2)
    (eB : ∫⁻ ω, ENNReal.ofReal (Real.exp (‖matrixOperatorNorm (B ω)‖ ^ 2 / s ^ 2)) ∂μ ≤ 2)
    (eΓ : ∫⁻ ω, ENNReal.ofReal (Real.exp (‖matrixOperatorNorm (Γ ω)‖ ^ 2 / b ^ 2)) ∂μ ≤ 2)
    (hAB : IndepFun A B μ)
    (hΔ : (Δ =ᵐ[μ] (fun ω ↦ (1 + A ω) * Γ ω) ∧ IndepFun A Γ μ) ∨
      (Δ =ᵐ[μ] (fun ω ↦ Γ ω * (1 + B ω)) ∧ IndepFun Γ B μ)) :
    AEStronglyMeasurable Δ μ ∧
      eLpNorm (fun ω ↦ matrixOperatorNorm ((1 + A ω) * (1 + B ω) - 1)) 4 μ ≤
        ENNReal.ofReal (5 * s) ∧
      eLpNorm (fun ω ↦ matrixOperatorNorm (Δ ω)) 4 μ ≤ ENNReal.ofReal (4 * b) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p *
          (matrixOperatorNorm ((1 + A ω) * (1 + B ω) - 1) + matrixOperatorNorm (B ω) +
            matrixOperatorNorm (Δ ω)))) ∂μ ≤ ENNReal.ofReal 4 := by
  have hnorm : Measurable fun M : Mat d ↦ matrixOperatorNorm M :=
    Algsuperdiff.Frozen.Assumptions.ShellField.continuous_matrixOperatorNorm.measurable
  have hone (M : Mat d) : matrixOperatorNorm (1 + M) ≤ 1 + matrixOperatorNorm M :=
    (blk_matrixOperatorNorm_add_le _ _).trans_eq (by rw [matrixOperatorNorm_one])
  -- the factor `X_a` independent of the one-shell term
  have hX : ∃ Xa : Ω → ℝ,
      (Xa = (fun ω ↦ matrixOperatorNorm (A ω)) ∨ Xa = fun ω ↦ matrixOperatorNorm (B ω)) ∧
      IndepFun Xa (fun ω ↦ matrixOperatorNorm (Γ ω)) μ ∧ AEMeasurable Δ μ ∧
      ∀ᵐ ω ∂μ, matrixOperatorNorm (Δ ω) ≤ (1 + Xa ω) * matrixOperatorNorm (Γ ω) := by
    rcases hΔ with ⟨he, hi⟩ | ⟨he, hi⟩
    · have hF : AEMeasurable (fun ω ↦ (1 + A ω) * Γ ω) μ :=
        blk_aemeasurable_pair (fun X Y ↦ (1 + X) * Y) (by fun_prop) hA hΓ
      refine ⟨_, Or.inl rfl, hi.comp hnorm hnorm,
        hF.congr he.symm, he.mono fun ω h ↦ ?_⟩
      rw [h]
      exact (matrixOperatorNorm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hone _) (matrixOperatorNorm_nonneg _))
    · have hF : AEMeasurable (fun ω ↦ Γ ω * (1 + B ω)) μ :=
        blk_aemeasurable_pair (fun X Y ↦ X * (1 + Y)) (by fun_prop) hΓ hB
      refine ⟨_, Or.inr rfl, (hi.comp hnorm hnorm).symm,
        hF.congr he.symm, he.mono fun ω h ↦ ?_⟩
      rw [h]
      exact (matrixOperatorNorm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_left (hone _) (matrixOperatorNorm_nonneg _)).trans_eq
          (mul_comm _ _))
  obtain ⟨Xa, hXa, haY, hΔm, hΔle⟩ := hX
  have hPm : AEMeasurable (fun ω ↦ (1 + A ω) * (1 + B ω) - 1) μ :=
    blk_aemeasurable_pair (fun X Y ↦ (1 + X) * (1 + Y) - 1) (by fun_prop) hA hB
  have hUle (ω : Ω) : matrixOperatorNorm ((1 + A ω) * (1 + B ω) - 1) ≤
      matrixOperatorNorm (A ω) + matrixOperatorNorm (B ω) +
        matrixOperatorNorm (A ω) * matrixOperatorNorm (B ω) := by
    have he : (1 + A ω) * (1 + B ω) - 1 = A ω + B ω + A ω * B ω := by
      rw [add_mul, one_mul, mul_add, mul_one]
      abel
    rw [he]
    exact (blk_matrixOperatorNorm_add_le _ _).trans
      (add_le_add (blk_matrixOperatorNorm_add_le _ _) (matrixOperatorNorm_mul_le _ _))
  have hΔs : AEStronglyMeasurable Δ μ := by
    have h : AEStronglyMeasurable (fun ω ↦ (Δ ω : Fin d → Fin d → ℝ)) μ :=
      AEMeasurable.aestronglyMeasurable (β := Fin d → Fin d → ℝ) hΔm
    exact h
  exact ⟨hΔs, blk_scalar_estimates (μ := μ)
    (X₁ := fun ω ↦ matrixOperatorNorm (A ω)) (X₂ := fun ω ↦ matrixOperatorNorm (B ω))
    (Y := fun ω ↦ matrixOperatorNorm (Γ ω))
    (U := fun ω ↦ matrixOperatorNorm ((1 + A ω) * (1 + B ω) - 1))
    (V := fun ω ↦ matrixOperatorNorm (Δ ω)) hb hbs hp hsmall hsmall'
    (blk_aestronglyMeasurable_norm hA) (blk_aestronglyMeasurable_norm hB)
    (blk_aestronglyMeasurable_norm hΓ) (blk_aestronglyMeasurable_norm hPm)
    (blk_aestronglyMeasurable_norm hΔm)
    (fun _ ↦ matrixOperatorNorm_nonneg _) (fun _ ↦ matrixOperatorNorm_nonneg _)
    (fun _ ↦ matrixOperatorNorm_nonneg _) (fun _ ↦ matrixOperatorNorm_nonneg _)
    (fun _ ↦ matrixOperatorNorm_nonneg _) eA eB eΓ hXa (hAB.comp hnorm hnorm) haY
    (.of_forall hUle) hΔle⟩

end AnomalousScaling.Block
