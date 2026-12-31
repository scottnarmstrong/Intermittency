module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import AZCondensed.Frozen.Defs.blockLength
import AZCondensed.Fresh.Multiplier.MomentCorrections
import AZCondensed.Fresh.Multiplier.Scale
import AZCondensed.Fresh.Multiplier.Variance

/-! Quadratic approximation for the logarithmic norm moment. -/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace AZCondensed.Fresh.Multiplier

/-- Equation (4.42). The log norm moment of a unit vector perturbed by independent symmetric
summands is approximated by the given quadratic contraction. -/
theorem exists_abs_log_integral_norm_add_rpow_sub_quadratic_le
    (J : ℕ) {K A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
      {μ : Measure Ω} [IsProbabilityMeasure μ],
    ∀ (X : ι → Ω → E), iIndepFun X μ →
    (∀ i, IdentDistrib (X i) (fun ω ↦ -X i ω) μ μ) →
    (∀ i, MemLp (X i) 2 μ) →
    (∀ i (q : ℝ), 1 ≤ q → Integrable (fun ω ↦ ‖X i ω‖ ^ q) μ ∧
      (∫ ω, ‖X i ω‖ ^ q ∂μ) ^ (1 / q) ≤ K * Real.sqrt (q * γ)) →
    let g := Fintype.card ι
    1 ≤ g → (g : ℝ) ≤ 3 * J * (blockLength γ : ℝ) →
    ∀ (p : ℝ) (η : E), 2 ≤ p → p ^ 2 * γ * g ≤ 1 → ‖η‖ = 1 →
    let Y (ω : Ω) := ∑ i, X i ω
    let δ := γ * (g : ℝ)
    Integrable (fun ω ↦ ‖Y ω‖ ^ 6) μ →
    Integrable (fun ω ↦ Real.exp (2 * p * ‖Y ω‖)) μ →
    Real.sqrt (∫ ω, ‖Y ω‖ ^ 2 ∂μ) ≤ A * Real.sqrt δ →
    Real.sqrt (∫ ω, ‖Y ω‖ ^ 6 ∂μ) ≤ B * δ ^ (3 / 2 : ℝ) →
    Real.sqrt (∫ ω, Real.exp (2 * p * ‖Y ω‖) ∂μ) ≤ D →
    |Real.log (∫ ω, ‖η + Y ω‖ ^ p ∂μ) -
      p / 2 * (∫ ω, ‖Y ω‖ ^ 2 + (p - 2) * ⟪η, Y ω⟫_ℝ ^ 2 ∂μ)| ≤ C * p ^ 2 * γ := by
  obtain ⟨C, γ₀, hC, hγ₀, hγ₀max, hs⟩ := exists_fresh_small_parameter_bound J
  let M := A * D * (A ^ 2 / 2 + 2 * B * D) + 2 * B * D + 4 * K ^ 4 + 1
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨M * C, γ₀, mul_pos hM hC, hγ₀, hγ₀max, ?_⟩
  intro γ hγ hγmax Ω E ι _ _ _ _ _ _ _ μ _ X hind hsym hLp hm
    g hg hgmax p η hp hpg hη Y δ h6 he h2le h6le hele
  have hp0 : 0 ≤ p := by linarith
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hps : p * Real.sqrt δ ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow, Real.sq_sqrt hδ, one_pow]
    simpa only [δ, mul_assoc] using hpg
  have hY : MemLp Y 2 μ := memLp_finsetSum _ fun i _ ↦ hLp i
  have hc : ∫ ω, Y ω ∂μ = 0 := by
    change (∫ ω, ∑ i, X i ω ∂μ) = 0
    rw [integral_finsetSum _ fun i _ ↦ (hLp i).integrable (by norm_num)]
    simp only [fun i ↦ integral_eq_zero_of_identDistrib_neg (hsym i), Finset.sum_const_zero]
  have hlog := abs_log_integral_norm_add_rpow_sub_log_integral_exp_sub_moment_le_scale
    hp hη hδ hA hB hps hY hc h6 he h2le h6le hele
  have herr := abs_integral_norm_add_rpow_sub_exp_sub_quadratic_le_scale
    hp hη hδ hB hY h6 he h6le hele
  have hproj := (abs_log_integral_exp_inner_sum_sub_half_second_moment_le hind hsym
    hγ.le hp0 hη hLp hm).2
  let a := ∫ ω, ‖η + Y ω‖ ^ p ∂μ
  let b := ∫ ω, Real.exp (p * ⟪η, Y ω⟫_ℝ) ∂μ
  let Q := ∫ ω, ‖Y ω‖ ^ 2 - 2 * ⟪η, Y ω⟫_ℝ ^ 2 ∂μ
  let R := ∫ ω, ⟪η, Y ω⟫_ℝ ^ 2 ∂μ
  have hnorm := hY.integrable_norm_pow (show (2 : ℕ) ≠ 0 by decide)
  have hinner : Integrable (fun ω ↦ ⟪η, Y ω⟫_ℝ ^ 2) μ :=
    (memLp_two_iff_integrable_sq
      (hY.const_inner η).aestronglyMeasurable).mp (hY.const_inner η)
  have hrewrite :
      p / 2 * (∫ ω, ‖Y ω‖ ^ 2 + (p - 2) * ⟪η, Y ω⟫_ℝ ^ 2 ∂μ) =
        p / 2 * Q + p ^ 2 / 2 * R := by
    dsimp only [Q, R]
    rw [integral_add hnorm (hinner.const_mul (p - 2)),
      integral_sub hnorm (hinner.const_mul 2), integral_const_mul, integral_const_mul]
    ring
  change |Real.log b - p ^ 2 / 2 * R| ≤ 4 * K ^ 4 * p ^ 4 * γ ^ 2 * g at hproj
  rw [hrewrite]
  change |Real.log a - (p / 2 * Q + p ^ 2 / 2 * R)| ≤ _
  rw [show Real.log a - (p / 2 * Q + p ^ 2 / 2 * R) =
    ((Real.log a - Real.log b - (a - b)) + (a - b - p / 2 * Q)) +
      (Real.log b - p ^ 2 / 2 * R) by ring]
  refine ((abs_add_le ..).trans (add_le_add
    (abs_add_le (Real.log a - Real.log b - (a - b)) (a - b - p / 2 * Q)) le_rfl)).trans ?_
  have hq : 0 ≤ p ^ 2 * δ ^ (3 / 2 : ℝ) := by positivity
  have hr : 0 ≤ p ^ 4 * γ ^ 2 * (g : ℝ) := by positivity
  have hT := (hs γ hγ hγmax g p hg hgmax hp hpg).2.2
  calc
    _ ≤ (A * D * (A ^ 2 / 2 + 2 * B * D)) * p ^ 2 * δ ^ (3 / 2 : ℝ) +
        (2 * B * D) * p ^ 2 * δ ^ (3 / 2 : ℝ) +
        4 * K ^ 4 * p ^ 4 * γ ^ 2 * g := add_le_add (add_le_add hlog herr) hproj
    _ ≤ M * (p ^ 2 * δ ^ (3 / 2 : ℝ) + p ^ 4 * γ ^ 2 * g) := by
      have h₁ : 0 ≤ 4 * K ^ 4 * (p ^ 2 * δ ^ (3 / 2 : ℝ)) := by positivity
      have h₂ : 0 ≤ (A * D * (A ^ 2 / 2 + 2 * B * D) + 2 * B * D) * (p ^ 4 * γ ^ 2 * g) :=
        by positivity
      dsimp only [M]
      linarith only [h₁, h₂, hq, hr]
    _ ≤ M * (C * p ^ 2 * γ) := mul_le_mul_of_nonneg_left hT hM.le
    _ = _ := by ring

end AZCondensed.Fresh.Multiplier
