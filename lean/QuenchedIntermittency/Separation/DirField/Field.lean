module

public import QuenchedIntermittency.Separation.DirField.Limit
import QuenchedIntermittency.Separation.CameronMartin.Shells
import AnomalousScaling.Prelim.CountGeo.Paths

/-! # The Cameron–Martin field of `X_{r₀}` (`08-separation.tex:42-46`)

For `r₀` with `√d ≤ 4·3^{r₀}` the field `f(x) = E[g_0(x) X]/‖X‖` of `X = Ψ_{□_{r₀}}(0)_{11}`
(`Limit.lean`) is a shell field of Cameron–Martin norm one (`X/‖X‖` lies in the Gaussian space and has
second moment one), with `|f| + |∇f| + |∇²f| ≤ C` and `f = 0` outside `□_{r₀+2}`: at distance
`≥ √d` from `closure □_{r₀}` the value `g_0(x)` is independent of `X`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02 Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling AnomalousScaling.Root
  AnomalousScaling.Fresh

namespace QuenchedIntermittency.Separation

variable {d : ℕ} [NeZero d]

/-- The norm `‖X_{r₀}‖_{L²}` in the law of the shell `g_0`. -/
@[expose] noncomputable def qidirB_norm (Mg : ABKModel d) (r₀ : ℤ) : ℝ :=
  Real.sqrt (∫ j, qidirB_X (d := d) r₀ j ^ 2 ∂(ShellField.zeroShellLaw Mg.P).toMeasure)

omit [NeZero d] in
/-- A point outside `□_{r₀+2}` is at Euclidean distance `≥ 4·3^{r₀}` from `closure □_{r₀}`. -/
private theorem qidirB_dist_closure {r₀ : ℤ} {x y : Vec d} (hx : x ∉ cube (0 : Vec d) (r₀ + 2))
    (hy : y ∈ closure (cube (0 : Vec d) r₀)) : 4 * (3 : ℝ) ^ r₀ ≤ vecNorm (x - y) := by
  have hball : ∀ l : ℤ, cube (0 : Vec d) l = Metric.ball 0 ((3 : ℝ) ^ l / 2) := fun l ↦ by
    ext z
    rw [mem_cube_iff_norm_sub_lt, sub_zero, mem_ball_zero_iff]
  have hy' : ‖y‖ ≤ (3 : ℝ) ^ r₀ / 2 := by
    rw [hball] at hy
    exact mem_closedBall_zero_iff.1 (Metric.closure_ball_subset_closedBall hy)
  have hx' : (3 : ℝ) ^ (r₀ + 2) / 2 ≤ ‖x‖ := by
    rw [hball, mem_ball_zero_iff, not_lt] at hx
    exact hx
  have h9 : (3 : ℝ) ^ (r₀ + 2) = 9 * (3 : ℝ) ^ r₀ := by
    rw [zpow_add₀ (by norm_num)]
    norm_num
    ring
  have hsup : ‖x - y‖ ≤ vecNorm (x - y) := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i ↦ ?_
    exact PiLp.norm_apply_le (WithLp.toLp 2 (x - y)) i
  have := norm_sub_norm_le x y
  linarith [h9]

/-- **The Cameron–Martin field of `X_{r₀}`.** There is `C` (depending on `d` only) such that for every
shell model with a centred Gaussian shell sequence and every `r₀` with `√d ≤ 4·3^{r₀}` and
`‖X_{r₀}‖ > 0`, `Y = X_{r₀}/‖X_{r₀}‖` is in the Gaussian space of the shell `0`, has second moment
one, and its covariance field `f(x) = E[g_0(x) Y]` is a shell field with `|f| + |∇f| + |∇²f| ≤ C` and
`f = 0` outside `□_{r₀+2}`. -/
theorem qidirB_exists_field (d : ℕ) [NeZero d] :
    ∃ C : ℝ, 0 < C ∧ ∀ (Mg : ABKModel d) (γ c : ℝ), IsShellModel Mg γ c →
      IsCentredGaussianProcess qicm_coord Mg.P.toMeasure → ∀ r₀ : ℤ,
      Real.sqrt d ≤ 4 * (3 : ℝ) ^ r₀ → 0 < qidirB_norm Mg r₀ →
      ∃ f : ShellField d,
        ∃ hY : MemLp (fun j ↦ (qidirB_norm Mg r₀)⁻¹ * qidirB_X (d := d) r₀ j) 2
            (ShellField.zeroShellLaw Mg.P).toMeasure,
          hY.toLp _ ∈ qicm_gaussianSpace qicm_shellCoord (ShellField.zeroShellLaw Mg.P).toMeasure ∧
          (∫ j, ((qidirB_norm Mg r₀)⁻¹ * qidirB_X (d := d) r₀ j) ^ 2
            ∂(ShellField.zeroShellLaw Mg.P).toMeasure) = 1 ∧
          (∀ x i m, f x i m = ∫ j, j x i m * ((qidirB_norm Mg r₀)⁻¹ * qidirB_X (d := d) r₀ j)
            ∂(ShellField.zeroShellLaw Mg.P).toMeasure) ∧
          (∀ x, shellWeight 0 f x ≤ C) ∧ ∀ x, x ∉ cube (0 : Vec d) (r₀ + 2) → f x = 0 := by
  obtain ⟨C, hC, hcov⟩ := qicm_exists_field
  refine ⟨C, zero_lt_one.trans_le hC, fun Mg γ c hM hg r₀ hr hσ ↦ ?_⟩
  set μ₀ := (ShellField.zeroShellLaw Mg.P).toMeasure with hμ₀
  set σ := qidirB_norm Mg r₀ with hσdef
  obtain ⟨hX, hmem, hmeas⟩ := qidirB_mem_gaussianSpace Mg hM hg r₀
  have hY : MemLp (fun j ↦ σ⁻¹ * qidirB_X (d := d) r₀ j) 2 μ₀ := hX.const_mul σ⁻¹
  have hsq : (∫ j, qidirB_X (d := d) r₀ j ^ 2 ∂μ₀) = σ ^ 2 := by
    rw [hσdef, qidirB_norm, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hY1 : (∫ j, (σ⁻¹ * qidirB_X (d := d) r₀ j) ^ 2 ∂μ₀) = 1 := by
    simp_rw [mul_pow]
    rw [integral_const_mul, hsq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne')]
  obtain ⟨f, hf, hw⟩ := hcov d Mg _ hY
  refine ⟨f, hY, ?_, hY1, hf, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · have : hY.toLp _ = σ⁻¹ • hX.toLp _ := (hX.toLp_const_smul σ⁻¹).symm
    rw [this]
    exact Submodule.smul_mem _ _ hmem
  · have := hw x
    rwa [hY1, Real.sqrt_one, mul_one] at this
  · refine qicm_field_eq_zero Mg hM (U := closure (cube (0 : Vec d) r₀)) isClosed_closure.measurableSet
      (hmeas.const_mul σ⁻¹) hf fun y hy ↦ ?_
    exact hr.trans (qidirB_dist_closure hx hy)

end QuenchedIntermittency.Separation
