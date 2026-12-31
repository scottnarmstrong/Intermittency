module

public import IntermittentField.Propagation.Step.Quadratic
public import MatrixChaos.Frozen.Defs.covTensor
public import MatrixChaos.Frozen.Defs.chat
import MatrixChaos.Common.Euler.MomentsQ.Increment
import AnomalousScaling.Proof.Recurrence.Sampling
import Mathlib.Probability.Independence.Integration
import Mathlib.Algebra.Order.Chebyshev

/-! # Step 5 of the one-step estimate: the fresh factor

`04:132`–`04:136`. For `X` independent of the increment `T = (T_ι)` (independent, symmetric
components with fourth moment `c₄` and covariance `ℓ Ĉ + O(cc)`),
`E f(X·(1+T)) = E f(X) + ℓ E 𝓛f(X) + O(‖f‖* (c₄ + cc))`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d N r : ℕ}

private theorem pgstep_measurable_entry (a b : Fin d) : Measurable (fun m : Mat d ↦ m a b) :=
  (measurable_pi_apply b).comp (measurable_pi_apply a)

private theorem pgstep_integral_sum6 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Fin N → Fin d → Fin d → Fin N → Fin d → Fin d → Ω → ℝ}
    (hF : ∀ k a b k' c e, Integrable (F k a b k' c e) μ) :
    ∫ ω, ∑ k, ∑ a, ∑ b, ∑ k', ∑ c, ∑ e, F k a b k' c e ω ∂μ =
      ∑ k, ∑ a, ∑ b, ∑ k', ∑ c, ∑ e, ∫ ω, F k a b k' c e ω ∂μ := by
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun a _ ↦
    integrable_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun k' _ ↦
    integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦ hF k a b k' c e]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦
    integrable_finsetSum _ fun k' _ ↦ integrable_finsetSum _ fun c _ ↦
    integrable_finsetSum _ fun e _ ↦ hF k a b k' c e]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ integrable_finsetSum _ fun k' _ ↦
    integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦ hF k a b k' c e]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_finsetSum _ fun k' _ ↦ integrable_finsetSum _ fun c _ ↦
    integrable_finsetSum _ fun e _ ↦ hF k a b k' c e]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [integral_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun e _ ↦ hF k a b k' c e]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [integral_finsetSum _ fun e _ ↦ hF k a b k' c e]

/-- `½ ∑_k ∑ C_k(abce) D²f(x)[x E_ab (copy k), x E_ce (copy k)]`: the quadratic form of a family of
covariance tensors (`C = ℓĈ` gives `ℓ 𝓛f(x)`). -/
private noncomputable def pgstepQ (C : Fin N → Fin d → Fin d → Fin d → Fin d → ℝ)
    (f : (Fin N → Fin r → Mat d) → ℝ) (x : Fin N → Fin r → Mat d) : ℝ :=
  (1 / 2 : ℝ) * ∑ k, ∑ a, ∑ b, ∑ c, ∑ e,
    C k a b c e * fderiv ℝ (fderiv ℝ f) x (pgstepDir x k a b) (pgstepDir x k c e)

private theorem pgstepQ_sub_le {C C' : Fin N → Fin d → Fin d → Fin d → Fin d → ℝ} {cc : ℝ}
    (h : ∀ k a b c e, |C k a b c e - C' k a b c e| ≤ cc)
    {f : (Fin N → Fin r → Mat d) → ℝ} (hfn : pgsemiNorm f ≠ ⊤) (x : Fin N → Fin r → Mat d) :
    |pgstepQ C f x - pgstepQ C' f x| ≤ (N * d ^ 4 / 2 : ℝ) * (pgsemiNorm f).toReal * cc := by
  unfold pgstepQ
  rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  simp only [← Finset.sum_sub_distrib, ← sub_mul]
  have hsum : |∑ k, ∑ a, ∑ b, ∑ c, ∑ e, (C k a b c e - C' k a b c e) *
      fderiv ℝ (fderiv ℝ f) x (pgstepDir x k a b) (pgstepDir x k c e)| ≤
      ∑ _k : Fin N, ∑ _a : Fin d, ∑ _b : Fin d, ∑ _c : Fin d, ∑ _e : Fin d,
        cc * (pgsemiNorm f).toReal := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul (h k a b c e) (pgstep_second_dir_le hfn x k k a b c e) (abs_nonneg _)
      ((abs_nonneg _).trans (h k a b c e))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans
    (le_of_eq (by ring))

private theorem pgstepQ_smul (ℓ : ℝ) (f : (Fin N → Fin r → Mat d) → ℝ) (x : Fin N → Fin r → Mat d) :
    pgstepQ (fun _ _ _ _ _ ↦ 0) f x = 0 ∧
    ℓ * pgsemiL f x = pgstepQ (fun _ a b c e ↦ ℓ * MatrixChaos.chat d a b c e) f x := by
  refine ⟨by simp [pgstepQ], ?_⟩
  unfold pgstepQ pgsemiL
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  change _ = ℓ * MatrixChaos.chat d a b c e * _
  rw [mul_assoc]
  rfl

/-- The mean of the quadratic form of the increment is the quadratic form of its covariance. -/
private theorem pgstep_quad_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Fin N → Mat d} (hT : Measurable T)
    (hcomp : iIndepFun (fun ι ω ↦ T ω ι) μ)
    (hsym : ∀ ι, IdentDistrib (fun ω ↦ -T ω ι) (fun ω ↦ T ω ι) μ μ)
    (hmom : ∀ ι, Integrable (fun ω ↦ MatrixChaos.frobNorm (T ω ι) ^ 4) μ)
    (f : (Fin N → Fin r → Mat d) → ℝ) (x : Fin N → Fin r → Mat d) :
    ∫ ω, (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (fun k j ↦ x k j * T ω k) (fun k j ↦ x k j * T ω k) ∂μ
      = pgstepQ (fun k a b c e ↦ MatrixChaos.covTensor μ (fun ω ↦ T ω k) a b c e) f x := by
  classical
  have hent (ι : Fin N) (a b : Fin d) : Measurable (fun ω ↦ T ω ι a b) :=
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp ((measurable_pi_apply ι).comp hT))
  have hfrob (ι : Fin N) : Measurable (fun ω ↦ MatrixChaos.frobNorm (T ω ι)) := by
    have h := (MatrixChaos.continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one).measurable
    simp only [Real.rpow_one] at h
    exact h.comp ((measurable_pi_apply ι).comp hT)
  have hf0 (ι : Fin N) (ω : Ω) : 0 ≤ MatrixChaos.frobNorm (T ω ι) := MatrixChaos.frobNorm_nonneg _
  have hle2 (u : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ 1 + u ^ 4 := by nlinarith [sq_nonneg (u ^ 2 - 1), sq_nonneg u]
  have hint1 (ι : Fin N) (a b : Fin d) : Integrable (fun ω ↦ T ω ι a b) μ := by
    refine Integrable.mono' ((integrable_const 1).add (hmom ι)) (hent ι a b).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have h1 := (MatrixChaos.abs_apply_le_frobNorm (T ω ι) a b)
    have h2 := hf0 ι ω
    rw [Real.norm_eq_abs]
    refine h1.trans ?_
    simp only [Pi.add_apply]
    nlinarith [hle2 _ h2, sq_nonneg (MatrixChaos.frobNorm (T ω ι) - 1)]
  have hint2 (ι κ : Fin N) (a b c e : Fin d) :
      Integrable (fun ω ↦ T ω ι a b * T ω κ c e) μ := by
    refine Integrable.mono' ((integrable_const 2).add ((hmom ι).add (hmom κ)))
      ((hent ι a b).mul (hent κ c e)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    have h1 := MatrixChaos.abs_apply_le_frobNorm (T ω ι) a b
    have h2 := MatrixChaos.abs_apply_le_frobNorm (T ω κ) c e
    have h3 := hf0 ι ω
    have h4 := hf0 κ ω
    rw [Real.norm_eq_abs, abs_mul]
    calc |T ω ι a b| * |T ω κ c e| ≤ MatrixChaos.frobNorm (T ω ι) * MatrixChaos.frobNorm (T ω κ) :=
          mul_le_mul h1 h2 (abs_nonneg _) h3
      _ ≤ _ := by
        simp only [Pi.add_apply]
        nlinarith [hle2 _ h3, hle2 _ h4, sq_nonneg (MatrixChaos.frobNorm (T ω ι) - MatrixChaos.frobNorm (T ω κ))]
  have hmean (ι : Fin N) (a b : Fin d) : ∫ ω, T ω ι a b ∂μ = 0 := by
    have h := ((hsym ι).comp (u := fun m : Mat d ↦ m a b)
      (pgstep_measurable_entry a b)).integral_eq
    simp only [Function.comp_def, Matrix.neg_apply, integral_neg] at h
    linarith
  have hcross (ι κ : Fin N) (hne : ι ≠ κ) (a b c e : Fin d) :
      ∫ ω, T ω ι a b * T ω κ c e ∂μ = 0 := by
    have hi : IndepFun (fun ω ↦ T ω ι a b) (fun ω ↦ T ω κ c e) μ :=
      (hcomp.indepFun hne).comp (φ := fun m : Mat d ↦ m a b) (ψ := fun m : Mat d ↦ m c e)
      (pgstep_measurable_entry a b) (pgstep_measurable_entry c e)
    have := IndepFun.integral_fun_mul_eq_mul_integral hi (hent ι a b).aestronglyMeasurable
      (hent κ c e).aestronglyMeasurable
    simpa [Function.comp_def, hmean] using this
  -- the integral of the quadratic form
  set β : Fin N → Fin d → Fin d → Fin N → Fin d → Fin d → ℝ := fun k a b k' c e ↦
    fderiv ℝ (fderiv ℝ f) x (pgstepDir x k a b) (pgstepDir x k' c e) with hβdef
  have hexp : ∀ ω, (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ f) x (fun k j ↦ x k j * T ω k)
      (fun k j ↦ x k j * T ω k) = (1 / 2 : ℝ) * ∑ k, ∑ a, ∑ b, ∑ k', ∑ c, ∑ e,
        T ω k a b * T ω k' c e * β k a b k' c e := fun ω ↦ by
    rw [pgstep_second_eq_sum]
  simp_rw [hexp]
  rw [integral_const_mul,
    pgstep_integral_sum6 (F := fun k a b k' c e ω ↦ T ω k a b * T ω k' c e * β k a b k' c e)
      fun k a b k' c e ↦ (hint2 k k' a b c e).mul_const _]
  have hterm (k a b k' c e) : ∫ ω, T ω k a b * T ω k' c e * β k a b k' c e ∂μ =
      if k = k' then MatrixChaos.covTensor μ (fun ω ↦ T ω k) a b c e * β k a b k' c e else 0 := by
    rw [integral_mul_const]
    split_ifs with hk
    · subst hk; rfl
    · rw [hcross k k' hk, zero_mul]
  have hk (k : Fin N) (a b : Fin d) : ∑ k', ∑ c, ∑ e,
      ∫ ω, T ω k a b * T ω k' c e * β k a b k' c e ∂μ =
      ∑ c, ∑ e, MatrixChaos.covTensor μ (fun ω ↦ T ω k) a b c e * β k a b k c e := by
    rw [Finset.sum_eq_single k]
    · simp only [hterm, ite_true]
    · intro k' _ hk'
      simp only [hterm, Ne.symm hk', ite_false, Finset.sum_const_zero]
    · intro h; exact absurd (Finset.mem_univ k) h
  simp_rw [hk]
  rfl

private theorem pgstepDir_continuous (k : Fin N) (a b : Fin d) :
    Continuous (fun x : Fin N → Fin r → Mat d ↦ pgstepDir x k a b) := by
  unfold pgstepDir
  refine continuous_pi fun k' ↦ continuous_pi fun j ↦ ?_
  by_cases h : k' = k
  · simp only [h, ite_true]
    exact ((continuous_apply j).comp (continuous_apply k)).matrix_mul continuous_const
  · simp only [h, ite_false]
    exact continuous_const

private theorem pgstepQ_continuous (C : Fin N → Fin d → Fin d → Fin d → Fin d → ℝ)
    {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) : Continuous (pgstepQ C f) := by
  have h2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 3) (by norm_num)).continuous_fderiv (by norm_num)
  unfold pgstepQ
  refine continuous_const.mul (continuous_finsetSum _ fun k _ ↦ continuous_finsetSum _ fun a _ ↦
    continuous_finsetSum _ fun b _ ↦ continuous_finsetSum _ fun c _ ↦
    continuous_finsetSum _ fun e _ ↦ continuous_const.mul ?_)
  exact (h2.clm_apply (pgstepDir_continuous k a b)).clm_apply (pgstepDir_continuous k c e)

private theorem pgstepQ_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Fin N → Fin r → Mat d} (hX : Measurable X)
    (C : Fin N → Fin d → Fin d → Fin d → Fin d → ℝ)
    {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (hfn : pgsemiNorm f ≠ ⊤) :
    Integrable (fun ω ↦ pgstepQ C f (X ω)) μ := by
  have : BorelSpace (Fin N → Fin r → Mat d) := inferInstance
  obtain ⟨M, hM⟩ := Finite.exists_le
    (fun p : Fin N × Fin d × Fin d × Fin d × Fin d ↦
      |C p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2|)
  have hc : Continuous (pgstepQ C f) := pgstepQ_continuous C hf
  refine Integrable.of_bound (C := (N * d ^ 4 / 2 : ℝ) * (pgsemiNorm f).toReal * M)
    (hc.measurable.comp hX).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have := pgstepQ_sub_le (C := C) (C' := fun _ _ _ _ _ ↦ 0) (cc := M)
    (fun k a b c e ↦ by simpa using hM (k, a, b, c, e)) hfn (X ω)
  rw [(pgstepQ_smul 0 f (X ω)).1, sub_zero] at this
  exact this

/-- Step 5 of the one-step estimate (`04:132`–`04:136`): the fresh factor.  For `X ⟂ T`, with
`T = (T_ι)` having independent symmetric components of fourth moment `≤ c₄` and covariance within
`cc` of `ℓ Ĉ`, `E f(X·(1+T)) = E f(X) + ℓ E 𝓛f(X)` up to `‖f‖* (80 N⁴ c₄ + ½ N d⁴ cc)`. -/
theorem pgstep_fresh_step {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Fin N → Fin r → Mat d} {T : Ω → Fin N → Mat d}
    (hX : Measurable X) (hT : Measurable T) (hind : IndepFun X T μ)
    (hcomp : iIndepFun (fun ι ω ↦ T ω ι) μ)
    (hsym : ∀ ι, IdentDistrib (fun ω ↦ -T ω ι) (fun ω ↦ T ω ι) μ μ)
    (hmom : ∀ ι, Integrable (fun ω ↦ MatrixChaos.frobNorm (T ω ι) ^ 4) μ) {c4 : ℝ}
    (hc4 : ∀ ι, ∫ ω, MatrixChaos.frobNorm (T ω ι) ^ 4 ∂μ ≤ c4) {ℓ cc : ℝ}
    (hcov : ∀ ι a b c e, |MatrixChaos.covTensor μ (fun ω ↦ T ω ι) a b c e -
      ℓ * MatrixChaos.chat d a b c e| ≤ cc)
    {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (hfn : pgsemiNorm f ≠ ⊤) :
    |∫ ω, f (fun i j ↦ X ω i j * (1 + T ω i)) ∂μ - ∫ ω, f (X ω) ∂μ -
        ℓ * ∫ ω, pgsemiL f (X ω) ∂μ| ≤
      (pgsemiNorm f).toReal * (80 * N ^ 4 * c4 + N * d ^ 4 / 2 * cc) := by
  classical
  have : BorelSpace (Fin N → Fin r → Mat d) := inferInstance
  have : BorelSpace (Fin N → Mat d) := inferInstance
  set Bf := (pgsemiNorm f).toReal with hBf
  have hB0 : 0 ≤ Bf := ENNReal.toReal_nonneg
  let ε : Ω → ℝ := fun ω ↦ ∑ ι, MatrixChaos.frobNorm (T ω ι)
  have hf0 (ι : Fin N) (ω : Ω) : 0 ≤ MatrixChaos.frobNorm (T ω ι) := MatrixChaos.frobNorm_nonneg _
  have hε0 (ω : Ω) : 0 ≤ ε ω := Finset.sum_nonneg fun ι _ ↦ hf0 ι ω
  have hεle (ι : Fin N) (ω : Ω) : MatrixChaos.frobNorm (T ω ι) ≤ ε ω :=
    Finset.single_le_sum (f := fun ι ↦ MatrixChaos.frobNorm (T ω ι)) (fun ι _ ↦ hf0 ι ω)
      (Finset.mem_univ ι)
  have hεm : Measurable ε := by
    have h := (MatrixChaos.continuous_frobNorm_rpow (d := d) (q := 1) zero_le_one).measurable
    simp only [Real.rpow_one] at h
    exact Finset.measurable_sum _ fun ι _ ↦ h.comp ((measurable_pi_apply ι).comp hT)
  have hε4 (ω : Ω) : ε ω ^ 4 ≤ N ^ 3 * ∑ ι, MatrixChaos.frobNorm (T ω ι) ^ 4 := by
    have := pow_sum_le_card_mul_sum_pow (s := Finset.univ)
      (f := fun ι ↦ MatrixChaos.frobNorm (T ω ι)) (fun ι _ ↦ hf0 ι ω) 3
    simpa [Finset.card_univ, Fintype.card_fin, ε] using this
  have hint4 : Integrable (fun ω ↦ ε ω ^ 4) μ := by
    refine Integrable.mono' ((integrable_finsetSum Finset.univ fun ι _ ↦ hmom ι).const_mul ((N : ℝ) ^ 3))
      (hεm.pow_const 4).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hε0 ω) _)]
    exact hε4 ω
  have hintl (l : ℕ) (hl : l ≤ 4) : Integrable (fun ω ↦ ε ω ^ l) μ := by
    refine Integrable.mono' ((integrable_const 1).add hint4) (hεm.pow_const l).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hε0 ω) _)]
    simp only [Pi.add_apply]
    rcases le_or_gt (ε ω) 1 with h | h
    · nlinarith [pow_le_one₀ (hε0 ω) h (n := l), pow_nonneg (hε0 ω) 4]
    · have : ε ω ^ l ≤ ε ω ^ 4 := pow_le_pow_right₀ h.le hl
      linarith
  have hE4 : ∫ ω, ε ω ^ 4 ∂μ ≤ N ^ 4 * c4 := by
    calc ∫ ω, ε ω ^ 4 ∂μ ≤ ∫ ω, (N : ℝ) ^ 3 * ∑ ι, MatrixChaos.frobNorm (T ω ι) ^ 4 ∂μ :=
          integral_mono hint4 ((integrable_finsetSum Finset.univ fun ι _ ↦ hmom ι).const_mul _) hε4
      _ = (N : ℝ) ^ 3 * ∑ ι, ∫ ω, MatrixChaos.frobNorm (T ω ι) ^ 4 ∂μ := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun ι _ ↦ hmom ι]
      _ ≤ (N : ℝ) ^ 3 * ∑ _ι : Fin N, c4 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ι _ ↦ hc4 ι) (by positivity)
      _ = N ^ 4 * c4 := by simp; ring
  let xt : (Fin N → Fin r → Mat d) → (Fin N → Mat d) → (Fin N → Fin r → Mat d) :=
    fun x t k j ↦ x k j * t k
  have hxt : Continuous (fun p : (Fin N → Fin r → Mat d) × (Fin N → Mat d) ↦ xt p.1 p.2) := by
    refine continuous_pi fun k ↦ continuous_pi fun j ↦ ?_
    exact ((continuous_apply j).comp ((continuous_apply k).comp continuous_fst)).matrix_mul
      ((continuous_apply k).comp continuous_snd)
  let Φ : (Fin N → Fin r → Mat d) × (Fin N → Mat d) → (Fin N → Fin r → Mat d) :=
    fun p i j ↦ p.1 i j * (1 + p.2 i)
  have hΦ : Continuous Φ := by
    refine continuous_pi fun k ↦ continuous_pi fun j ↦ ?_
    exact ((continuous_apply j).comp ((continuous_apply k).comp continuous_fst)).matrix_mul
      (continuous_const.add ((continuous_apply k).comp continuous_snd))
  let G : ℕ → (Fin N → Fin r → Mat d) × (Fin N → Mat d) → ℝ := fun l p ↦
    (l.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ l f p.1 (fun _ ↦ xt p.1 p.2)
  have hGc (l : ℕ) (hl : l ≤ 4) : Continuous (G l) := by
    refine continuous_const.mul ?_
    have hc := hf.continuous_iteratedFDeriv (m := l) (by exact_mod_cast hl)
    exact (hc.comp continuous_fst).eval (continuous_pi fun _ ↦ hxt)
  have hGm (l : ℕ) (hl : l ≤ 4) : Measurable (fun ω ↦ G l (X ω, T ω)) :=
    (hGc l hl).measurable.comp (hX.prodMk hT)
  have hGb (l : ℕ) (hl : l ≤ 4) (ω : Ω) : |G l (X ω, T ω)| ≤ Bf * ε ω ^ l := by
    have h1 := pgstep_deriv_mul_le hfn hl (X ω) (T ω) (hε0 ω) (hεle · ω)
    have h2 : (1 : ℝ) ≤ l.factorial := by exact_mod_cast Nat.factorial_pos l
    show |(l.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ l f (X ω) (fun _ ↦ fun i j ↦ X ω i j * T ω i)| ≤ _
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l.factorial : ℝ)⁻¹)]
    calc _ ≤ 1 * (Bf * ε ω ^ l) :=
          mul_le_mul (inv_le_one_of_one_le₀ h2) h1 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hGi (l : ℕ) (hl : l ≤ 4) : Integrable (fun ω ↦ G l (X ω, T ω)) μ :=
    ((hintl l hl).const_mul Bf).mono' (hGm l hl).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hGb l hl ω)
  have hfc : Continuous f := hf.continuous
  have hfm : Measurable (fun ω ↦ f (Φ (X ω, T ω))) :=
    hfc.measurable.comp (hΦ.measurable.comp (hX.prodMk hT))
  have hfi : Integrable (fun ω ↦ f (Φ (X ω, T ω))) μ :=
    Integrable.of_bound hfm.aestronglyMeasurable Bf
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact pgsemi_abs_le_norm hfn _)
  have htay (ω : Ω) : |f (Φ (X ω, T ω)) - ∑ l ∈ Finset.range 4, G l (X ω, T ω)| ≤
      80 * Bf * ε ω ^ 4 := by
    have h := pgstep_taylor (by norm_num : 1 ≤ 4) hf (pgstep_weighted_le hfn) (X ω) (T ω) (hε0 ω)
      (hεle · ω)
    refine h.trans (le_of_eq ?_)
    rw [hBf]
    push_cast
    ring
  have hsymT : IdentDistrib (fun ω i ↦ -T ω i) (fun ω i ↦ T ω i) μ μ :=
    pgstep_identDistrib_neg (T := fun ι ω ↦ T ω ι) (fun ι ↦ (measurable_pi_apply ι).comp hT)
      hcomp hsym
  have hodd (l : ℕ) (hl : Odd l) (hl4 : l ≤ 4) : ∫ ω, G l (X ω, T ω) ∂μ = 0 := by
    refine pgstep_integral_odd hX hT hind hsymT (hGc l hl4).stronglyMeasurable ?_ (hGi l hl4)
    intro x t
    have hneg : (fun _ : Fin l ↦ xt x (-t)) = fun _ ↦ (-1 : ℝ) • xt x t := by
      funext _
      funext k j
      simp [xt]
    simp only [G]
    rw [hneg, ContinuousMultilinearMap.map_smul_univ]
    simp [Finset.prod_const, hl.neg_one_pow]
  have hG2 (x : Fin N → Fin r → Mat d) : ∫ ω, G 2 (x, T ω) ∂μ =
      pgstepQ (fun k a b c e ↦ MatrixChaos.covTensor μ (fun ω ↦ T ω k) a b c e) f x := by
    rw [← pgstep_quad_integral hT hcomp hsym hmom f x]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp [G, iteratedFDeriv_two_apply, xt, Nat.factorial]
    first | done | rfl
  have hG0 : ∀ ω, G 0 (X ω, T ω) = f (X ω) := fun ω ↦ by
    simp [G, iteratedFDeriv_zero_apply]
  have hQ : ∫ ω, G 2 (X ω, T ω) ∂μ = ∫ ω, pgstepQ
      (fun k a b c e ↦ MatrixChaos.covTensor μ (fun ω ↦ T ω k) a b c e) f (X ω) ∂μ := by
    rw [AnomalousScaling.Proof.recurrence_integral_indepFun hX.aemeasurable hT.aemeasurable hind
      (hGc 2 (by norm_num)).stronglyMeasurable (hGi 2 (by norm_num))]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ hG2 (X ω))
  have hf0i : Integrable (fun ω ↦ f (X ω)) μ :=
    Integrable.of_bound (hfc.measurable.comp hX).aestronglyMeasurable Bf
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact pgsemi_abs_le_norm hfn _)
  have hsplit : ∫ ω, f (Φ (X ω, T ω)) ∂μ = (∫ ω, f (X ω) ∂μ) +
      (∫ ω, pgstepQ (fun k a b c e ↦ MatrixChaos.covTensor μ (fun ω ↦ T ω k) a b c e) f (X ω) ∂μ) +
      ∫ ω, (f (Φ (X ω, T ω)) - ∑ l ∈ Finset.range 4, G l (X ω, T ω)) ∂μ := by
    rw [integral_sub hfi (integrable_finsetSum _ fun l hl ↦ hGi l (by
      have := Finset.mem_range.1 hl; omega)),
      integral_finsetSum _ fun l hl ↦ hGi l (by have := Finset.mem_range.1 hl; omega)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hodd 1 (by decide) (by norm_num), hodd 3 (by decide) (by norm_num), hQ]
    simp only [hG0]
    ring
  have hρ : |∫ ω, (f (Φ (X ω, T ω)) - ∑ l ∈ Finset.range 4, G l (X ω, T ω)) ∂μ| ≤
      80 * Bf * (N ^ 4 * c4) := by
    have h1 := norm_integral_le_of_norm_le ((hint4.const_mul (80 * Bf)))
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact htay ω)
    rw [Real.norm_eq_abs, integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hE4 (by positivity))
  have hL : ℓ * ∫ ω, pgsemiL f (X ω) ∂μ = ∫ ω, pgstepQ
      (fun _ a b c e ↦ ℓ * MatrixChaos.chat d a b c e) f (X ω) ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ (pgstepQ_smul ℓ f (X ω)).2)
  have hdiff : |(∫ ω, pgstepQ (fun k a b c e ↦
      MatrixChaos.covTensor μ (fun ω ↦ T ω k) a b c e) f (X ω) ∂μ) -
      ∫ ω, pgstepQ (fun _ a b c e ↦ ℓ * MatrixChaos.chat d a b c e) f (X ω) ∂μ| ≤
      (N * d ^ 4 / 2 : ℝ) * Bf * cc := by
    rw [← integral_sub (pgstepQ_integrable hX _ hf hfn) (pgstepQ_integrable hX _ hf hfn)]
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := (N * d ^ 4 / 2 : ℝ) * Bf * cc)
      (f := fun ω ↦ pgstepQ (fun k a b c e ↦
        MatrixChaos.covTensor μ (fun ω ↦ T ω k) a b c e) f (X ω) -
        pgstepQ (fun _ a b c e ↦ ℓ * MatrixChaos.chat d a b c e) f (X ω))
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact pgstepQ_sub_le (fun k a b c e ↦ hcov k a b c e) hfn (X ω))
    simpa [Real.norm_eq_abs] using this
  rw [hsplit, hL]
  have e1 := abs_le.1 hρ
  have e2 := abs_le.1 hdiff
  rw [abs_le]
  constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]

end IntermittentField
