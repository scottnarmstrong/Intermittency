module

public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import MatrixChaos.Frozen.Defs.IsTriadicNoise
public import MatrixChaos.Frozen.Defs.mBeta
public import MatrixChaos.Frozen.Defs.alphaDisc
import MatrixChaos.Common.Gaussian.Isotropy
import MatrixChaos.Kernel.K2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! # Proposition 4.10(ii): the triadic product at small coupling

`m_β` and `α_β^disc` depend only on the law of `X_0(0)`, which is the centred Gaussian law with
covariance `κ₀ Ĉ`. Under this law both expectations are continuous at `β = 0`, by dominated
convergence, and the ratio inside `α_β^disc` tends to `1`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace MatrixChaos

variable {d : ℕ}

open scoped Matrix.Norms.Frobenius in
/-- Expectations of functions of `e^{βG}` with polynomial growth are continuous at `β = 0`. -/
private theorem triadicSmall_tendsto_integral {μ : Measure (Matrix (Fin d) (Fin d) ℝ)}
    [IsProbabilityMeasure μ] (hμ : HasGaussianLaw id μ)
    {F : Matrix (Fin d) (Fin d) ℝ → ℝ} (hF : Continuous F) (C : ℝ) (n : ℕ)
    (hFC : ∀ a, ‖F a‖ ≤ C * ‖a‖ ^ n) :
    Tendsto (fun β : ℝ => ∫ M, F (NormedSpace.exp (β • M)) ∂μ) (𝓝 0) (𝓝 (F 1)) := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : BorelSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have hnorm (M : Matrix (Fin d) (Fin d) ℝ) : ‖M‖ = frobNorm M := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, frobNorm, frob, Matrix.trace]
    congr 1
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Real.norm_eq_abs,
      Real.rpow_two, sq_abs]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => sq _
  let k : ℝ := ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ + 1
  have hexp (x : Matrix (Fin d) (Fin d) ℝ) : ‖NormedSpace.exp x‖ ≤ k * Real.exp ‖x‖ := by
    rw [NormedSpace.exp_eq_tsum ℝ, Real.exp_eq_exp_ℝ]
    refine tsum_of_norm_bounded ((NormedSpace.expSeries_div_hasSum_exp ‖x‖).mul_left k) fun m => ?_
    have hp : ‖x ^ m‖ ≤ k * ‖x‖ ^ m := by
      rcases m.eq_zero_or_pos with rfl | hm
      · simp [k]
      · exact (norm_pow_le' x hm).trans (le_mul_of_one_le_left (by positivity)
          (le_add_of_nonneg_left (norm_nonneg _)))
    rw [norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hcont (β : ℝ) :
      Continuous fun M : Matrix (Fin d) (Fin d) ℝ => F (NormedSpace.exp (β • M)) :=
    hF.comp (NormedSpace.exp_continuous.comp (continuous_const_smul β))
  have hbound : ∀ᶠ β : ℝ in 𝓝 0, ∀ᵐ M ∂μ,
      ‖F (NormedSpace.exp (β • M))‖ ≤ |C| * k ^ n * Real.exp (n * frobNorm M) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with β hβ
    refine .of_forall fun M => ?_
    have hβM : ‖β • M‖ ≤ ‖M‖ := by
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mem_ball_zero_iff.mp hβ).le
    rw [← hnorm, Real.exp_nat_mul, mul_assoc, ← mul_pow]
    refine (hFC _).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    exact pow_le_pow_left₀ (norm_nonneg _) ((hexp _).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hβM) (by positivity))) n
  have h := continuousAt_of_dominated (μ := μ) (x₀ := (0 : ℝ))
    (F := fun (β : ℝ) M => F (NormedSpace.exp (β • M)))
    (.of_forall fun β => (hcont β).aestronglyMeasurable) hbound
    ((hμ.integrable_exp_frobNorm (n : ℝ)).const_mul _)
    (.of_forall fun M => (hF.comp (NormedSpace.exp_continuous.comp
      (continuous_id.smul continuous_const))).continuousAt)
  simpa [ContinuousAt] using h

open scoped Matrix.Norms.Frobenius in
/-- The two limits at `β = 0` used for `m_β` and `α_β^disc`. -/
private theorem triadicSmall_eventually (hd : 2 ≤ d) {μ : Measure (Matrix (Fin d) (Fin d) ℝ)}
    [IsProbabilityMeasure μ] (hμ : HasGaussianLaw id μ) :
    ∀ᶠ β : ℝ in 𝓝 0,
      0 < (d : ℝ)⁻¹ * ∫ M, (NormedSpace.exp (β • M)).trace ∂μ ∧
      Real.logb 3 ((∫ M, frobNorm (NormedSpace.exp (β • M)) ^ 2 ∂μ) /
        (d * ((d : ℝ)⁻¹ * ∫ M, (NormedSpace.exp (β • M)).trace ∂μ) ^ 2)) < d := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have htr : Continuous fun a : Matrix (Fin d) (Fin d) ℝ => a.trace :=
    continuous_id.matrix_trace
  obtain ⟨C, hC0, hC⟩ := SemilinearMapClass.bound_of_continuous
    (Matrix.traceLinearMap (Fin d) ℝ ℝ) htr
  have hm := (triadicSmall_tendsto_integral hμ htr C 1
    (fun a => by simpa using hC a)).const_mul (d : ℝ)⁻¹
  have hfrob (M : Matrix (Fin d) (Fin d) ℝ) : frobNorm M ^ 2 = (Mᵀ * M).trace := by
    refine Real.sq_sqrt (?_ : 0 ≤ (Mᵀ * M).trace)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (M j i)
  have hsq : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => frobNorm M ^ 2 := by
    simp_rw [hfrob]
    exact (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_trace
  have hq := triadicSmall_tendsto_integral hμ hsq C 2 fun a => by
    rw [hfrob]
    refine (hC (aᵀ * a)).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · exact (norm_mul_le _ _).trans_eq (by rw [Matrix.frobenius_norm_transpose, sq])
    · exact hC0.le
  have hm1 : (d : ℝ)⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ).trace = 1 := by simp [hd0]
  have hq1 : frobNorm (1 : Matrix (Fin d) (Fin d) ℝ) ^ 2 = d := by simp [hfrob]
  rw [hm1] at hm
  rw [hq1] at hq
  have hr := hq.div ((hm.pow 2).const_mul (d : ℝ)) (by simpa using hd0)
  rw [one_pow, mul_one, div_self hd0] at hr
  have h3 : (1 : ℝ) < 3 ^ (d : ℝ) := Real.one_lt_rpow (by norm_num) (by positivity)
  filter_upwards [hm.eventually_const_lt one_pos, hr.eventually_const_lt one_pos,
    hr.eventually_lt_const h3] with β h1 h2 h4
  exact ⟨h1, (Real.logb_lt_iff_lt_rpow (by norm_num) h2).mpr h4⟩

/-- Proposition 4.10(ii): there is `β₀ = β₀(d, κ₀) > 0` such that, for `𝖢 = Ĉ` and every
kernel which satisfies (K2) with constant `κ₀`, `m_β > 0` and `α_β^disc < d` for
`0 < |β| < β₀`. -/
theorem Provider.exists_beta0_triadic (hd : 2 ≤ d) (κ₀ : ℝ) :
    ∃ β₀ : ℝ, 0 < β₀ ∧
      ∀ (k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ), SatisfiesK2 k₀ κ₀ φ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ℕ → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ),
        IsTriadicNoise P X (1 / 2) (1 / 2) k₀ →
      ∀ β : ℝ, 0 < |β| → |β| < β₀ → 0 < mBeta P X β ∧ alphaDisc P X β < d := by
  by_cases hκ : 0 < κ₀
  swap
  · exact ⟨1, one_pos, fun _ _ hk => absurd hk.1 hκ⟩
  have hT : Gaussian.IsCovTensor (isoTensor d (κ₀ / 2) (κ₀ / 2)) :=
    Gaussian.isCovTensor_isoTensor hd (by positivity) (by positivity)
  obtain ⟨β₀, hβ₀, h⟩ := Metric.eventually_nhds_iff.mp
    (triadicSmall_eventually hd (Gaussian.hasGaussianLaw_gaussianMatrix hT))
  refine ⟨β₀, hβ₀, fun k₀ φ hk Ω _ P _ X hX β _ hβ => ?_⟩
  have : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : BorelSpace (Matrix (Fin d) (Fin d) ℝ) :=
    inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have hG : HasGaussianLaw (fun ω => X 0 ω 0) P := by
    let I : Finset (EuclideanSpace ℝ (Fin d)) := {0}
    let i : I := ⟨0, Finset.mem_singleton_self 0⟩
    exact ((hX.gaussian 0).hasGaussianLaw I).map_of_measurable
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => Matrix (Fin d) (Fin d) ℝ) i)
      (measurable_pi_apply i)
  have hcov : HasCov P (fun ω => X 0 ω 0) (isoTensor d (κ₀ / 2) (κ₀ / 2)) := by
    refine ⟨fun i j => ⟨?_, hX.centred 0 0 i j⟩, ?_⟩
    · let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
        ⟨Matrix.entryLinearMap ℝ ℝ i j, continuous_id.matrix_elem i j⟩
      exact (hG.map_of_measurable L L.continuous.measurable).memLp_two
    · funext i j i' j'
      refine (hX.cov 0 0 0 i j i' j').trans ?_
      rw [sub_self, smul_zero, Kernel.k2_apply_zero hk]
      simp only [isoTensor, lambdaS, lambdaOmega]
      ring
  have hlaw := Gaussian.identDistrib_of_hasCov hG (Gaussian.hasGaussianLaw_gaussianMatrix hT)
    hcov (Gaussian.hasCov_gaussianMatrix hT)
  have hexp : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => NormedSpace.exp (β • M) := by
    open scoped Matrix.Norms.Frobenius in
    exact NormedSpace.exp_continuous.comp (continuous_const_smul β)
  have hfrob : Continuous (frobNorm (d := d)) := by
    unfold frobNorm frob
    exact (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_trace.sqrt
  have h1 := (hlaw.comp hexp.matrix_trace.measurable).integral_eq
  have h2 := (hlaw.comp ((hfrob.comp hexp).pow 2).measurable).integral_eq
  simp only [Function.comp_def, Pi.pow_apply, id] at h1 h2
  rw [alphaDisc, mBeta, h1, h2]
  exact h (by rwa [dist_zero_right])

end MatrixChaos
