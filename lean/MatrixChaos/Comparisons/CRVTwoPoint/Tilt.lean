module

public import MatrixChaos.Comparisons.CRVTwoPoint.Model
public import MatrixChaos.Comparisons.CRVTwoPoint.Normalized
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.MeasureTheory.Integral.Prod

/-! # The tilted form of the two-point function

Writing `exp(M) = J(M) H(M)` with `J(M) = ∫ exp (w · M w) dσ(w)`, Fubini's theorem and the Gaussian
shift give `E[tr(e^X e^Y)]` and `E[tr e^X]` as integrals over the sphere of the expectations of
`tr(H(X') H(Y'))` and `tr H(X')` for shifted matrices. -/

public section

open MeasureTheory ProbabilityTheory Matrix

namespace MatrixChaos.Comparisons

variable {d : ℕ} {θ s k : ℝ}

theorem crv_secondCountable_matrix : SecondCountableTopology (Matrix (Fin d) (Fin d) ℝ) :=
  inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))

/-- Exponential moments of the model. -/
theorem integrable_exp_crvModel (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1)))
    (c : ℝ) :
    Integrable (fun z => Real.exp (c * (frobNorm z.1 + frobNorm z.2))) (crvModel d θ) := by
  have h := (Gaussian.hasGaussianLaw_gaussianMatrix
    (isCovTensor_crvTensor hd hθ)).integrable_exp_frobNorm c
  refine (h.mul_prod h).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only [id, mul_add, Real.exp_add]

/-- Both matrices of the coupling are bounded by `√s (|Z₁| + |Z₂|)`. -/
theorem frobNorm_crvCoupling_le (hk : |k| ≤ s)
    (z : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :
    frobNorm (crvCoupling s k z).1 ≤ √s * (frobNorm z.1 + frobNorm z.2) ∧
      frobNorm (crvCoupling s k z).2 ≤ √s * (frobNorm z.1 + frobNorm z.2) := by
  have hk' := _root_.abs_le.1 hk
  have h1 : √((s + k) / 2) ≤ √s := Real.sqrt_le_sqrt (by linarith)
  have h2 : √((s - k) / 2) ≤ √s := Real.sqrt_le_sqrt (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h1 (frobNorm_nonneg z.1)
  have h4 := mul_le_mul_of_nonneg_right h2 (frobNorm_nonneg z.2)
  constructor
  · refine (frobNorm_add_le _ _).trans ?_
    rw [frobNorm_smul_eq, frobNorm_smul_eq, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith
  · have e : (crvCoupling s k z).2 = √((s + k) / 2) • z.1 + (-√((s - k) / 2)) • z.2 := by
      rw [neg_smul, ← sub_eq_add_neg]; rfl
    rw [e]
    refine (frobNorm_add_le _ _).trans ?_
    rw [frobNorm_smul_eq, frobNorm_smul_eq, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith

/-- The tilting formula integrated over a family of vectors. -/
private theorem crvModel_tilt (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1)))
    (hk : |k| ≤ s) {V : Type*} [MeasurableSpace V] {τ : Measure V} [IsProbabilityMeasure τ]
    {U W : V → Fin d → ℝ} (hU : Measurable U) (hW : Measurable W)
    (hU1 : ∀ᵐ p ∂τ, U p ⬝ᵥ U p ≤ 1) (hW1 : ∀ᵐ p ∂τ, W p ⬝ᵥ W p ≤ 1)
    {g : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ → ℝ} (hg : Measurable g) {C c : ℝ}
    (hc : 0 ≤ c) (hgb : ∀ M N, Mᵀ = M → Nᵀ = N →
      |g (M, N)| ≤ C * Real.exp (c * (frobNorm M + frobNorm N))) :
    ∫ z, (∫ p, Real.exp (U p ⬝ᵥ (crvCoupling s k z).1 *ᵥ U p +
        W p ⬝ᵥ (crvCoupling s k z).2 *ᵥ W p) ∂τ) * g (crvCoupling s k z) ∂crvModel d θ =
      ∫ p, Real.exp ((s * (U p ⬝ᵥ U p) ^ 2 + s * (W p ⬝ᵥ W p) ^ 2) / 2 +
        k * ((1 + θ) * (U p ⬝ᵥ W p) ^ 2 - θ * (U p ⬝ᵥ U p) * (W p ⬝ᵥ W p))) *
        ∫ z, g ((crvCoupling s k z).1 + s • crvA θ (U p) + k • crvA θ (W p),
          (crvCoupling s k z).2 + k • crvA θ (U p) + s • crvA θ (W p)) ∂crvModel d θ ∂τ := by
  have hsec := crv_secondCountable_matrix (d := d)
  have hpair := isCRVPair_crvModel hd hθ hk
  have hC : 0 ≤ C := by
    have h := (abs_nonneg _).trans (hgb 0 0 (transpose_zero) (transpose_zero))
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  let F (q : (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) × V) : ℝ :=
    Real.exp (U q.2 ⬝ᵥ (crvCoupling s k q.1).1 *ᵥ U q.2 +
      W q.2 ⬝ᵥ (crvCoupling s k q.1).2 *ᵥ W q.2) * g (crvCoupling s k q.1)
  have hcpl := measurable_crvCoupling (d := d) s k
  have hFm : Measurable F := by
    have h1 : Measurable fun q : (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) × V =>
        U q.2 ⬝ᵥ (crvCoupling s k q.1).1 *ᵥ U q.2 :=
      continuous_crvQuad.measurable.comp
        ((measurable_fst.comp (hcpl.comp measurable_fst)).prodMk (hU.comp measurable_snd))
    have h2 : Measurable fun q : (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) × V =>
        W q.2 ⬝ᵥ (crvCoupling s k q.1).2 *ᵥ W q.2 :=
      continuous_crvQuad.measurable.comp
        ((measurable_snd.comp (hcpl.comp measurable_fst)).prodMk (hW.comp measurable_snd))
    exact (h1.add h2).exp.mul (hg.comp (hcpl.comp measurable_fst))
  have hFi : Integrable F ((crvModel d θ).prod τ) := by
    have h1 := (integrable_exp_crvModel hd hθ ((c + 1) * (2 * √s))).const_mul C
    have h2 : Integrable (fun q : (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) × V =>
        C * Real.exp ((c + 1) * (2 * √s) * (frobNorm q.1.1 + frobNorm q.1.2)))
        ((crvModel d θ).prod τ) := h1.comp_fst τ
    refine h2.mono' hFm.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hpair.symm_left,
      Measure.quasiMeasurePreserving_fst.ae hpair.symm_right,
      Measure.quasiMeasurePreserving_snd.ae hU1,
      Measure.quasiMeasurePreserving_snd.ae hW1] with q hq1 hq2 hq3 hq4
    obtain ⟨h3, h4⟩ := frobNorm_crvCoupling_le hk q.1
    have h5 := (le_abs_self _).trans ((abs_crvQuad_le (crvCoupling s k q.1).1 (U q.2)).trans
      (mul_le_of_le_one_right (frobNorm_nonneg _) hq3))
    have h6 := (le_abs_self _).trans ((abs_crvQuad_le (crvCoupling s k q.1).2 (W q.2)).trans
      (mul_le_of_le_one_right (frobNorm_nonneg _) hq4))
    have h7 : |g (crvCoupling s k q.1)| ≤ C * Real.exp (c *
      (frobNorm (crvCoupling s k q.1).1 + frobNorm (crvCoupling s k q.1).2)) := hgb _ _ hq1 hq2
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    refine (mul_le_mul (Real.exp_le_exp.2 (add_le_add h5 h6)) h7 (abs_nonneg _)
      (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
    have h8 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (by linarith : 0 ≤ c + 1)
    calc _ = (c + 1) * (frobNorm (crvCoupling s k q.1).1 + frobNorm (crvCoupling s k q.1).2) := by
          ring
      _ ≤ _ := h8
      _ = _ := by ring
  calc _ = ∫ z, ∫ p, F (z, p) ∂τ ∂crvModel d θ :=
        integral_congr_ae (Filter.Eventually.of_forall fun z => (integral_mul_const _ _).symm)
    _ = ∫ p, ∫ z, F (z, p) ∂crvModel d θ ∂τ := integral_integral_swap hFi
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun p =>
        hpair.integral_exp_mul (U p) (W p) hg)

/-- A bound for the entries of `H` in terms of an exponential. -/
private theorem exists_abs_crvH_le_exp (hd : 0 < d) : ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
    ∀ M : Matrix (Fin d) (Fin d) ℝ, Mᵀ = M → ∀ i j,
      |crvH M i j| ≤ C * Real.exp (c * frobNorm M) := by
  obtain ⟨C, hC, h⟩ := exists_abs_crvH_le hd
  have hρ : 0 ≤ ((d : ℝ) - 1) / 2 := by
    have : (1 : ℝ) ≤ d := mod_cast hd
    linarith
  refine ⟨C, ((d : ℝ) - 1) / 2, hC, hρ, fun M hM i j => (h M hM i j).trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have h1 := frobNorm_nonneg M
  rw [mul_comm, Real.exp_mul]
  exact Real.rpow_le_rpow (by positivity) (by linarith [Real.add_one_le_exp (frobNorm M)]) hρ

theorem crvExp_eq (hd : 0 < d) (M : Matrix (Fin d) (Fin d) ℝ) :
    NormedSpace.exp M = crvJ M • crvH M := by
  rw [crvH, smul_smul, mul_inv_cancel₀ (crvJ_pos hd M).ne', one_smul]

theorem crv_abs_trace_mul_le {A B : Matrix (Fin d) (Fin d) ℝ} {a b : ℝ} (ha : 0 ≤ a)
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) : |(A * B).trace| ≤ d ^ 2 * (a * b) := by
  have h1 (i j : Fin d) : |A i j * B j i| ≤ a * b := by
    rw [abs_mul]; exact mul_le_mul (hA i j) (hB j i) (abs_nonneg _) ha
  have h2 (i : Fin d) : |∑ j, A i j * B j i| ≤ d * (a * b) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun j _ => h1 i j).trans_eq (by simp))
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h2 i).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem crv_abs_trace_le {A : Matrix (Fin d) (Fin d) ℝ} {a : ℝ}
    (hA : ∀ i j, |A i j| ≤ a) : |A.trace| ≤ d * a :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun i _ => hA i i).trans_eq (by simp))

private theorem measurable_crvH_entry (i j : Fin d) :
    Measurable fun M : Matrix (Fin d) (Fin d) ℝ => crvH M i j :=
  (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_crvH)

theorem measurable_crvH_trace_mul : Measurable
    fun p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ =>
      (crvH p.1 * crvH p.2).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    ((measurable_crvH_entry i j).comp measurable_fst).mul
      ((measurable_crvH_entry j i).comp measurable_snd)

theorem measurable_crvH_trace :
    Measurable fun M : Matrix (Fin d) (Fin d) ℝ => (crvH M).trace := by
  simp only [Matrix.trace, diag_apply]
  exact Finset.measurable_fun_sum _ fun i _ => measurable_crvH_entry i i

/-- The two-point function as an integral over the sphere. -/
theorem integral_crvModel_two (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1)))
    (hk : |k| ≤ s) :
    ∫ z, (NormedSpace.exp (crvCoupling s k z).1 * NormedSpace.exp (crvCoupling s k z).2).trace
      ∂crvModel d θ =
    Real.exp s * ∫ p, Real.exp (k * ((1 + θ) * (p.1 ⬝ᵥ p.2) ^ 2 - θ)) *
      ∫ z, (crvH ((crvCoupling s k z).1 + s • crvA θ p.1 + k • crvA θ p.2) *
        crvH ((crvCoupling s k z).2 + k • crvA θ p.1 + s • crvA θ p.2)).trace ∂crvModel d θ
      ∂(crvSphere d).prod (crvSphere d) := by
  have hd0 : 0 < d := by omega
  obtain ⟨C, c, hC, hc, hH⟩ := exists_abs_crvH_le_exp hd0
  have h1 : ∀ᵐ p ∂(crvSphere d).prod (crvSphere d), p.1 ⬝ᵥ p.1 = 1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_crvSphere hd0)
  have h2 : ∀ᵐ p ∂(crvSphere d).prod (crvSphere d), p.2 ⬝ᵥ p.2 = 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_crvSphere hd0)
  have h := crvModel_tilt hd hθ hk (τ := (crvSphere d).prod (crvSphere d)) measurable_fst
    measurable_snd (h1.mono fun p hp => hp.le) (h2.mono fun p hp => hp.le)
    measurable_crvH_trace_mul (C := d ^ 2 * (C * C)) hc fun M N hM hN => by
      refine (crv_abs_trace_mul_le (by positivity) (hH M hM) (hH N hN)).trans_eq ?_
      rw [mul_add, Real.exp_add]; ring
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)) (h.trans ?_)
  · simp only []
    have e : ∫ p, Real.exp (p.1 ⬝ᵥ (crvCoupling s k z).1 *ᵥ p.1 +
        p.2 ⬝ᵥ (crvCoupling s k z).2 *ᵥ p.2) ∂(crvSphere d).prod (crvSphere d) =
        crvJ (crvCoupling s k z).1 * crvJ (crvCoupling s k z).2 := by
      simp only [Real.exp_add]
      exact integral_prod_mul (μ := crvSphere d) (ν := crvSphere d)
        (fun w => Real.exp (w ⬝ᵥ (crvCoupling s k z).1 *ᵥ w))
        fun w => Real.exp (w ⬝ᵥ (crvCoupling s k z).2 *ᵥ w)
    rw [e, crvExp_eq hd0 (crvCoupling s k z).1, crvExp_eq hd0 (crvCoupling s k z).2,
      Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul,
      mul_assoc]
  · rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hp1, hp2, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring

/-- The one-point function as an integral over the sphere. -/
theorem integral_crvModel_one (hd : 2 ≤ d) (hθ : θ ∈ Set.Ioc (-1 : ℝ) (1 / ((d : ℝ) - 1)))
    (hs : 0 ≤ s) :
    ∫ z, (NormedSpace.exp (crvCoupling s s z).1).trace ∂crvModel d θ =
    Real.exp (s / 2) * ∫ u, ∫ z, (crvH ((crvCoupling s s z).1 + s • crvA θ u)).trace
      ∂crvModel d θ ∂crvSphere d := by
  have hd0 : 0 < d := by omega
  obtain ⟨C, c, hC, hc, hH⟩ := exists_abs_crvH_le_exp hd0
  have h1 := ae_crvSphere hd0
  have h := crvModel_tilt hd hθ (abs_of_nonneg hs).le (τ := crvSphere d) (U := id)
    (W := fun _ => 0) measurable_id measurable_const (h1.mono fun p hp => hp.le)
    (Filter.Eventually.of_forall fun p => by simp)
    (measurable_crvH_trace.comp measurable_fst) (C := d * C) hc fun M N hM hN => by
      refine (crv_abs_trace_le (hH M hM)).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (frobNorm_nonneg N)) hc
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)) (h.trans ?_)
  · simp only [id, zero_dotProduct, add_zero, Function.comp_apply]
    rw [crvExp_eq hd0 (crvCoupling s s z).1, trace_smul, smul_eq_mul]
    rfl
  · rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h1] with u hu
    simp only [id, hu, dotProduct_zero, crvA_zero, smul_zero, add_zero,
      Function.comp_apply]
    congr 2
    ring

end MatrixChaos.Comparisons
