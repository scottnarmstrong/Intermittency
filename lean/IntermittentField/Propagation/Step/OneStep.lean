module

public import IntermittentField.Propagation.Step.Step1
public import IntermittentField.Propagation.Step.Fresh
import IntermittentField.Propagation.Semigroup.Regularity
import Mathlib.Probability.Independence.Integration

/-! # The one-step estimate: Steps 1–5 on a finite family of probability tuples

`04:105`–`04:141`. The design average `⟨⟨·⟩⟩` is a finite average `∑_t c_t E[·]` over the indices
`t = (i, x, T)`; for each `t` there are tuples `X, U` (child and lagged), the factors `T, P` with `X ⟂ T`,
`U ⟂ P`, the correction `Σ`, and the remainder `R^d`, all measurable in the shells.
* `pgstep_step1_int`: the integrated form of the pointwise Step 1 (`pgstep_step1_pt`).
* `pgstep_assemble`: Steps 1–5 combined: `∑_t c_t E f(Z_t) = ∑_t c_t E f(X_t) + ℓ ∑_t c_t E 𝓛f(X_t) + O(…)`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open scoped Matrix.Norms.Elementwise

namespace IntermittentField

variable {d N r : ℕ}

/-- `|Φ(V)| ≤ ‖f‖*` for `Φ(V) = Df(V)[V]`. -/
theorem pgstep_phi_le {f : (Fin N → Fin r → Mat d) → ℝ} (hfn : pgsemiNorm f ≠ ⊤)
    (V : Fin N → Fin r → Mat d) : |fderiv ℝ f V V| ≤ (pgsemiNorm f).toReal := by
  have h := pgsemi_weighted_eval_le hfn (by norm_num : 1 ≤ 4) V (fun _ ↦ V)
  simp only [iteratedFDeriv_one_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton,
    pow_one] at h
  have hV := pgsemi_frob_nonneg V
  have hB : 0 ≤ (pgsemiNorm f).toReal := ENNReal.toReal_nonneg
  have h2 : (1 + pgsemiFrob V) * |fderiv ℝ f V V| ≤ (1 + pgsemiFrob V) * (pgsemiNorm f).toReal :=
    h.trans (by nlinarith [hB, hV])
  exact le_of_mul_le_mul_left h2 (by linarith)

/-- `2x ≤ s + x²/s`. -/
theorem pgstep_amgm {x s : ℝ} (hs : 0 < s) : 2 * x ≤ s + s⁻¹ * x ^ 2 := by
  have : s + s⁻¹ * x ^ 2 - 2 * x = s⁻¹ * (s - x) ^ 2 := by field_simp; ring
  have : 0 ≤ s⁻¹ * (s - x) ^ 2 := by positivity
  linarith

/-- `ω ↦ Df(Y ω)[V ω]` is a.e. measurable. -/
theorem pgstep_aem_fderiv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) {Y V : Ω → Fin N → Fin r → Mat d}
    (hY : AEMeasurable Y μ) (hV : AEMeasurable V μ) :
    AEMeasurable (fun ω ↦ fderiv ℝ f (Y ω) (V ω)) μ := by
  have hdf : Continuous (fun V ↦ fderiv ℝ f V) := hf.continuous_fderiv (by norm_num)
  have hc2 : Continuous fun p : (Fin N → Fin r → Mat d) × (Fin N → Fin r → Mat d) ↦
      fderiv ℝ f p.1 p.2 := (hdf.comp continuous_fst).clm_apply continuous_snd
  exact hc2.measurable.comp_aemeasurable (hY.prodMk hV)

/-- Step 1, integrated: with `Δ = −δ W + (1−δ)(H + R^d)`, `Y = W − R^v`, for `σ, ρ > 0`. -/
theorem pgstep_step1_int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (hfn : pgsemiNorm f ≠ ⊤)
    {W Rv H Rd : Ω → Fin N → Fin r → Mat d} (hW : Measurable W) (hRv : Measurable Rv)
    (hH : Measurable H) (hRd : Measurable Rd) {δ σ ρ : ℝ} (hδ : |δ| ≤ 1) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hΔ2 : Integrable (fun ω ↦ pgsemiFrob ((-δ) • W ω + (1 - δ) • (H ω + Rd ω)) ^ 2) μ)
    (hRH2 : Integrable (fun ω ↦ pgsemiFrob (Rv ω) ^ 2 + pgsemiFrob (H ω) ^ 2) μ)
    (hH1 : Integrable (fun ω ↦ pgsemiFrob (H ω)) μ)
    (hRd2 : Integrable (fun ω ↦ pgsemiFrob (Rd ω) ^ 2) μ) :
    |∫ ω, f (W ω + ((-δ) • W ω + (1 - δ) • (H ω + Rd ω))) ∂μ - ∫ ω, f (W ω) ∂μ +
        δ * ∫ ω, fderiv ℝ f (W ω - Rv ω) (W ω - Rv ω) ∂μ -
        (1 - δ) * ∫ ω, fderiv ℝ f (W ω - Rv ω) (H ω) ∂μ| ≤
      (pgsemiNorm f).toReal * (1 / 2 * ∫ ω, pgsemiFrob ((-δ) • W ω + (1 - δ) • (H ω + Rd ω)) ^ 2 ∂μ +
        |δ| * σ + (|δ| / σ + 1) * ∫ ω, (pgsemiFrob (Rv ω) ^ 2 + pgsemiFrob (H ω) ^ 2) ∂μ + ρ +
        ρ⁻¹ * ∫ ω, pgsemiFrob (Rd ω) ^ 2 ∂μ) := by
  set B := (pgsemiNorm f).toReal with hB
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hmeas : ∀ {V K : Ω → Fin N → Fin r → Mat d}, Measurable V → Measurable K →
      AEStronglyMeasurable (fun ω ↦ fderiv ℝ f (V ω) (K ω)) μ := fun hV hK ↦
    (pgstep_aem_fderiv hf hV.aemeasurable hK.aemeasurable).aestronglyMeasurable
  set Δ : Ω → Fin N → Fin r → Mat d := fun ω ↦ (-δ) • W ω + (1 - δ) • (H ω + Rd ω) with hΔdef
  have hΔm : Measurable Δ := by
    exact (hW.const_smul (-δ)).add ((hH.add hRd).const_smul (1 - δ))
  have hYm : Measurable fun ω ↦ W ω - Rv ω := hW.sub hRv
  have hfc : Continuous f := hf.continuous
  have hi0 : ∀ {V : Ω → Fin N → Fin r → Mat d}, Measurable V → Integrable (fun ω ↦ f (V ω)) μ :=
    fun hV ↦ Integrable.of_bound (hfc.measurable.comp hV).aestronglyMeasurable B
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact pgsemi_abs_le_norm hfn _)
  have hiΦ : Integrable (fun ω ↦ fderiv ℝ f (W ω - Rv ω) (W ω - Rv ω)) μ :=
    Integrable.of_bound (hmeas hYm hYm) B
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact pgstep_phi_le hfn _)
  have hiH : Integrable (fun ω ↦ fderiv ℝ f (W ω - Rv ω) (H ω)) μ :=
    (hH1.const_mul B).mono' (hmeas hYm hH)
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact pgstep_fderiv_le hfn _ _)
  have hWΔ : Measurable fun ω ↦ W ω + Δ ω := hW.add hΔm
  have hq1 : Integrable (fun ω ↦ 1 / 2 * pgsemiFrob (Δ ω) ^ 2) μ := hΔ2.const_mul _
  have hq3 : Integrable (fun ω ↦ (|δ| / σ + 1) * (pgsemiFrob (Rv ω) ^ 2 + pgsemiFrob (H ω) ^ 2)) μ :=
    hRH2.const_mul _
  have hq5 : Integrable (fun ω ↦ ρ⁻¹ * pgsemiFrob (Rd ω) ^ 2) μ := hRd2.const_mul _
  have hq : Integrable (fun ω ↦ B * (1 / 2 * pgsemiFrob (Δ ω) ^ 2 + |δ| * σ +
      (|δ| / σ + 1) * (pgsemiFrob (Rv ω) ^ 2 + pgsemiFrob (H ω) ^ 2) + ρ +
      ρ⁻¹ * pgsemiFrob (Rd ω) ^ 2)) μ :=
    ((((hq1.add (integrable_const _)).add hq3).add (integrable_const _)).add hq5).const_mul B
  have hpt : ∀ ω, |f (W ω + Δ ω) - f (W ω) + δ * fderiv ℝ f (W ω - Rv ω) (W ω - Rv ω) -
      (1 - δ) * fderiv ℝ f (W ω - Rv ω) (H ω)| ≤ B * (1 / 2 * pgsemiFrob (Δ ω) ^ 2 + |δ| * σ +
      (|δ| / σ + 1) * (pgsemiFrob (Rv ω) ^ 2 + pgsemiFrob (H ω) ^ 2) + ρ +
      ρ⁻¹ * pgsemiFrob (Rd ω) ^ 2) := fun ω ↦ by
    refine (pgstep_step1_pt hf hfn (W ω) (Rv ω) (H ω) (Rd ω) hδ).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hB0
    have a1 := pgstep_amgm (x := pgsemiFrob (Rv ω)) hσ
    have a2 := pgstep_amgm (x := pgsemiFrob (Rd ω)) hρ
    have hR2 := sq_nonneg (pgsemiFrob (Rv ω))
    have hH2 := sq_nonneg (pgsemiFrob (H ω))
    have hδ0 := abs_nonneg δ
    have h1 : 2 * |δ| * pgsemiFrob (Rv ω) ≤ |δ| * σ + |δ| / σ * pgsemiFrob (Rv ω) ^ 2 := by
      have := mul_le_mul_of_nonneg_left a1 hδ0
      rw [div_eq_mul_inv]
      nlinarith
    have h2 : 2 * (pgsemiFrob (Rv ω) * pgsemiFrob (H ω)) ≤
        pgsemiFrob (Rv ω) ^ 2 + pgsemiFrob (H ω) ^ 2 := by
      nlinarith [sq_nonneg (pgsemiFrob (Rv ω) - pgsemiFrob (H ω))]
    have h3 : |δ| / σ * pgsemiFrob (Rv ω) ^ 2 ≤
        |δ| / σ * (pgsemiFrob (Rv ω) ^ 2 + pgsemiFrob (H ω) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hint : ∫ ω, (f (W ω + Δ ω) - f (W ω) + δ * fderiv ℝ f (W ω - Rv ω) (W ω - Rv ω) -
      (1 - δ) * fderiv ℝ f (W ω - Rv ω) (H ω)) ∂μ =
      ∫ ω, f (W ω + ((-δ) • W ω + (1 - δ) • (H ω + Rd ω))) ∂μ - ∫ ω, f (W ω) ∂μ +
        δ * ∫ ω, fderiv ℝ f (W ω - Rv ω) (W ω - Rv ω) ∂μ -
        (1 - δ) * ∫ ω, fderiv ℝ f (W ω - Rv ω) (H ω) ∂μ := by
    have hI1 : Integrable (fun ω ↦ f (W ω + Δ ω) - f (W ω)) μ := (hi0 hWΔ).sub (hi0 hW)
    have hI2 : Integrable (fun ω ↦ f (W ω + Δ ω) - f (W ω) +
        δ * fderiv ℝ f (W ω - Rv ω) (W ω - Rv ω)) μ := hI1.add (hiΦ.const_mul δ)
    rw [integral_sub hI2 (hiH.const_mul (1 - δ)), integral_add hI1 (hiΦ.const_mul δ),
      integral_sub (hi0 hWΔ) (hi0 hW), integral_const_mul, integral_const_mul]
  have hqq : ∫ ω, B * (1 / 2 * pgsemiFrob (Δ ω) ^ 2 + |δ| * σ +
      (|δ| / σ + 1) * (pgsemiFrob (Rv ω) ^ 2 + pgsemiFrob (H ω) ^ 2) + ρ +
      ρ⁻¹ * pgsemiFrob (Rd ω) ^ 2) ∂μ =
      B * (1 / 2 * ∫ ω, pgsemiFrob (Δ ω) ^ 2 ∂μ + |δ| * σ +
        (|δ| / σ + 1) * ∫ ω, (pgsemiFrob (Rv ω) ^ 2 + pgsemiFrob (H ω) ^ 2) ∂μ + ρ +
        ρ⁻¹ * ∫ ω, pgsemiFrob (Rd ω) ^ 2 ∂μ) := by
    have e1 : Integrable (fun ω ↦ 1 / 2 * pgsemiFrob (Δ ω) ^ 2 + |δ| * σ) μ :=
      hq1.add (integrable_const _)
    have e2 : Integrable (fun ω ↦ 1 / 2 * pgsemiFrob (Δ ω) ^ 2 + |δ| * σ +
        (|δ| / σ + 1) * (pgsemiFrob (Rv ω) ^ 2 + pgsemiFrob (H ω) ^ 2)) μ := e1.add hq3
    have e3 : Integrable (fun ω ↦ 1 / 2 * pgsemiFrob (Δ ω) ^ 2 + |δ| * σ +
        (|δ| / σ + 1) * (pgsemiFrob (Rv ω) ^ 2 + pgsemiFrob (H ω) ^ 2) + ρ) μ :=
      e2.add (integrable_const _)
    rw [integral_const_mul, integral_add e3 hq5, integral_add e2 (integrable_const _),
      integral_add e1 hq3, integral_add hq1 (integrable_const _), integral_const_mul,
      integral_const_mul, integral_const_mul]
    simp [integral_const_mul]
  rw [← hint, ← hqq]
  exact norm_integral_le_of_norm_le hq (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hpt ω)

/-- The real-number bookkeeping of Steps 1–3. -/
theorem pgstep_combine {FZ FW FX LX ΦY ΦU DY QY QU δ ℓ e1 e2 e3 e4 : ℝ} (hδ : |δ| ≤ 1)
    (h1 : |FZ - FW + δ * ΦY - (1 - δ) * (DY + QY)| ≤ e1) (h2 : |FW - FX - ℓ * LX| ≤ e2)
    (h3 : |ΦY - ΦU| ≤ e3) (h4 : |QY - QU| ≤ e4) :
    |FZ - FX - ℓ * LX - (-δ * ΦU + (1 - δ) * QU) - (1 - δ) * DY| ≤ e1 + e2 + |δ| * e3 + 2 * e4 := by
  have key : FZ - FX - ℓ * LX - (-δ * ΦU + (1 - δ) * QU) - (1 - δ) * DY =
      (FZ - FW + δ * ΦY - (1 - δ) * (DY + QY)) + (FW - FX - ℓ * LX) + (-δ) * (ΦY - ΦU) +
        (1 - δ) * (QY - QU) := by ring
  have t3 : |(-δ) * (ΦY - ΦU)| ≤ |δ| * e3 := by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
  have t4 : |(1 - δ) * (QY - QU)| ≤ 2 * e4 := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith [(abs_le.1 hδ).1, (abs_le.1 hδ).2],
      by linarith [(abs_le.1 hδ).1, (abs_le.1 hδ).2]⟩) h4 (abs_nonneg _) (by norm_num)
  have tri : ∀ a b c e : ℝ, |a + b + c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e ↦ by
    have := abs_add_le (a + b + c) e
    have := abs_add_le (a + b) c
    have := abs_add_le a b
    linarith
  rw [key]
  linarith [tri (FZ - FW + δ * ΦY - (1 - δ) * (DY + QY)) (FW - FX - ℓ * LX) ((-δ) * (ΦY - ΦU))
    ((1 - δ) * (QY - QU))]

/-- The increment `X·T = (X_{ij} T_i)`. -/
abbrev pgstepRight (X : Fin N → Fin r → Mat d) (T : Fin N → Mat d) : Fin N → Fin r → Mat d :=
  fun i j ↦ X i j * T i

/-- **One index `t = (i, x, T)` of the average**: Steps 1, 2, 3b and 5 for the tuples `X, U`, the factors
`T, P`, the correction `Σ` with `A = E Σ`, and the remainder `R^d`: with `W = X(1 + T)`, `Y = U P`,
`H = U Σ`, `R^v = W − Y` and `Δ = −δ W + (1−δ)(H + R^d)`,
`E f(W + Δ) − E f(X) − ℓ E 𝓛f(X) = −δ E Φ(U) + (1−δ) E Df(U)[U A] + (1−δ) E Df(Y)[U(Σ − A)] + O(·)`. -/
theorem pgstep_pert {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (hfn : pgsemiNorm f ≠ ⊤)
    {X U Rd : Ω → Fin N → Fin r → Mat d} {T P Sg : Ω → Fin N → Mat d} (A : Fin N → Mat d)
    (hX : Measurable X) (hU : Measurable U) (hRd : Measurable Rd) (hT : Measurable T)
    (hP : Measurable P) (hSg : Measurable Sg)
    (hind : IndepFun X T μ) (hcomp : iIndepFun (fun ι ω ↦ T ω ι) μ)
    (hsym : ∀ ι, IdentDistrib (fun ω ↦ -T ω ι) (fun ω ↦ T ω ι) μ μ)
    (hmom4 : ∀ ι, Integrable (fun ω ↦ MatrixChaos.frobNorm (T ω ι) ^ 4) μ) {c4 : ℝ}
    (hc4 : ∀ ι, ∫ ω, MatrixChaos.frobNorm (T ω ι) ^ 4 ∂μ ≤ c4) {ℓ cc : ℝ}
    (hcov : ∀ ι a b c e, |MatrixChaos.covTensor μ (fun ω ↦ T ω ι) a b c e -
      ℓ * MatrixChaos.chat d a b c e| ≤ cc)
    (hindP : IndepFun U P μ)
    (hP1 : ∀ ι a b, Integrable (fun ω ↦ P ω ι a b) μ ∧ ∫ ω, P ω ι a b ∂μ = (1 : Mat d) a b)
    (hmom2 : ∀ ι, Integrable (fun ω ↦ MatrixChaos.frobNorm (P ω ι - 1) ^ 2) μ) {c2 : ℝ}
    (hc2 : ∀ ι, ∫ ω, MatrixChaos.frobNorm (P ω ι - 1) ^ 2 ∂μ ≤ c2) {εA : ℝ} (hεA : 0 ≤ εA)
    (hA : ∀ i, MatrixChaos.frobNorm (A i) ≤ εA) {δ σ ρ : ℝ} (hδ : |δ| ≤ 1) (hσ : 0 < σ) (hρ : 0 < ρ)
    (hU1 : Integrable (fun ω ↦ pgsemiFrob (U ω)) μ)
    (hΔ2 : Integrable (fun ω ↦ pgsemiFrob ((-δ) • pgstepRight (X ω) (fun i ↦ 1 + T ω i) +
      (1 - δ) • (pgstepRight (U ω) (Sg ω) + Rd ω)) ^ 2) μ)
    (hRH2 : Integrable (fun ω ↦ pgsemiFrob (pgstepRight (X ω) (fun i ↦ 1 + T ω i) -
      pgstepRight (U ω) (P ω)) ^ 2 + pgsemiFrob (pgstepRight (U ω) (Sg ω)) ^ 2) μ)
    (hH1 : Integrable (fun ω ↦ pgsemiFrob (pgstepRight (U ω) (Sg ω))) μ)
    (hRd2 : Integrable (fun ω ↦ pgsemiFrob (Rd ω) ^ 2) μ) :
    |∫ ω, f (pgstepRight (X ω) (fun i ↦ 1 + T ω i) + ((-δ) • pgstepRight (X ω) (fun i ↦ 1 + T ω i) +
          (1 - δ) • (pgstepRight (U ω) (Sg ω) + Rd ω))) ∂μ - ∫ ω, f (X ω) ∂μ -
        ℓ * ∫ ω, pgsemiL f (X ω) ∂μ - (-δ * ∫ ω, fderiv ℝ f (U ω) (U ω) ∂μ +
          (1 - δ) * ∫ ω, fderiv ℝ f (U ω) (pgstepRight (U ω) A) ∂μ) -
        (1 - δ) * ∫ ω, fderiv ℝ f (pgstepRight (U ω) (P ω))
          (pgstepRight (U ω) (fun i ↦ Sg ω i - A i)) ∂μ| ≤
      (pgsemiNorm f).toReal * (|δ| * σ + ρ + (80 * N ^ 4 * c4 + N * d ^ 4 / 2 * cc)) +
        (pgsemiNorm f).toReal / 2 * ∫ ω, pgsemiFrob ((-δ) • pgstepRight (X ω) (fun i ↦ 1 + T ω i) +
          (1 - δ) • (pgstepRight (U ω) (Sg ω) + Rd ω)) ^ 2 ∂μ +
        (pgsemiNorm f).toReal * (|δ| / σ + 1) * ∫ ω, (pgsemiFrob (pgstepRight (X ω)
          (fun i ↦ 1 + T ω i) - pgstepRight (U ω) (P ω)) ^ 2 +
          pgsemiFrob (pgstepRight (U ω) (Sg ω)) ^ 2) ∂μ +
        (pgsemiNorm f).toReal * ρ⁻¹ * ∫ ω, pgsemiFrob (Rd ω) ^ 2 ∂μ +
        |δ| * (16 * N ^ 2 * c2 * (pgsemiNorm f).toReal) * ∫ ω, pgsemiFrob (U ω) ∂μ +
        2 * (12 * N ^ 2 * c2 * (pgsemiNorm f).toReal) * ∫ ω, pgsemiFrob (pgstepRight (U ω) A) ∂μ := by
  classical
  have : BorelSpace (Fin N → Fin r → Mat d) := inferInstance
  have : OpensMeasurableSpace ((Fin N → Fin r → Mat d) × (Fin N → Fin r → Mat d)) := inferInstance
  set B := (pgsemiNorm f).toReal with hB
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hRm : ∀ {Y : Ω → Fin N → Fin r → Mat d} {S : Ω → Fin N → Mat d}, Measurable Y →
      Measurable S → Measurable fun ω ↦ pgstepRight (Y ω) (S ω) := fun {Y S} hY hS ↦
    (continuous_pi fun k ↦ continuous_pi fun j ↦
      ((continuous_apply j).comp ((continuous_apply k).comp continuous_fst)).matrix_mul
      ((continuous_apply k).comp continuous_snd) :
      Continuous fun p : (Fin N → Fin r → Mat d) × (Fin N → Mat d) ↦
        pgstepRight p.1 p.2).measurable.comp (hY.prodMk hS)
  have h1T : Measurable fun ω i ↦ (1 : Mat d) + T ω i :=
    measurable_pi_iff.2 fun i ↦ Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ by
      simp only [Matrix.add_apply]
      exact measurable_const.add ((measurable_pi_apply b).comp
        ((measurable_pi_apply a).comp ((measurable_pi_apply i).comp hT)))
  have hW := hRm hX h1T
  have hY := hRm hU hP
  have hH := hRm hU hSg
  have hUA := hRm hU (measurable_const (a := A))
  have hdf : Continuous (fun V ↦ fderiv ℝ f V) := hf.continuous_fderiv (by norm_num)
  have hc2' : Continuous fun p : (Fin N → Fin r → Mat d) × (Fin N → Fin r → Mat d) ↦
      fderiv ℝ f p.1 p.2 := (hdf.comp continuous_fst).clm_apply continuous_snd
  have hmeas : ∀ {V K : Ω → Fin N → Fin r → Mat d}, Measurable V → Measurable K →
      Measurable fun ω ↦ fderiv ℝ f (V ω) (K ω) := fun hV hK ↦ hc2'.measurable.comp (hV.prodMk hK)
  have hUAle : ∀ ω, pgsemiFrob (pgstepRight (U ω) A) ≤ pgsemiFrob (U ω) * εA := fun ω ↦
    pgsemi_frob_mul_right_le (U ω) A hεA hA
  have hUA1 : Integrable (fun ω ↦ pgsemiFrob (pgstepRight (U ω) A)) μ :=
    (hU1.mul_const εA).mono' (pgstep_frob_continuous.measurable.comp hUA).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (pgsemi_frob_nonneg _)]; exact hUAle ω)
  have hQi : Integrable (fun ω ↦ fderiv ℝ f (pgstepRight (U ω) (P ω)) (pgstepRight (U ω) A)) μ :=
    (hUA1.const_mul B).mono' (hmeas hY hUA).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact pgstep_fderiv_le hfn _ _)
  have hGi : Integrable (fun ω ↦ fderiv ℝ f (pgstepRight (U ω) (P ω)) (pgstepRight (U ω) (Sg ω))) μ :=
    (hH1.const_mul B).mono' (hmeas hY hH).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact pgstep_fderiv_le hfn _ _)
  have hlin : ∀ ω, fderiv ℝ f (pgstepRight (U ω) (P ω)) (pgstepRight (U ω) (fun i ↦ Sg ω i - A i)) =
      fderiv ℝ f (pgstepRight (U ω) (P ω)) (pgstepRight (U ω) (Sg ω)) -
        fderiv ℝ f (pgstepRight (U ω) (P ω)) (pgstepRight (U ω) A) := fun ω ↦ by
    rw [← map_sub]
    congr 1
    funext i j
    simp [mul_sub]
  have hDi : Integrable (fun ω ↦ fderiv ℝ f (pgstepRight (U ω) (P ω))
      (pgstepRight (U ω) (fun i ↦ Sg ω i - A i))) μ := by
    simp only [hlin]; exact hGi.sub hQi
  have hDQ : ∫ ω, fderiv ℝ f (pgstepRight (U ω) (P ω)) (pgstepRight (U ω) (Sg ω)) ∂μ =
      ∫ ω, fderiv ℝ f (pgstepRight (U ω) (P ω)) (pgstepRight (U ω) (fun i ↦ Sg ω i - A i)) ∂μ +
      ∫ ω, fderiv ℝ f (pgstepRight (U ω) (P ω)) (pgstepRight (U ω) A) ∂μ := by
    rw [← integral_add hDi hQi]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [hlin]
    ring
  -- the four ingredients
  have h5 := pgstep_fresh_step hX hT hind hcomp hsym hmom4 hc4 hcov hf hfn
  have h2 := pgstep_step2 hU hP hindP hP1 hmom2 hc2 hf hfn hU1
  have h3 := pgstep_lagged_dir hU hP hindP hP1 hmom2 hc2 hf hfn
    (dir := fun V ↦ pgstepRight V A)
    (continuous_pi fun k ↦ continuous_pi fun j ↦
      ((continuous_apply j).comp (continuous_apply k)).matrix_mul continuous_const) hUA1
  have h1 := pgstep_step1_int hf hfn (W := fun ω ↦ pgstepRight (X ω) (fun i ↦ 1 + T ω i))
    (Rv := fun ω ↦ pgstepRight (X ω) (fun i ↦ 1 + T ω i) - pgstepRight (U ω) (P ω))
    (H := fun ω ↦ pgstepRight (U ω) (Sg ω)) hW (hW.sub hY) hH hRd hδ hσ hρ hΔ2 hRH2 hH1 hRd2
  simp only [sub_sub_cancel] at h1
  rw [hDQ] at h1
  have h3' := pgstep_combine hδ h1 h5 h2 h3
  refine h3'.trans (le_of_eq ?_)
  ring

/-- The weighted sums of the per-index bounds. -/
private theorem pgstep_wsum_le {Z : Type*} [Fintype Z] {c : Z → ℝ}
    (hc1 : ∑ t, c t = 1) {a b dd u w : Z → ℝ} {SΔ Sv Sd S1 S2 : ℝ}
    (ha : ∑ t, c t * a t ≤ SΔ) (hb : ∑ t, c t * b t ≤ Sv) (hd : ∑ t, c t * dd t ≤ Sd)
    (hu : ∑ t, c t * u t ≤ S1) (hw : ∑ t, c t * w t ≤ S2) {α₀ α₁ α₂ α₃ α₄ α₅ : ℝ}
    (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (h₃ : 0 ≤ α₃) (h₄ : 0 ≤ α₄) (h₅ : 0 ≤ α₅) :
    ∑ t, c t * (α₀ + α₁ * a t + α₂ * b t + α₃ * dd t + α₄ * u t + α₅ * w t) ≤
      α₀ + α₁ * SΔ + α₂ * Sv + α₃ * Sd + α₄ * S1 + α₅ * S2 := by
  have e : ∑ t, c t * (α₀ + α₁ * a t + α₂ * b t + α₃ * dd t + α₄ * u t + α₅ * w t) =
      α₀ * ∑ t, c t + α₁ * ∑ t, c t * a t + α₂ * ∑ t, c t * b t + α₃ * ∑ t, c t * dd t +
        α₄ * ∑ t, c t * u t + α₅ * ∑ t, c t * w t := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [e, hc1]
  nlinarith [mul_le_mul_of_nonneg_left ha h₁, mul_le_mul_of_nonneg_left hb h₂,
    mul_le_mul_of_nonneg_left hd h₃, mul_le_mul_of_nonneg_left hu h₄, mul_le_mul_of_nonneg_left hw h₅]

/-- The weighted sum of the per-index estimates. -/
private theorem pgstep_wavg_combine {Z : Type*} [Fintype Z] {c : Z → ℝ} (hc0 : ∀ t, 0 ≤ c t)
    {FZ FX LX ΦU QU DY ε : Z → ℝ} {δ ℓ : ℝ} (hδ : |δ| ≤ 1)
    (h : ∀ t, |FZ t - FX t - ℓ * LX t - (-δ * ΦU t + (1 - δ) * QU t) - (1 - δ) * DY t| ≤ ε t) :
    |∑ t, c t * FZ t - ∑ t, c t * FX t - ℓ * ∑ t, c t * LX t| ≤ ∑ t, c t * ε t +
      |-δ * ∑ t, c t * ΦU t + (1 - δ) * ∑ t, c t * QU t| + 2 * |∑ t, c t * DY t| := by
  have e : ∑ t, c t * (FZ t - FX t - ℓ * LX t - (-δ * ΦU t + (1 - δ) * QU t) - (1 - δ) * DY t) =
      (∑ t, c t * FZ t - ∑ t, c t * FX t - ℓ * ∑ t, c t * LX t) -
        (-δ * ∑ t, c t * ΦU t + (1 - δ) * ∑ t, c t * QU t) - (1 - δ) * ∑ t, c t * DY t := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have h1 : |∑ t, c t * (FZ t - FX t - ℓ * LX t - (-δ * ΦU t + (1 - δ) * QU t) -
      (1 - δ) * DY t)| ≤ ∑ t, c t * ε t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hc0 t)]
    exact mul_le_mul_of_nonneg_left (h t) (hc0 t)
  rw [e] at h1
  have h2 : |(1 - δ) * ∑ t, c t * DY t| ≤ 2 * |∑ t, c t * DY t| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [(abs_le.1 hδ).1, (abs_le.1 hδ).2],
      by linarith [(abs_le.1 hδ).1, (abs_le.1 hδ).2]⟩) (abs_nonneg _)
  generalize (∑ t, c t * FZ t - ∑ t, c t * FX t - ℓ * ∑ t, c t * LX t) = L0 at *
  generalize (-δ * ∑ t, c t * ΦU t + (1 - δ) * ∑ t, c t * QU t) = Mq at *
  generalize (1 - δ) * ∑ t, c t * DY t = Dd at *
  have e2 : L0 = (L0 - Mq - Dd) + Mq + Dd := by ring
  have t1 := abs_add_le (L0 - Mq - Dd + Mq) Dd
  have t2 := abs_add_le (L0 - Mq - Dd) Mq
  rw [e2]
  linarith

/-- **Steps 1–5 on the average** `⟨⟨·⟩⟩ = ∑_t c_t E[·]` over the finite index set `Z` (weights `c`, `∑ c = 1`):
`⟨⟨f(Z)⟩⟩ = ⟨⟨f(X)⟩⟩ + ℓ ⟨⟨𝓛f(X)⟩⟩ + O(…)`, given the decoupling bound `hdec` for
`⟨⟨Df(Y)[U(Σ − A)]⟩⟩` (Step 3a, `pgstep_decoupling`), the stationarity identity `hstat`
`⟨⟨Df(U)[U A]⟩⟩ = μ ⟨⟨Φ(U)⟩⟩` (Step 3b) and the cancellation bound `hcancel` (Step 4, `pgstep_cancel`). -/
theorem pgstep_assemble {Z : Type*} [Fintype Z] {c : Z → ℝ} (hc0 : ∀ t, 0 ≤ c t)
    (hc1 : ∑ t, c t = 1) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : (Fin N → Fin r → Mat d) → ℝ} (hf : ContDiff ℝ 4 f) (hfn : pgsemiNorm f ≠ ⊤)
    {X U Rd : Z → Ω → Fin N → Fin r → Mat d} {T P Sg : Z → Ω → Fin N → Mat d}
    (A : Z → Fin N → Mat d)
    (hX : ∀ t, Measurable (X t)) (hU : ∀ t, Measurable (U t)) (hRd : ∀ t, Measurable (Rd t))
    (hT : ∀ t, Measurable (T t)) (hP : ∀ t, Measurable (P t)) (hSg : ∀ t, Measurable (Sg t))
    (hind : ∀ t, IndepFun (X t) (T t) μ) (hcomp : ∀ t, iIndepFun (fun ι ω ↦ T t ω ι) μ)
    (hsym : ∀ t ι, IdentDistrib (fun ω ↦ -T t ω ι) (fun ω ↦ T t ω ι) μ μ)
    (hmom4 : ∀ t ι, Integrable (fun ω ↦ MatrixChaos.frobNorm (T t ω ι) ^ 4) μ) {c4 : ℝ}
    (hc4 : ∀ t ι, ∫ ω, MatrixChaos.frobNorm (T t ω ι) ^ 4 ∂μ ≤ c4) {ℓ cc : ℝ}
    (hcov : ∀ t ι a b c' e, |MatrixChaos.covTensor μ (fun ω ↦ T t ω ι) a b c' e -
      ℓ * MatrixChaos.chat d a b c' e| ≤ cc)
    (hindP : ∀ t, IndepFun (U t) (P t) μ)
    (hP1 : ∀ t ι a b, Integrable (fun ω ↦ P t ω ι a b) μ ∧ ∫ ω, P t ω ι a b ∂μ = (1 : Mat d) a b)
    (hmom2 : ∀ t ι, Integrable (fun ω ↦ MatrixChaos.frobNorm (P t ω ι - 1) ^ 2) μ) {c2 : ℝ}
    (hc2 : ∀ t ι, ∫ ω, MatrixChaos.frobNorm (P t ω ι - 1) ^ 2 ∂μ ≤ c2) (hc2n : 0 ≤ c2) {εA : ℝ}
    (hεA : 0 ≤ εA) (hA : ∀ t i, MatrixChaos.frobNorm (A t i) ≤ εA) {δ σ ρ : ℝ} (hδ : |δ| ≤ 1)
    (hσ : 0 < σ) (hρ : 0 < ρ) (hU1 : ∀ t, Integrable (fun ω ↦ pgsemiFrob (U t ω)) μ)
    (hΔ2 : ∀ t, Integrable (fun ω ↦ pgsemiFrob ((-δ) • pgstepRight (X t ω) (fun i ↦ 1 + T t ω i) +
      (1 - δ) • (pgstepRight (U t ω) (Sg t ω) + Rd t ω)) ^ 2) μ)
    (hRH2 : ∀ t, Integrable (fun ω ↦ pgsemiFrob (pgstepRight (X t ω) (fun i ↦ 1 + T t ω i) -
      pgstepRight (U t ω) (P t ω)) ^ 2 + pgsemiFrob (pgstepRight (U t ω) (Sg t ω)) ^ 2) μ)
    (hH1 : ∀ t, Integrable (fun ω ↦ pgsemiFrob (pgstepRight (U t ω) (Sg t ω))) μ)
    (hRd2 : ∀ t, Integrable (fun ω ↦ pgsemiFrob (Rd t ω) ^ 2) μ) {SΔ Sv Sd S1 S2 : ℝ}
    (hSΔ : ∑ t, c t * ∫ ω, pgsemiFrob ((-δ) • pgstepRight (X t ω) (fun i ↦ 1 + T t ω i) +
      (1 - δ) • (pgstepRight (U t ω) (Sg t ω) + Rd t ω)) ^ 2 ∂μ ≤ SΔ)
    (hSv : ∑ t, c t * ∫ ω, (pgsemiFrob (pgstepRight (X t ω) (fun i ↦ 1 + T t ω i) -
      pgstepRight (U t ω) (P t ω)) ^ 2 + pgsemiFrob (pgstepRight (U t ω) (Sg t ω)) ^ 2) ∂μ ≤ Sv)
    (hSd : ∑ t, c t * ∫ ω, pgsemiFrob (Rd t ω) ^ 2 ∂μ ≤ Sd)
    (hS1 : ∑ t, c t * ∫ ω, pgsemiFrob (U t ω) ∂μ ≤ S1)
    (hS2 : ∑ t, c t * ∫ ω, pgsemiFrob (pgstepRight (U t ω) (A t)) ∂μ ≤ S2) {Bd μ' e6 : ℝ}
    (hdec : |∑ t, c t * ∫ ω, fderiv ℝ f (pgstepRight (U t ω) (P t ω))
      (pgstepRight (U t ω) (fun i ↦ Sg t ω i - A t i)) ∂μ| ≤ Bd)
    (hstat : ∑ t, c t * ∫ ω, fderiv ℝ f (U t ω) (pgstepRight (U t ω) (A t)) ∂μ =
      μ' * ∑ t, c t * ∫ ω, fderiv ℝ f (U t ω) (U t ω) ∂μ)
    (hcancel : |-δ * (∑ t, c t * ∫ ω, fderiv ℝ f (U t ω) (U t ω) ∂μ) +
      (1 - δ) * μ' * (∑ t, c t * ∫ ω, fderiv ℝ f (U t ω) (U t ω) ∂μ)| ≤ e6) :
    |∑ t, c t * ∫ ω, f (pgstepRight (X t ω) (fun i ↦ 1 + T t ω i) +
          ((-δ) • pgstepRight (X t ω) (fun i ↦ 1 + T t ω i) +
            (1 - δ) • (pgstepRight (U t ω) (Sg t ω) + Rd t ω))) ∂μ -
        ∑ t, c t * ∫ ω, f (X t ω) ∂μ - ℓ * ∑ t, c t * ∫ ω, pgsemiL f (X t ω) ∂μ| ≤
      (pgsemiNorm f).toReal * (1 / 2 * SΔ + |δ| * σ + (|δ| / σ + 1) * Sv + ρ + ρ⁻¹ * Sd +
        (80 * N ^ 4 * c4 + N * d ^ 4 / 2 * cc)) +
        |δ| * (16 * N ^ 2 * c2 * ((pgsemiNorm f).toReal * S1)) +
        2 * (12 * N ^ 2 * c2 * ((pgsemiNorm f).toReal * S2)) + 2 * Bd + e6 := by
  set B := (pgsemiNorm f).toReal with hB
  have hB0 : 0 ≤ B := ENNReal.toReal_nonneg
  have hper := fun t ↦ pgstep_pert hf hfn (A t) (hX t) (hU t) (hRd t) (hT t) (hP t) (hSg t) (hind t)
    (hcomp t) (hsym t) (hmom4 t) (hc4 t) (hcov t) (hindP t) (hP1 t) (hmom2 t) (hc2 t) hεA (hA t) hδ hσ hρ
    (hU1 t) (hΔ2 t) (hRH2 t) (hH1 t) (hRd2 t)
  have hc := pgstep_wavg_combine hc0 hδ hper
  rw [hstat] at hc
  have hb := pgstep_wsum_le hc1 hSΔ hSv hSd hS1 hS2 (α₀ := B * (|δ| * σ + ρ + (80 * N ^ 4 * c4 + N * d ^ 4 / 2 * cc)))
    (α₁ := B / 2) (α₂ := B * (|δ| / σ + 1)) (α₃ := B * ρ⁻¹) (α₄ := |δ| * (16 * N ^ 2 * c2 * B))
    (α₅ := 2 * (12 * N ^ 2 * c2 * B)) (by positivity) (by have := hσ.le; positivity)
    (by positivity) (by positivity) (by positivity)
  have hcn : |-δ * (∑ t, c t * ∫ ω, fderiv ℝ f (U t ω) (U t ω) ∂μ) +
      (1 - δ) * (μ' * ∑ t, c t * ∫ ω, fderiv ℝ f (U t ω) (U t ω) ∂μ)| ≤ e6 := by
    rwa [← mul_assoc]
  have hd2 := mul_le_mul_of_nonneg_left hdec (by norm_num : (0 : ℝ) ≤ 2)
  refine hc.trans (le_trans (add_le_add (add_le_add hb hcn) hd2) (le_of_eq ?_))
  ring

end IntermittentField
