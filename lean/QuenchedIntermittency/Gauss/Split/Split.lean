module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.CovarianceBilinDual
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import QuenchedIntermittency.Gauss.Field.Basis

/-! # The finite Cameron–Martin splitting of a Gaussian measure (`07-flat.tex`, Lemma 9.4 route)

Let `μ` be a centred Gaussian Borel probability measure on a second countable real Banach space `E`,
`ℓ_i ∈ E*` (`i < n`) orthonormal in `L²(μ)` and `h_i = ∫ ℓ_i(x) x dμ` (the data of
`qigfield_exists_basis`).  With `P_n x = x - Σ_{i<n} ℓ_i(x) h_i`, the vector `((ℓ_i x)_{i<n}, P_n x)`
is Gaussian with `ℓ_i x` uncorrelated with every functional of `P_n x`, hence
`(ℓ_i(x))_{i<n} ~ N(0, I_n)` is independent of `P_n x` (`qigaussA_map_eq`), and
`x = Σ_{i<n} ℓ_i(x) h_i + P_n x` gives `qigaussA_split`. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace QuenchedIntermittency.Gauss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The projection `P_n x = x - Σ_{i<n} ℓ_i(x) h_i` removing the first `n` Gaussian coordinates. -/
@[expose] noncomputable def qigaussA_proj (n : ℕ) (ℓ : ℕ → StrongDual ℝ E) (h : ℕ → E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - ∑ i : Fin n, (ℓ i).smulRight (h i)

theorem qigaussA_proj_apply (n : ℕ) (ℓ : ℕ → StrongDual ℝ E) (h : ℕ → E) (x : E) :
    qigaussA_proj n ℓ h x = x - ∑ i : Fin n, ℓ i x • h i := by
  simp [qigaussA_proj]

section Split

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsGaussian μ] {n : ℕ} {ℓ : ℕ → StrongDual ℝ E} {h : ℕ → E}

private theorem cov_eq (hμ : ∫ x, x ∂μ = 0) (a b : StrongDual ℝ E) :
    covarianceBilinDual μ a b = ∫ x, a x * b x ∂μ := by
  rw [covarianceBilinDual_apply' IsGaussian.memLp_two_id]
  simp [hμ]

private theorem cov_proj (hμ : ∫ x, x ∂μ = 0)
    (hon : ∀ i j : ℕ, i < n → j < n → ∫ x, ℓ i x * ℓ j x ∂μ = if i = j then 1 else 0)
    (hh : ∀ i, i < n → h i = ∫ x, ℓ i x • x ∂μ) (i : Fin n) (b : StrongDual ℝ E) :
    covarianceBilinDual μ (ℓ i) (b ∘L qigaussA_proj n ℓ h) = 0 := by
  have hp : b ∘L qigaussA_proj n ℓ h = b - ∑ j : Fin n, b (h j) • ℓ j := by
    ext x; simp [qigaussA_proj_apply, mul_comm]
  have e : b (h i) = ∫ x, ℓ i x * b x ∂μ := by
    rw [hh i i.2]; exact qigfield_apply_integral_smul IsGaussian.memLp_two_id _ _
  rw [hp, map_sub, map_sum, cov_eq hμ]
  simp_rw [map_smul, smul_eq_mul, cov_eq hμ, hon i _ i.2 (Fin.is_lt _), Fin.val_inj]
  simp [e]

omit [CompleteSpace E] in
private theorem hasGaussianLaw_pair (n : ℕ) (ℓ : ℕ → StrongDual ℝ E) (h : ℕ → E) :
    HasGaussianLaw (fun x => ((fun i : Fin n => ℓ i x), qigaussA_proj n ℓ h x)) μ := by
  have := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun
    ((ContinuousLinearMap.pi fun i : Fin n => ℓ i).prod (qigaussA_proj n ℓ h))
  simpa using this

/-- **Independence of the finite Gaussian coordinates and the remainder.** For `μ` centred Gaussian
and `ℓ_i`, `h_i` as in `qigfield_exists_basis` (`i < n`), the law of `((ℓ_i x)_{i<n}, P_n x)` is the
product of the standard Gaussian `N(0, I_n)` and the law of `P_n x`. -/
theorem qigaussA_map_eq (hμ : ∫ x, x ∂μ = 0)
    (hon : ∀ i j : ℕ, i < n → j < n → ∫ x, ℓ i x * ℓ j x ∂μ = if i = j then 1 else 0)
    (hh : ∀ i, i < n → h i = ∫ x, ℓ i x • x ∂μ) :
    μ.map (fun x => ((fun i : Fin n => ℓ i x), qigaussA_proj n ℓ h x)) =
      (Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (μ.map (qigaussA_proj n ℓ h)) := by
  have hXY := hasGaussianLaw_pair (μ := μ) n ℓ h
  have hmeas (i : Fin n) : AEMeasurable (fun x => ℓ i x) μ := (ℓ i).continuous.aemeasurable
  have hind : IndepFun (fun x (i : Fin n) => ℓ i x) (qigaussA_proj n ℓ h) μ := by
    refine hXY.indepFun_of_covariance_strongDual fun L₁ L₂ => ?_
    have ha : L₁ ∘ (fun x (i : Fin n) => ℓ i x) =
        ⇑(∑ i : Fin n, L₁ (fun j => if i = j then 1 else 0) • (ℓ i : StrongDual ℝ E)) := by
      ext x
      have := LinearMap.pi_apply_eq_sum_univ (L₁ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (fun i => ℓ i x)
      simpa [mul_comm] using this
    rw [ha, show L₂ ∘ qigaussA_proj n ℓ h = ⇑(L₂ ∘L qigaussA_proj n ℓ h) from rfl,
      ← covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id, map_sum]
    simp [cov_proj hμ hon hh]
  have hi : iIndepFun (fun (i : Fin n) x => ℓ i x) μ := by
    refine HasGaussianLaw.iIndepFun_of_covariance_eq_zero hXY.fst fun i j hij => ?_
    rw [← covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id, cov_eq hμ,
      hon i j i.2 j.2]
    have : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    simp [this]
  have hlaw (i : Fin n) : μ.map (fun x => ℓ i x) = gaussianReal 0 1 := by
    have h1 : μ[fun x => ℓ i x] = 0 := by
      have := ContinuousLinearMap.integral_comp_comm (ℓ i) (IsGaussian.integrable_id (μ := μ))
      simpa [hμ] using this
    have h2 : Var[fun x => ℓ i x; μ] = 1 := by
      rw [← covarianceBilinDual_self_eq_variance IsGaussian.memLp_two_id, cov_eq hμ, hon i i i.2 i.2]
      simp
    rw [(hXY.fst.eval i).map_eq_gaussianReal, h1, h2]
    simp
  rw [(indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).1 hind,
    (iIndepFun_iff_map_fun_eq_pi_map hmeas).1 hi]
  simp_rw [hlaw]

/-- **The finite Cameron–Martin splitting** (`qigaussA_split`): `X = Σ_{i<n} ξ_i h_i + X'_n` with
`ξ = (ℓ_i(X))_{i<n} ~ N(0, I_n)` independent of `X'_n = P_n X`: the law `μ` is the image of
`N(0, I_n) ⊗ law(P_n X)` under `(t, y) ↦ Σ_{i<n} t_i h_i + y`. -/
theorem qigaussA_split (hμ : ∫ x, x ∂μ = 0)
    (hon : ∀ i j : ℕ, i < n → j < n → ∫ x, ℓ i x * ℓ j x ∂μ = if i = j then 1 else 0)
    (hh : ∀ i, i < n → h i = ∫ x, ℓ i x • x ∂μ) :
    μ = ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (μ.map (qigaussA_proj n ℓ h))).map
      (fun p : (Fin n → ℝ) × E => ∑ i, p.1 i • h i + p.2) := by
  rw [← qigaussA_map_eq hμ hon hh, Measure.map_map (by fun_prop) (by fun_prop)]
  conv_lhs => rw [← Measure.map_id (μ := μ)]
  refine Measure.map_congr (Filter.Eventually.of_forall fun x => ?_)
  simp [qigaussA_proj_apply]

end Split

end QuenchedIntermittency.Gauss
