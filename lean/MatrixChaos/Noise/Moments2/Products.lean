module

public import MatrixChaos.Noise.Moments2.Centering
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import MatrixChaos.Frozen.Defs.kernelK
import MatrixChaos.Noise.Moments.Energy
import MatrixChaos.Noise.Moments.Increment
import MatrixChaos.Common.Euler.MomentsQ.Increment
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Integrability of the Euler coefficients, products and frozen spatial sections. -/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Noise

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X Y E : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]

private theorem memLp_noise_prod_of_moments {S : Type*} [MeasurableSpace S]
    {ν : Measure S} [IsFiniteMeasure ν] {D : Ω × S → ℝ}
    (hm : Measurable D) {p : ℝ} (hp : 0 < p) {C : ℝ}
    (hC : ∀ x, Integrable (fun ω => |D (ω, x)| ^ p) P ∧
      (∫ ω, |D (ω, x)| ^ p ∂P) ≤ C) :
    MemLp D (ENNReal.ofReal p) (P.prod ν) := by
  refine (integrable_norm_rpow_iff hm.aestronglyMeasurable (by simp [hp])
    ENNReal.ofReal_ne_top).1 ?_
  simp only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le]
  have h := (continuous_abs.measurable.comp hm).pow_const p
  refine (integrable_prod_iff' (h.aestronglyMeasurable (μ := P.prod ν))).2 ⟨
    .of_forall fun x => (hC x).1, ?_⟩
  refine (integrable_const C).mono' h.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
  exact .of_forall fun x => by
    change ‖∫ ω, ‖|D (ω, x)| ^ p‖ ∂P‖ ≤ C
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
      Real.norm_of_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg (D (ω, x))) p)]
      using (hC x).2

include hX in
private theorem noise_inc_memLp_prod
    (hk0 : k₀ 0 = 1) (hm : ∀ t, Measurable (Function.uncurry (Y t)))
    (he : ∀ t x, (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x)
    {s t : ℝ≥0} (hst : s ≤ t) (i j : Fin d) {p : ℝ} (hp : 0 < p) :
    MemLp (fun z : Ω × EuclideanSpace ℝ (Fin d) => (Y t z.1 z.2 - Y s z.1 z.2) i j)
      (ENNReal.ofReal p) (P.prod μ) := by
  let W (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := (Y t ω x - Y s ω x) i j
  have hmW : Measurable (Function.uncurry W) := (hm t).eval_matrix.sub (hm s).eval_matrix
  obtain ⟨hg, -, hm0, hc⟩ := noiseIncrement_entry_law hX
    (fun r x => (hm r).comp measurable_prodMk_right) he hst i j
  change IsGaussianProcess (fun x ω => W ω x) P at hg
  change ∀ x, (∫ ω, W ω x ∂P) = 0 at hm0
  change ∀ x y, (∫ ω, W ω x * W ω y ∂P) = _ at hc
  have hLaw (x : EuclideanSpace ℝ (Fin d)) : IdentDistrib (W · x) (W · 0) P P := by
    have hgx := hg.hasGaussianLaw_eval x
    have hg0 := hg.hasGaussianLaw_eval 0
    refine ⟨hgx.aemeasurable, hg0.aemeasurable, ?_⟩
    change P.map (W · x) = P.map (W · 0)
    rw [hgx.map_eq_gaussianReal, hg0.map_eq_gaussianReal, hm0, hm0,
      variance_of_integral_eq_zero hgx.aemeasurable (hm0 x),
      variance_of_integral_eq_zero hg0.aemeasurable (hm0 0)]
    simp only [pow_two, hc, kernelK, sub_self, smul_zero, hk0]
  have H (x : EuclideanSpace ℝ (Fin d)) : Integrable (fun ω => |W ω x| ^ p) P := by
    have H := ((hg.hasGaussianLaw_eval x).memLp (p := ENNReal.ofReal p)
      ENNReal.ofReal_ne_top).integrable_norm_rpow'
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.le] using H
  exact memLp_noise_prod_of_moments hmW hp fun x => ⟨H x,
    le_of_eq (((hLaw x).comp (by fun_prop : Measurable (fun r : ℝ => |r| ^ p))).integral_eq)⟩

theorem noise_frobNorm_transpose (M : Matrix (Fin d) (Fin d) ℝ) :
    frobNorm Mᵀ = frobNorm M := by
  apply (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp
  simp only [frobNorm_sq_eq_sum_entries, transpose_apply]
  exact Finset.sum_comm

private theorem noise_coeff_memLp_prod
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1) (hE : IsJointVersion hX β E)
    {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hΦm : Measurable Φ)
    {F : ℝ} (hΦ : ∀ x, frobNorm (Φ x) ≤ F) (s : ℝ≥0)
    (i j : Fin d) {p : ℝ} (hp : 2 ≤ p) :
    MemLp (fun z : Ω × EuclideanSpace ℝ (Fin d) => (Φ z.2 * (E s z.1 z.2)ᵀ) i j)
      (ENNReal.ofReal p) (P.prod μ) := by
  let S := EuclideanSpace ℝ (Fin d)
  let a (z : Ω × S) := (Φ z.2 * (E s z.1 z.2)ᵀ) i j
  have hm : Measurable a := by
    simp only [a, Matrix.mul_apply, transpose_apply]
    exact Finset.measurable_fun_sum _ fun k _ =>
      ((hΦm.comp measurable_snd).eval_matrix (i := i) (j := k)).mul
        ((hE.1 s).eval_matrix (i := j) (j := k))
  have hmF : Measurable fun z : Ω × S => frobNorm (E s z.1 z.2) := by
    change Measurable ((fun M : Matrix (Fin d) (Fin d) ℝ => frobNorm M) ∘ Function.uncurry (E s))
    simpa only [Real.rpow_one] using (continuous_frobNorm_rpow (d := d) (q := 1)
      zero_le_one).measurable.comp (hE.1 s)
  have hc : MemLp (fun z : Ω × S => frobNorm (E s z.1 z.2)) (ENNReal.ofReal p) (P.prod μ) := by
    refine memLp_noise_prod_of_moments
      (C := (d : ℝ) ^ (p / 2) * Real.exp (β ^ 2 * tensorAExp d σS2 σΩ2 (2 * (p / 2)) * s)) hmF (by positivity) fun x => ?_
    have H := integral_frobNorm_sq_rpow_sepChaos_le hd hS hΩ hne hk hk0 hE s x
      (q := p / 2) (by linarith)
    simp only [abs_of_nonneg (frobNorm_nonneg _), ← Real.rpow_natCast_mul (frobNorm_nonneg _),
      Nat.cast_ofNat, show 2 * (p / 2) = p by ring] at H ⊢
    exact H
  refine (hc.const_mul F).of_le hm.aestronglyMeasurable (.of_forall fun z => ?_)
  have hF : 0 ≤ F := (frobNorm_nonneg _).trans (hΦ z.2)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg hF (frobNorm_nonneg _))]
  exact (abs_apply_le_frobNorm _ _ _).trans ((frobNorm_mul_le _ _).trans
    (by
      rw [noise_frobNorm_transpose]
      exact mul_le_mul_of_nonneg_right (hΦ z.2) (frobNorm_nonneg _)))

/-- The probability-space and frozen spatial moments required by the one-step
conditional Gaussian estimate. -/
theorem noiseEuler_entry_integrability
    (hd : 2 ≤ d) (hS : 0 ≤ σS2) (hΩ : 0 ≤ σΩ2) (hne : (σS2, σΩ2) ≠ (0, 0))
    (hk : SatisfiesK1 k₀) (hk0 : k₀ 0 = 1) (hE : IsJointVersion hX β E)
    (hm : ∀ t, Measurable (Function.uncurry (Y t)))
    (he : ∀ t x, (fun ω => Y t ω x) =ᵐ[P] fun ω => X t ω x)
    {Φ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hΦm : Measurable Φ)
    {F : ℝ} (hΦ : ∀ x, frobNorm (Φ x) ≤ F) {s t : ℝ≥0} (hst : s ≤ t)
    (i j : Fin d) {p : ℝ} (hp : 2 ≤ p) :
    let a (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := (Φ x * (E s ω x)ᵀ) i j
    let W (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := (Y t ω x - Y s ω x) i j
    MemLp (fun z : Ω × EuclideanSpace ℝ (Fin d) => a z.1 z.2 * W z.1 z.2)
      (ENNReal.ofReal p) (P.prod μ) ∧
    (∀ᵐ ω ∂P, Integrable (fun x => a ω x ^ 2) μ) ∧
    ∀ᵐ ω ∂P, MemLp (fun z : Ω × EuclideanSpace ℝ (Fin d) => a ω z.2 * W z.1 z.2)
      2 (P.prod μ) := by
  let a (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := (Φ x * (E s ω x)ᵀ) i j
  let W (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := (Y t ω x - Y s ω x) i j
  have ha := noise_coeff_memLp_prod (μ := μ) hd hS hΩ hne hk hk0 hE hΦm hΦ s i j
    (p := 2 * p) (by linarith)
  have hw := noise_inc_memLp_prod (hX := hX) (μ := μ) hk0 hm he hst i j
    (p := 2 * p) (by positivity)
  have htr : (2 * p).HolderTriple (2 * p) p :=
    ⟨by field_simp; norm_num, by positivity, by positivity⟩
  let := htr.ennrealOfReal
  refine ⟨ha.fun_mul hw, ?_, ?_⟩
  · have ha' : MemLp (Function.uncurry a) 2 (P.prod μ) :=
      ha.mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal (show 2 ≤ 2 * p by linarith))
    exact ha'.integrable_sq.prod_right_ae
  · have hA : ∀ᵐ ω ∂P, MemLp (a ω) 4 μ := by
      have ha4 : MemLp (Function.uncurry a) 4 (P.prod μ) :=
        ha.mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal (show 4 ≤ 2 * p by linarith))
      have hi := ha4.integrable_norm_rpow'
      norm_num [Real.norm_eq_abs] at hi
      filter_upwards [hi.prod_right_ae] with ω hω
      have hmω : Measurable (a ω) := by
        simp only [a, Matrix.mul_apply, transpose_apply]
        exact Finset.measurable_fun_sum _ fun k _ => (hΦm.eval_matrix (i := i) (j := k)).mul
          (((hE.1 s).comp measurable_prodMk_left).eval_matrix (i := j) (j := k))
      exact (integrable_norm_rpow_iff hmω.aestronglyMeasurable (by norm_num) (by norm_num)).1 (by
        simpa [Real.norm_eq_abs] using hω)
    filter_upwards [hA] with ω hω
    have hw4 : MemLp (Function.uncurry W) 4 (P.prod μ) :=
      hw.mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal (show 4 ≤ 2 * p by linarith))
    have H : (4 : ℝ).HolderTriple 4 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    let : ENNReal.HolderTriple 4 4 2 := by simpa using H.ennrealOfReal
    exact (hω.comp_snd P).fun_mul hw4

end MatrixChaos.Noise
