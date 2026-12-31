module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # `L²` of the product of the exponential time law and a probability space

The time law is `expMeasure 1`, with density `e^{-r}` on `r ≥ 0`. A function supported in times
`[lo, hi)` whose slices have `L²`-norm at most `M` has squared norm at most `M (hi - lo)`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace

namespace MatrixChaos.NvNoise

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

theorem integral_expMeasure_eq (g : ℝ → ℝ) :
    ∫ r, g r ∂expMeasure 1 = ∫ r in Ici 0, Real.exp (-r) * g r := by
  change ∫ r, g r ∂volume.withDensity (fun x => ENNReal.ofReal (exponentialPDFReal 1 x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (measurable_exponentialPDFReal 1).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun r => ?_)
  by_cases hr : 0 ≤ r
  · simp [indicator, hr, exponentialPDFReal, gammaPDFReal, (Real.exp_pos _).le]
  · simp [indicator, hr, exponentialPDFReal, gammaPDFReal]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem integral_sq_toLp {S : Type*} [MeasurableSpace S] {μ : Measure S} {f : S → ℝ}
    (hf : MemLp f 2 μ) : ∫ s, f s ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun s he => by
    simp only [he, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

theorem memLp_two_prod {F : ℝ × Ω → ℝ} (hF : Measurable F)
    (hsec : ∀ r, Integrable (fun ω => F (r, ω) ^ 2) P) {M : ℝ}
    (hb : ∀ r, ∫ ω, F (r, ω) ^ 2 ∂P ≤ M) : MemLp F 2 ((expMeasure 1).prod P) := by
  refine (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2 ?_
  refine (integrable_prod_iff (hF.pow_const 2).aestronglyMeasurable).2 ⟨ae_of_all _ hsec, ?_⟩
  refine Integrable.of_bound (C := |M|) ?_ (ae_of_all _ fun r => ?_)
  · exact ((hF.pow_const 2).norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  · simp only [norm_pow, Real.norm_eq_abs, sq_abs, Real.norm_of_nonneg
      (integral_nonneg fun _ => sq_nonneg _)]
    exact (hb r).trans (le_abs_self M)

theorem norm_toLp_sq_le_prod {F : ℝ × Ω → ℝ} (hFm : Measurable F)
    (hF : MemLp F 2 ((expMeasure 1).prod P))
    {lo hi M : ℝ} (hlh : lo ≤ hi) (hM : 0 ≤ M) (hsupp : ∀ r ω, r ∉ Ico lo hi → F (r, ω) = 0)
    (hb : ∀ r, ∫ ω, F (r, ω) ^ 2 ∂P ≤ M) : ‖hF.toLp F‖ ^ 2 ≤ M * (hi - lo) := by
  rw [← integral_sq_toLp hF, integral_prod _ hF.integrable_sq, integral_expMeasure_eq]
  have hmeas : StronglyMeasurable fun r => ∫ ω, F (r, ω) ^ 2 ∂P :=
    (hFm.pow_const 2).stronglyMeasurable.integral_prod_right'
  let I : ℝ → ℝ := (Ico lo hi).indicator fun _ => M
  have hg0 (r : ℝ) : 0 ≤ ∫ ω, F (r, ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hle (r : ℝ) (hr : 0 ≤ r) : Real.exp (-r) * ∫ ω, F (r, ω) ^ 2 ∂P ≤ I r := by
    by_cases h : r ∈ Ico lo hi
    · simp only [I, indicator_of_mem h]
      calc _ ≤ 1 * ∫ ω, F (r, ω) ^ 2 ∂P := by
            gcongr
            exact Real.exp_le_one_iff.2 (by linarith)
        _ ≤ M := by simpa using hb r
    · simp only [I, indicator_of_notMem h]
      simp [hsupp r _ h]
  have hI : Integrable I := (integrable_indicator_iff measurableSet_Ico).2
    (integrableOn_const (by simp))
  have hL : IntegrableOn (fun r => Real.exp (-r) * ∫ ω, F (r, ω) ^ 2 ∂P) (Ici 0) := by
    refine Integrable.mono' hI.integrableOn
      ((Real.measurable_exp.comp measurable_neg).stronglyMeasurable.mul hmeas).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ici).2 (ae_of_all _ fun r hr => ?_))
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hg0 r))]
    exact hle r hr
  calc _ ≤ ∫ r in Ici 0, I r := setIntegral_mono_on hL hI.integrableOn measurableSet_Ici hle
    _ ≤ ∫ r, I r := setIntegral_le_integral hI (ae_of_all _ fun r => by
        simp only [I, Pi.zero_apply]; exact indicator_nonneg (fun _ _ => hM) r)
    _ = M * (hi - lo) := by
        simp only [I, integral_indicator_const _ measurableSet_Ico, smul_eq_mul]
        rw [Real.volume_real_Ico_of_le hlh]; ring

theorem inner_toLp_prod {F G : ℝ × Ω → ℝ} (hF : MemLp F 2 ((expMeasure 1).prod P))
    (hG : MemLp G 2 ((expMeasure 1).prod P)) :
    ⟪hF.toLp F, hG.toLp G⟫_ℝ = ∫ r in Ici 0, Real.exp (-r) * ∫ ω, F (r, ω) * G (r, ω) ∂P := by
  rw [L2.inner_def, ← integral_expMeasure_eq (fun r => ∫ ω, F (r, ω) * G (r, ω) ∂P),
    ← integral_prod (fun z => F z * G z) (hF.integrable_mul hG)]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp, hG.coeFn_toLp] with z hx hy
  rw [hx, hy, real_inner_comm]
  rfl

end MatrixChaos.NvNoise
