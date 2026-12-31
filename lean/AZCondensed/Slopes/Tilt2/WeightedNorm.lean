module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import AZCondensed.TwoLevel.StartupA.Summation

/-! # Weighted norms and products of independent factors. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AZCondensed.Slopes

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Express the norm under a density as the weighted moment for the original
measure. -/
theorem tilt_weighted_eLpNorm_eq {Z f : Ω → ℝ} (hZ : AEMeasurable Z μ)
    (hf : AEStronglyMeasurable f μ) (hf₀ : ∀ ω, 0 ≤ f ω) {q : ℝ} (hq : 0 < q) :
    let ν := μ.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))
    eLpNorm f (ENNReal.ofReal q) ν =
      (∫⁻ ω, ENNReal.ofReal (Z ω) * (ENNReal.ofReal (f ω)) ^ q ∂μ) ^ (1 / q) := by
  intro ν
  have hf' : AEStronglyMeasurable f ν := hf.mono_ac (withDensity_absolutelyContinuous _ _)
  rw [Startup.startup_eLpNorm_eq_moment hq hf' hf₀,
    lintegral_withDensity_eq_lintegral_mul₀' hZ.ennreal_ofReal (hf'.aemeasurable.ennreal_ofReal.pow_const _)]
  rfl

/-- An independent nonnegative factor has the same norm under a mean-one
density. -/
theorem tilt_eLpNorm_eq_of_indep_density {Z f : Ω → ℝ} (hZ : AEMeasurable Z μ)
    (hf : AEStronglyMeasurable f μ) (hf₀ : ∀ ω, 0 ≤ f ω) (hind : IndepFun f Z μ)
    (hmean : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ) = 1) {q : ℝ} (hq : 0 < q) :
    eLpNorm f (ENNReal.ofReal q) (μ.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))) =
      eLpNorm f (ENNReal.ofReal q) μ := by
  rw [tilt_weighted_eLpNorm_eq hZ hf hf₀ hq, Startup.startup_eLpNorm_eq_moment hq hf hf₀,
    lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hZ.ennreal_ofReal
      (hf.aemeasurable.ennreal_ofReal.pow_const _)
      (hind.symm.comp ENNReal.measurable_ofReal (ENNReal.measurable_ofReal.pow_const _)), hmean, one_mul]

/-- The nonnegative product has the product of the norms when its factors are
independent. -/
theorem tilt_eLpNorm_mul_of_indep {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf₀ : ∀ ω, 0 ≤ f ω) (hg₀ : ∀ ω, 0 ≤ g ω) (hind : IndepFun f g μ)
    {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun ω ↦ f ω * g ω) (ENNReal.ofReal q) μ =
      eLpNorm f (ENNReal.ofReal q) μ * eLpNorm g (ENNReal.ofReal q) μ := by
  change eLpNorm (f * g) (ENNReal.ofReal q) μ = _
  rw [Startup.startup_eLpNorm_eq_moment hq (hf.mul hg) (fun ω ↦ mul_nonneg (hf₀ ω) (hg₀ ω)),
    Startup.startup_eLpNorm_eq_moment hq hf hf₀, Startup.startup_eLpNorm_eq_moment hq hg hg₀,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  congr 1
  simp only [Pi.mul_apply]
  simp_rw [ENNReal.ofReal_mul (hf₀ _), ENNReal.mul_rpow_of_nonneg _ _ hq.le]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hf.aemeasurable.ennreal_ofReal.pow_const _) (hg.aemeasurable.ennreal_ofReal.pow_const _)
    (hind.comp (ENNReal.measurable_ofReal.pow_const _) (ENNReal.measurable_ofReal.pow_const _))

/-- The normalized perturbation of a product envelope is bounded by the two
fresh norms and the weighted slope norm. -/
theorem tilt_weighted_product_envelope_le {Z f g σ : Ω → ℝ}
    (hZ : AEMeasurable Z μ) (hmean : (∫⁻ ω, ENNReal.ofReal (Z ω) ∂μ) = 1)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (hσ : AEStronglyMeasurable σ μ)
    (hf₀ : ∀ ω, 0 ≤ f ω) (hg₀ : ∀ ω, 0 ≤ g ω) (hσ₀ : ∀ ω, 0 ≤ σ ω)
    (hfg : IndepFun f g μ) (hZfg : IndepFun (fun ω ↦ (f ω, g ω)) Z μ)
    {q p γ K D : ℝ} (hq : 1 ≤ q) (hqp : q ≤ 4 * p) (hp : 2 ≤ p) (hγ : 0 < γ)
    (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hfq : eLpNorm f (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (K * Real.sqrt q / p))
    (hgq : eLpNorm g (ENNReal.ofReal q) μ ≤ ENNReal.ofReal (K * Real.sqrt q / p))
    (hσq : (∫⁻ ω, ENNReal.ofReal (1 + Z ω) * (ENNReal.ofReal (σ ω)) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal (D * Real.sqrt (q * γ))) :
    let ν := μ.withDensity (fun ω ↦ ENNReal.ofReal (Z ω))
    let A := fun ω ↦ (1 + f ω) * (1 + 2 * g ω) + 2 * σ ω / (p * Real.sqrt γ)
    AEMeasurable (fun ω ↦ A ω - 1) ν ∧
    (∫⁻ ω, ENNReal.ofReal (Z ω) * (ENNReal.ofReal |A ω - 1|) ^ q ∂μ) ^ (1 / q) ≤
      ENNReal.ofReal ((3 * K + 4 * K ^ 2 + 2 * D) * Real.sqrt q / p) := by
  intro ν A
  let G := fun ω ↦ f ω + 2 * g ω + 2 * (f ω * g ω)
  let t := Real.sqrt q / p
  let w := 2 / (p * Real.sqrt γ)
  let r := ENNReal.ofReal q
  have hq₀ : 0 < q := by linarith
  have hr : 1 ≤ r := by simpa only [r, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hq
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  have ht₂ : t ≤ 2 := by
    apply (div_le_iff₀ (by linarith : 0 < p)).2
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hq₀.le]
    nlinarith
  have hw : 0 ≤ w := by dsimp only [w]; positivity
  have hG : AEStronglyMeasurable G μ :=
    (hf.add (hg.const_mul 2)).add ((hf.mul hg).const_mul 2)
  have he : (fun ω ↦ A ω - 1) = G + w • σ := by
    funext ω
    simp only [A, G, w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hN (ω : Ω) : 0 ≤ (G + w • σ) ω := by
    simp only [G, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (add_nonneg (add_nonneg (hf₀ ω) (by have := hg₀ ω; positivity))
      (by have := hf₀ ω; have := hg₀ ω; positivity)) (mul_nonneg hw (hσ₀ ω))
  have hM : AEStronglyMeasurable (G + w • σ) μ := hG.add (hσ.const_smul w)
  rw [he]
  refine ⟨(hM.mono_ac (withDensity_absolutelyContinuous _ _)).aemeasurable, ?_⟩
  have habs (ω : Ω) : |(G + w • σ) ω| = (G + w • σ) ω := abs_of_nonneg (hN ω)
  have he' (ω : Ω) : A ω - 1 = (G + w • σ) ω := congrFun he ω
  simp only [he', habs]
  rw [← tilt_weighted_eLpNorm_eq hZ hM hN hq₀]
  have hGi : IndepFun G Z μ :=
    hZfg.comp (φ := fun a : ℝ × ℝ ↦ a.1 + 2 * a.2 + 2 * (a.1 * a.2)) (by fun_prop) measurable_id
  have hG₀ (ω : Ω) : 0 ≤ G ω := by dsimp only [G]; have := hf₀ ω; have := hg₀ ω; positivity
  have hσν : eLpNorm σ r ν ≤ ENNReal.ofReal (D * Real.sqrt (q * γ)) := by
    dsimp only [r]
    rw [tilt_weighted_eLpNorm_eq hZ hσ hσ₀ hq₀]
    refine (ENNReal.rpow_le_rpow (lintegral_mono fun ω ↦ ?_) (by positivity : 0 ≤ 1 / q)).trans hσq
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (show Z ω ≤ 1 + Z ω by linarith)) le_rfl
  have hGμ : eLpNorm G r μ ≤
      ENNReal.ofReal (K * t) + 2 * ENNReal.ofReal (K * t) + 2 * (ENNReal.ofReal (K * t)) ^ (2 : ℕ) := by
    change eLpNorm ((f + (2 : ℝ) • g) + (2 : ℝ) • (fun ω ↦ f ω * g ω)) r μ ≤ _
    refine (eLpNorm_add_le hr).trans (add_le_add (eLpNorm_add_le hr) le_rfl |>.trans ?_)
    rw [eLpNorm_const_smul, eLpNorm_const_smul, tilt_eLpNorm_mul_of_indep hf hg hf₀ hg₀ hfg hq₀]
    simp only [Real.enorm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, pow_two]
    have hft : eLpNorm f r μ ≤ ENNReal.ofReal (K * t) := by simpa only [t, r, mul_div_assoc] using hfq
    have hgt : eLpNorm g r μ ≤ ENNReal.ofReal (K * t) := by simpa only [t, r, mul_div_assoc] using hgq
    gcongr
  calc
    _ ≤ eLpNorm G r ν + eLpNorm (w • σ) r ν := eLpNorm_add_le hr
    _ ≤ _ := by
      rw [eLpNorm_const_smul, Real.enorm_of_nonneg hw,
        tilt_eLpNorm_eq_of_indep_density hZ hG hG₀ hGi hmean hq₀]
      have hweight : ENNReal.ofReal w * eLpNorm σ r ν ≤
          ENNReal.ofReal w * ENNReal.ofReal (D * Real.sqrt (q * γ)) := by gcongr
      refine (add_le_add hGμ hweight).trans ?_
      rw [pow_two, ← ENNReal.ofReal_mul (by positivity : 0 ≤ K * t),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ← ENNReal.ofReal_mul hw]
      repeat' rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hσe : w * (D * Real.sqrt (q * γ)) = 2 * D * t := by
        rw [Real.sqrt_mul hq₀.le]
        dsimp only [w, t]
        field_simp
      rw [hσe, mul_div_assoc]
      nlinarith only [mul_nonneg (sq_nonneg K) (mul_nonneg ht (sub_nonneg.2 ht₂))]

end AZCondensed.Slopes
