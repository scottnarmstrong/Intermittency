module

public import MatrixChaos.Common.FieldLaw.Field
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import MatrixChaos.Energy.Sub.SpatialIntegral
import MatrixChaos.Noise.Moments.GaussianIntegral

/-! Conditional moments of a spatial Gaussian increment with a predictable multiplier. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace MatrixChaos.Noise

private theorem integral_abs_rpow_of_centered_gaussian {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {J : Ω → ℝ}
    (hJ : HasGaussianLaw J P) (hmean : ∫ ω, J ω ∂P = 0) (p : ℝ) :
    (∫ ω, |J ω| ^ p ∂P) =
      (∫ a, |a| ^ p ∂gaussianReal 0 1) * (∫ ω, J ω ^ 2 ∂P) ^ (p / 2) := by
  let v : ℝ := ∫ ω, J ω ^ 2 ∂P
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  let a := Real.sqrt v
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = v := Real.sq_sqrt hv
  have hmap : P.map J = (gaussianReal 0 1).map (a * ·) := by
    rw [hJ.map_eq_gaussianReal, hmean, variance_of_integral_eq_zero hJ.aemeasurable hmean,
      gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq ((Real.coe_toNNReal v hv).trans ha2.symm)
  have hmeas : AEStronglyMeasurable (fun x : ℝ => |x| ^ p) (gaussianReal 0 1 |>.map (a * ·)) :=
    (by fun_prop : Measurable (fun x : ℝ => |x| ^ p)).aestronglyMeasurable
  have hI : (∫ ω, |J ω| ^ p ∂P) = ∫ x, |a * x| ^ p ∂gaussianReal 0 1 := by
    rw [← integral_map hJ.aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => |x| ^ p) (P.map J) by rwa [hmap]),
      hmap, integral_map (by fun_prop : Measurable (a * ·)).aemeasurable hmeas]
  rw [hI]
  change _ = _ * v ^ (p / 2)
  have hpow : a ^ p = v ^ (p / 2) := by
    rw [← ha2, ← Real.rpow_natCast_mul ha]
    congr 1
    push_cast
    ring
  simp_rw [abs_mul, abs_of_nonneg ha, Real.mul_rpow ha (abs_nonneg _), hpow]
  rw [integral_const_mul, mul_comm]

/-- Freezing the predictable multiplier of a spatial Gaussian field identifies all
three conditional moments needed for the discrete moment bound. -/
theorem condMoments_noiseSpatialIntegral {Ω S : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure S} [IsFiniteMeasure μ]
    {W : Ω → S → ℝ} (hW : Measurable (Function.uncurry W))
    (hG : IsGaussianProcess (fun x ω => W ω x) P)
    (hW0 : ∀ x, ∫ ω, W ω x ∂P = 0)
    {A : Ω → S → ℝ}
    {p : ℝ} (hp : 2 ≤ p)
    (hLp : MemLp (fun z : Ω × S => A z.1 z.2 * W z.1 z.2) (ENNReal.ofReal p) (P.prod μ))
    (hfreeze : ∀ᵐ ω ∂P, MemLp (fun z : Ω × S => A ω z.2 * W z.1 z.2) 2 (P.prod μ))
    {𝓕 : MeasurableSpace Ω} (h𝓕 : 𝓕 ≤ mΩ)
    (hind : Indep (MeasurableSpace.comap W inferInstance) 𝓕 P)
    (hA : Measurable[𝓕.prod inferInstance] (Function.uncurry A)) :
    let ξ (ω : Ω) := ∫ x, A ω x * W ω x ∂μ
    let V (ω : Ω) := ∫ ω', (∫ x, A ω x * W ω' x ∂μ) ^ 2 ∂P
    MemLp ξ (ENNReal.ofReal p) P ∧
      P[ξ | 𝓕] =ᵐ[P] 0 ∧ P[fun ω => ξ ω ^ 2 | 𝓕] =ᵐ[P] V ∧
      P[fun ω => |ξ ω| ^ p | 𝓕] =ᵐ[P]
        fun ω => (∫ a, |a| ^ p ∂gaussianReal 0 1) * V ω ^ (p / 2) := by
  let : MeasurableSpace Ω := mΩ
  let k (z : Ω × S × ℝ) := A z.1 z.2.1 * z.2.2
  have hk : Measurable[𝓕.prod (inferInstance : MeasurableSpace (S × ℝ))] k :=
    (hA.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (measurable_snd.comp measurable_snd)
  let ξ (ω : Ω) := ∫ x, A ω x * W ω x ∂μ
  have hA' : Measurable (Function.uncurry A) := hA.mono (sup_le_sup (MeasurableSpace.comap_mono h𝓕) le_rfl) le_rfl
  have hξ : MemLp ξ (ENNReal.ofReal p) P :=
    (Energy.memLp_spatialIntegral (one_le_two.trans hp) (hA'.mul hW) hLp).1
  have hξ2 : MemLp ξ 2 P := hξ.mono_exponent (by exact_mod_cast ENNReal.ofReal_le_ofReal hp)
  have hξp : Integrable (fun ω => |ξ ω| ^ p) P := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal (by linarith : 0 ≤ p)] using hξ.integrable_norm_rpow'
  have he (ω : Ω) (hω : MemLp (fun z : Ω × S => A ω z.2 * W z.1 z.2) 2 (P.prod μ)) :
      let J (ω' : Ω) := ∫ x, A ω x * W ω' x ∂μ
      (∫ ω', J ω' ∂P) = 0 ∧
        (∫ ω', |J ω'| ^ p ∂P) =
          (∫ a, |a| ^ p ∂gaussianReal 0 1) * (∫ ω', J ω' ^ 2 ∂P) ^ (p / 2) := by
    let J (ω' : Ω) := ∫ x, A ω x * W ω' x ∂μ
    have hmean : ∫ ω', J ω' ∂P = 0 := by
      change ∫ ω', (∫ x, A ω x * W ω' x ∂μ) ∂P = 0
      rw [integral_integral_swap (hω.integrable one_le_two)]
      simp only [integral_const_mul, hW0, mul_zero, integral_zero]
    have hAm : Measurable fun x => A ω x := hA'.comp measurable_prodMk_left
    have hgJ : HasGaussianLaw J P :=
      hasGaussianLaw_noiseSpatialIntegral (D := fun ω' x => A ω x * W ω' x)
        ((hAm.comp measurable_snd).mul hW) hω (by simpa only [smul_eq_mul] using hG.smul (A ω))
    exact ⟨hmean, integral_abs_rpow_of_centered_gaussian hgJ hmean p⟩
  have h1 (f : ℝ → ℝ) (hf : Measurable f) (hi : Integrable (fun ω => f (ξ ω)) P) :
      P[fun ω => f (ξ ω) | 𝓕] =ᵐ[P]
        fun ω => ∫ ω', f (∫ x, A ω x * W ω' x ∂μ) ∂P :=
    condExp_integral_field_indep_eq h𝓕 hW hind μ hk (hf.comp measurable_snd) hi
  refine ⟨hξ, ?_, h1 (fun a => a ^ 2) (by fun_prop) hξ2.integrable_sq, ?_⟩
  · exact (h1 id measurable_id (hξ2.integrable one_le_two)).trans
      (hfreeze.mono fun ω hω => (he ω hω).1)
  · exact (h1 (fun a => |a| ^ p) (by fun_prop) hξp).trans
      (hfreeze.mono fun ω hω => (he ω hω).2)

end MatrixChaos.Noise
