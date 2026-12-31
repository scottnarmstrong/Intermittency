module

public import SpontaneousStochasticity.Riesz.WindowPairingLimit
public import SpontaneousStochasticity.Riesz.WindowLpNorm
import SpontaneousStochasticity.Riesz.WindowPairing

/-! # Transfer of the Euclidean bound to bounded stationary tests -/

public section

namespace SpontaneousStochasticity.Riesz

open MeasureTheory EuclideanProjection Homogenization Filter
open scoped ENNReal

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private theorem real_eLpNorm_le_mul {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {f g : X → E} {p C : ℝ≥0∞}
    (h : eLpNorm f p μ ≤ C * eLpNorm g p μ) (hC : C ≠ ∞) (hg : MemLp g p μ) :
    lpNorm f p μ ≤ C.toReal * lpNorm g p μ := by
  change (eLpNorm f p μ).toReal ≤ C.toReal * (eLpNorm g p μ).toReal
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC hg.eLpNorm_ne_top) h

private theorem abs_inner_spatialLp_le (F G : SpatialVectorL2 d) {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (hF : MemLp (⇑F) (ENNReal.ofReal p) volume) (hG : MemLp (⇑G) (ENNReal.ofReal q) volume) :
    |inner ℝ F G| ≤ lpNorm (⇑F) (ENNReal.ofReal p) volume * lpNorm (⇑G) (ENNReal.ofReal q) volume := by
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    ⟨by simpa only [inv_one] using hpq.inv_add_inv_ennreal⟩
  rw [L2.inner_def]
  calc
    _ ≤ ∫ x, ‖inner ℝ (F x) (G x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖F x‖ * ‖G x‖ :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (hF.norm.integrable_mul hG.norm) (ae_of_all _ fun _ => norm_inner_le_norm _ _)
    _ ≤ _ := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos)
        ENNReal.ofReal_ne_top hF.aestronglyMeasurable,
        lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos)
          ENNReal.ofReal_ne_top hG.aestronglyMeasurable,
        ENNReal.toReal_ofReal hpq.nonneg, ENNReal.toReal_ofReal hpq.symm.nonneg, ← one_div, ← one_div]
      exact integral_mul_norm_le_Lp_mul_Lq hpq hF hG

private theorem abs_rieszNormalizedBoxPairing_le
    (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P)
    (R : ℝ) (hR : R ≠ 0) (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1)
    {p q : ℝ} (hpq : p.HolderConjugate q) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hEucl : ∀ F : SpatialVectorL2 d, MemLp (⇑F) (ENNReal.ofReal p) volume →
      MemLp (⇑(euclideanGradientProjection d F)) (ENNReal.ofReal p) volume ∧
        eLpNorm (⇑(euclideanGradientProjection d F)) (ENNReal.ofReal p) volume ≤
          C * eLpNorm (⇑F) (ENNReal.ofReal p) volume)
    (F G : Lp (HilbertVec d) 2 P.toMeasure)
    {f g : ShellSequence d → HilbertVec d} (hf : Measurable f) (hg : Measurable g)
    (hF : (⇑F) =ᵐ[P.toMeasure] f) (hG : (⇑G) =ᵐ[P.toMeasure] g)
    {A B : ℝ} (hA : ∀ ω, ‖f ω‖ ≤ A) (hB : ∀ ω, ‖g ω‖ ≤ B) :
    |rieszNormalizedBoxPairing hP R hR n hn F G| ≤
      C.toReal * lpNorm f (ENNReal.ofReal p) P.toMeasure * lpNorm g (ENNReal.ofReal q) P.toMeasure := by
  let s := rieszAnisotropicBox R hR n hn
  let hs := measurableSet_rieszAnisotropicBox R hR n hn
  let ht := volume_rieszAnisotropicBox_ne_top R hR n hn
  let V := (volume s).toReal
  have hV : 0 < V := ENNReal.toReal_pos (volume_rieszAnisotropicBox_pos R hR n hn).ne' ht
  let F₀ := rieszWindowedSampleL2 hs ht hf hA
  let G₀ := rieszWindowedSampleL2 hs ht hg hB
  let f₀ (ω : ShellSequence d) := lpNorm (rieszWindowedSample s f ω) (ENNReal.ofReal p) volume
  let g₀ (ω : ShellSequence d) := lpNorm (rieszWindowedSample s g ω) (ENNReal.ofReal q) volume
  have hnorm (ω : ShellSequence d) :
      ‖inner ℝ (G₀ ω) (euclideanGradientProjection d (F₀ ω))‖ ≤ C.toReal * (f₀ ω * g₀ ω) := by
    have hF' := ae_rieszWindowedSampleL2 hs ht hf hA ω
    have hG' := ae_rieszWindowedSampleL2 hs ht hg hB ω
    have hF₀ := (memLp_congr_ae hF').mpr (memLp_rieszWindowedSample hs ht hf hA ω (ENNReal.ofReal p))
    have hG₀ := (memLp_congr_ae hG').mpr (memLp_rieszWindowedSample hs ht hg hB ω (ENNReal.ofReal q))
    obtain ⟨hq, hqb⟩ := hEucl (F₀ ω) hF₀
    rw [real_inner_comm (euclideanGradientProjection d (F₀ ω)) (G₀ ω)]
    change |inner ℝ (euclideanGradientProjection d (F₀ ω)) (G₀ ω)| ≤ _
    have hGnorm : lpNorm (⇑(G₀ ω)) (ENNReal.ofReal q) volume = g₀ ω :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae hG')
    have hFnorm : lpNorm (⇑(F₀ ω)) (ENNReal.ofReal p) volume = f₀ ω :=
      congrArg ENNReal.toReal (eLpNorm_congr_ae hF')
    refine (abs_inner_spatialLp_le _ _ hpq hq hG₀).trans ?_
    rw [hGnorm, ← mul_assoc, ← hFnorm]
    exact mul_le_mul_of_nonneg_right (real_eLpNorm_le_mul hqb hC hF₀) lpNorm_nonneg
  have hf₀ : MemLp f₀ (ENNReal.ofReal p) P.toMeasure := memLp_windowedSampleLpNorm hs ht hf hA hpq.pos
  have hg₀ : MemLp g₀ (ENNReal.ofReal q) P.toMeasure := memLp_windowedSampleLpNorm hs ht hg hB hpq.symm.pos
  have : ENNReal.HolderConjugate (ENNReal.ofReal p) (ENNReal.ofReal q) :=
    ⟨by simpa only [inv_one] using hpq.inv_add_inv_ennreal⟩
  have hI : Integrable (fun ω => C.toReal * (f₀ ω * g₀ ω)) P.toMeasure :=
    (hf₀.integrable_mul hg₀).const_mul C.toReal
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun _ => show 0 ≤ f₀ _ from lpNorm_nonneg)
    (ae_of_all _ fun _ => show 0 ≤ g₀ _ from lpNorm_nonneg) hf₀ hg₀
  rw [integral_windowedSampleLpNorm_pow hP hs ht hf hA hpq.pos,
    integral_windowedSampleLpNorm_pow hP hs ht hg hB hpq.symm.pos] at hH
  have hFn : lpNorm f (ENNReal.ofReal p) P.toMeasure =
      (∫ ω, ‖f ω‖ ^ p ∂P.toMeasure) ^ (1 / p) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpq.pos)
      ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hpq.nonneg, one_div]
  have hGn : lpNorm g (ENNReal.ofReal q) P.toMeasure =
      (∫ ω, ‖g ω‖ ^ q ∂P.toMeasure) ^ (1 / q) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_ne_zero_iff.mpr hpq.symm.pos)
      ENNReal.ofReal_ne_top hg.aestronglyMeasurable, ENNReal.toReal_ofReal hpq.symm.nonneg, one_div]
  have hH' : (∫ ω, f₀ ω * g₀ ω ∂P.toMeasure) ≤
      V * (lpNorm f (ENNReal.ofReal p) P.toMeasure * lpNorm g (ENNReal.ofReal q) P.toMeasure) := by
    change _ ≤ (V * (∫ ω, ‖f ω‖ ^ p ∂P.toMeasure)) ^ (1 / p) *
      (V * (∫ ω, ‖g ω‖ ^ q ∂P.toMeasure)) ^ (1 / q) at hH
    rw [Real.mul_rpow hV.le (integral_nonneg fun _ => by positivity),
      Real.mul_rpow hV.le (integral_nonneg fun _ => by positivity), ← hFn, ← hGn,
      mul_mul_mul_comm, ← Real.rpow_add hV, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one] at hH
    exact hH
  rw [rieszNormalizedBoxPairing, rieszBoxPairing_eq_integral_samples hd hP R hR n hn F G hf hg hF hG hA hB,
    abs_div, abs_of_nonneg hV.le, div_le_iff₀ hV]
  change |∫ ω, inner ℝ (G₀ ω) (euclideanGradientProjection d (F₀ ω)) ∂P.toMeasure| ≤ _
  calc
    _ ≤ ∫ ω, ‖inner ℝ (G₀ ω) (euclideanGradientProjection d (F₀ ω))‖ ∂P.toMeasure :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ω, C.toReal * (f₀ ω * g₀ ω) ∂P.toMeasure :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hI (ae_of_all _ hnorm)
    _ ≤ C.toReal * (V * (lpNorm f (ENNReal.ofReal p) P.toMeasure *
        lpNorm g (ENNReal.ofReal q) P.toMeasure)) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hH' ENNReal.toReal_nonneg
    _ = _ := by ring

/-- Transference tested against bounded real observables. The estimate
retains the constant of the whole-space Euclidean projection. -/
theorem abs_inner_rieszStationaryMultiplier_le_of_euclidean_bound
    (hd : 2 ≤ d) (hP : ShellLaw d gamma cstar P)
    {p q : ℝ} (hpq : p.HolderConjugate q) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (hEucl : ∀ F : SpatialVectorL2 d, MemLp (⇑F) (ENNReal.ofReal p) volume →
      MemLp (⇑(euclideanGradientProjection d F)) (ENNReal.ofReal p) volume ∧
        eLpNorm (⇑(euclideanGradientProjection d F)) (ENNReal.ofReal p) volume ≤
          C * eLpNorm (⇑F) (ENNReal.ofReal p) volume)
    (F G : Lp (HilbertVec d) 2 P.toMeasure)
    {f g : ShellSequence d → HilbertVec d} (hf : Measurable f) (hg : Measurable g)
    (hF : (⇑F) =ᵐ[P.toMeasure] f) (hG : (⇑G) =ᵐ[P.toMeasure] g)
    {A B : ℝ} (hA : ∀ ω, ‖f ω‖ ≤ A) (hB : ∀ ω, ‖g ω‖ ≤ B) :
    |inner ℝ G (rieszStationaryMultiplier hP F)| ≤
      C.toReal * lpNorm f (ENNReal.ofReal p) P.toMeasure * lpNorm g (ENNReal.ofReal q) P.toMeasure := by
  obtain ⟨n, hn, hlim⟩ := exists_tendsto_rieszNormalizedBoxPairing hd hP F G
  exact le_of_tendsto' hlim.abs (fun k => abs_rieszNormalizedBoxPairing_le hd hP (k + 1 : ℝ)
    (by positivity) n hn hpq C hC hEucl F G hf hg hF hG hA hB)

end SpontaneousStochasticity.Riesz
