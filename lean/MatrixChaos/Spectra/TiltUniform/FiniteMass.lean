module

public import MatrixChaos.Spectra.TiltUniform.ComplexWeight
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Joint measurability and holomorphy of the finite-depth spatial masses in `12-spectra.tex:157`. -/

public section

open MeasureTheory Set Metric Function

namespace MatrixChaos.Spectra

/-- Finite-depth weights have a jointly measurable spatial integral. -/
theorem measurable_complexTiltMass {d : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure S} [SigmaFinite μ]
    {L : Ω → S → Fin d → ℝ} (hL : Measurable (uncurry L)) (k t : ℝ) :
    Measurable (fun p : Ω × (Fin d → ℂ) =>
      ∫ x, complexTiltWeight k t (L p.1 x) p.2 ∂μ) := by
  have hm : Measurable (fun p : (Ω × (Fin d → ℂ)) × S =>
      complexTiltWeight k t (L p.1.1 p.2) p.1.2) := by
    have h : Measurable (fun p : (Ω × (Fin d → ℂ)) × S => L p.1.1 p.2) :=
      hL.comp ((measurable_fst.fst).prodMk measurable_snd)
    unfold complexTiltWeight
    fun_prop
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

private theorem tilt_paired_norm_bound {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] {f : E → F} (hf : Continuous f) (R : ℝ) :
    ∃ C : ℝ, ∀ x ∈ closedBall (0 : E) R, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E) R).image hf).isBounded.subset_closedBall (0 : F)
  refine ⟨C, fun x hx => ?_⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hC (mem_image_of_mem f hx)

/-- For an essentially bounded log vector on a finite spatial measure, the finite-depth spatial
mass is entire, and its defining integrals exist at every parameter. -/
theorem differentiable_complexTiltMass_of_bounded {d : ℕ} {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] {L : S → Fin d → ℝ} (hL : Measurable L)
    {R : ℝ} (hR : ∀ᵐ x ∂μ, ‖L x‖ ≤ R) (k t : ℝ) :
    (∀ ζ, Integrable (fun x => complexTiltWeight k t (L x) ζ) μ) ∧
      Differentiable ℂ (fun ζ => ∫ x, complexTiltWeight k t (L x) ζ ∂μ) := by
  let V := Fin d → ℂ
  let e (x : S) : V := fun i => (L x i : ℂ)
  have he : Measurable e := measurable_pi_iff.mpr fun i => Complex.measurable_ofReal.comp hL.eval
  have heR : ∀ᵐ x ∂μ, ‖e x‖ ≤ max R 0 := by
    filter_upwards [hR] with x hx
    apply (pi_norm_le_iff_of_nonneg (le_max_right R 0)).2
    exact fun i => by
      change ‖(L x i : ℂ)‖ ≤ max R 0
      rw [Complex.norm_real]
      exact (norm_le_pi_norm (L x) i).trans (hx.trans (le_max_left R 0))
  let H (p : V × V) : ℂ :=
    Complex.exp ((∑ i, p.1 i * p.2 i) - (k : ℂ) / 2 * (∑ i, p.1 i ^ 2) * (t : ℂ))
  have hH : ContDiff ℂ 1 H := by dsimp only [H]; fun_prop
  let D (p : V × V) : V →L[ℂ] ℂ :=
    (fderiv ℂ H p).comp (ContinuousLinearMap.inl ℂ V V)
  have hD : Continuous D := (hH.continuous_fderiv (by norm_num)).clm_comp_const _
  have hdiff (ζ : V) (x : S) :
      HasFDerivAt (fun z => H (z,e x)) (D (ζ,e x)) ζ := by
    have h₁ : HasFDerivAt (fun z : V => (z,e x)) (ContinuousLinearMap.inl ℂ V V) ζ :=
      (hasFDerivAt_id ζ).prodMk (hasFDerivAt_const (e x) ζ)
    exact (hH.differentiable (by norm_num) _).hasFDerivAt.comp ζ h₁
  have hm (ζ : V) : Measurable (fun x => H (ζ,e x)) :=
    hH.continuous.measurable.comp (measurable_const.prodMk he)
  have hDR (ζ : V) (x : S) (hx : ‖e x‖ ≤ max R 0) (z : V)
      (hz : z ∈ ball ζ 1) : (z,e x) ∈ closedBall 0 (max (‖ζ‖ + 1) (max R 0)) := by
    have hz' : ‖z - ζ‖ < 1 := (dist_eq_norm z ζ) ▸ (mem_ball.mp hz)
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨?_, hx.trans (le_max_right _ _)⟩
    exact (show ‖z‖ ≤ ‖ζ‖ + 1 by
      have hh : ‖z‖ ≤ ‖z - ζ‖ + ‖ζ‖ := by
        simpa only [sub_add_cancel] using norm_add_le (z - ζ) ζ
      linarith only [hh, hz']).trans (le_max_left _ _)
  have hInt (ζ : V) : Integrable (fun x => H (ζ,e x)) μ := by
    obtain ⟨C, hC⟩ := tilt_paired_norm_bound hH.continuous (max (‖ζ‖ + 1) (max R 0))
    refine Integrable.of_bound (hm ζ).aestronglyMeasurable C ?_
    exact heR.mono fun x hx => hC _ (hDR ζ x hx ζ (mem_ball_self one_pos))
  refine ⟨hInt, fun ζ => ?_⟩
  obtain ⟨C, hC⟩ := tilt_paired_norm_bound hD (max (‖ζ‖ + 1) (max R 0))
  exact (hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds ζ one_pos)
    (.of_forall fun z => (hm z).aestronglyMeasurable) (hInt ζ)
    (hD.measurable.comp (measurable_const.prodMk he)).aestronglyMeasurable
    (heR.mono fun x hx z hz => hC _ (hDR ζ x hx z hz)) (integrable_const C)
    (.of_forall fun x z _ => hdiff z x)).differentiableAt

end MatrixChaos.Spectra
