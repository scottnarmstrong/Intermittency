module

public import QuenchedIntermittency.Flat.Analytic.Step1.Defect
public import QuenchedIntermittency.Flat.Analytic.Step1.Geometry
import IntermittentField.Second.Frac.Energy
import AnomalousScaling.Prelim.Compare.FaceGeometry
import Mathlib.Probability.Moments.Variance

/-! # The `L²` bound of `u_g` (`07-flat.tex`, Step 1)

`σ ‖u_g‖_{L²(D)} ≤ σ ‖u_g - v_g‖_{L^∞(D)} + σ ‖v_g‖_{L²(D)}`, and `v_g = σ⁻¹ 𝓡 g` has the energy bound of
*The intermittent field* (`sodir_h1_bound`). -/

public noncomputable section

open MeasureTheory Homogenization AnomalousScaling IntermittentField DivergenceFormProcess.Form
open scoped ENNReal

namespace QuenchedIntermittency.Flat

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem qiflatS1_osc_le (u : Vec d → ℝ) (hu : MemLp u 2 (volume.restrict (cube (0 : Vec d) 0))) :
    SpontaneousStochasticity.Classical.normalizedCubeOscillation (cube (0 : Vec d) 0) u ≤
    Algsuperdiff.Section4.Support.normalizedL2On (cube (0 : Vec d) 0) u := by
  have : IsProbabilityMeasure (volume.restrict (cube (0 : Vec d) 0)) :=
    ⟨by simp [IntermittentField.sofrac_volume_cube]⟩
  unfold SpontaneousStochasticity.Classical.normalizedCubeOscillation
    Algsuperdiff.Section4.Support.normalizedL2On volumeAverage
  simp only [IntermittentField.sofrac_volume_cube, ENNReal.toReal_one, inv_one, one_mul]
  refine Real.sqrt_le_sqrt ?_
  have h1 := ProbabilityTheory.variance_le_expectation_sq (μ := volume.restrict (cube (0 : Vec d) 0))
    hu.aestronglyMeasurable
  rw [ProbabilityTheory.variance_eq_integral hu.aestronglyMeasurable.aemeasurable] at h1
  simpa [Pi.pow_apply] using h1

theorem qiflatS1_sol_memLp (a : CoeffField d) (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a)
    (g : Fin d → qiLittleHolder d) :
    MemLp (qiflatS1_sol a ha g) 2 (volume.restrict (cube (0 : Vec d) 0)) := by
  have : qiflatS1_sol a ha g = ⇑(ZeroTraceSobolev.toL2 (solutionZeroTrace (cube 0 0)
      (cube_isDomain 0 0) a ha 0 (l2OnUnitCube (qiflatS1_field g)))) := by
    funext x; simp [qiflatS1_sol, TwoLevel.solutionFun, vecDot]
  rw [this]
  exact Lp.memLp _

/-- The `L²(D)` norm of `𝓡 g` (`a = Id`) is at most `P ‖g‖`, with `P` depending only on `d`. -/
theorem qiflatS1_exists_sodirR_bound :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ g : Fin d → qiLittleHolder d,
      ∫ x in cube (0 : Vec d) 0, sodirR (qiflatS1_field g) x ^ 2 ≤ (P * ‖g‖) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := sodir_h1_bound d
  refine ⟨Real.sqrt (C * d), Real.sqrt_nonneg _, fun g ↦ ?_⟩
  have h1 := hC _ (qiflatS1_memLp g)
  have h2 : 0 ≤ ∫ x in cube (0 : Vec d) 0, vecNormSq (shellResponseGrad (qiflatS1_field g) x) :=
    integral_nonneg fun x ↦ vecNormSq_nonneg _
  have hb : ∀ x, vecNormSq (qiflatS1_field g x) ≤ d * ‖g‖ ^ 2 := fun x ↦ by
    simp only [vecNormSq, vecDot]
    calc ∑ i, qiflatS1_field g x i * qiflatS1_field g x i ≤ ∑ _i : Fin d, ‖g‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            have := qiflatS1_abs_field_le g x i
            nlinarith [abs_mul_abs_self (qiflatS1_field g x i), abs_nonneg (qiflatS1_field g x i)]
      _ = _ := by simp
  have hint : Integrable (fun x ↦ vecNormSq (qiflatS1_field g x))
      (volume.restrict (cube (0 : Vec d) 0)) := by
    refine Integrable.of_bound (C := d * ‖g‖ ^ 2) ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · refine (Continuous.aestronglyMeasurable ?_)
      have := qiflatS1_continuous_field g
      simp only [vecNormSq, vecDot]
      fun_prop
    · rw [Real.norm_eq_abs, abs_of_nonneg (vecNormSq_nonneg _)]
      exact hb x
  have h3 : ∫ x in cube (0 : Vec d) 0, vecNormSq (qiflatS1_field g x) ≤ d * ‖g‖ ^ 2 := by
    calc _ ≤ ∫ _x in cube (0 : Vec d) 0, (d : ℝ) * ‖g‖ ^ 2 :=
          setIntegral_mono_on hint (integrable_const _)
            (compare_cube_domain (0 : Vec d) 0).1.isOpen.measurableSet fun x _ ↦ hb x
      _ = d * ‖g‖ ^ 2 := by
          rw [setIntegral_const, Measure.real, IntermittentField.sofrac_volume_cube]; simp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h3 hC0]

/-- `‖u_g‖_{L̲²(D)} ≤ σ⁻¹ (λ ([g] + δ) + P ‖g‖)` if `σ ‖u_h - v_h‖_{L^∞(D)} ≤ λ` on the unit ball of
the seminorm, for every `δ > 0`; `P` depends only on `d`. -/
theorem qiflatS1_exists_normalizedL2_sol_le :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ {S : Set (Fin d → qiLittleHolder d)}, qiflatS1_ball d ⊆ S →
      ∀ {s : ℝ} (hs : 0 < s) {a : CoeffField d}
        (ha : IsUniformlyElliptic (cube (0 : Vec d) 0) a) {lam : ℝ}, 0 ≤ lam →
        qiflatS1_E S s hs a ha ≤ ENNReal.ofReal lam → ∀ (g : Fin d → qiLittleHolder d) {δ : ℝ},
        0 < δ → Algsuperdiff.Section4.Support.normalizedL2On (cube (0 : Vec d) 0)
          (qiflatS1_sol a ha g) ≤ lam * (qiflatS1_semi g + δ) / s + s⁻¹ * P * ‖g‖ := by
  obtain ⟨P, hP0, hP⟩ := qiflatS1_exists_sodirR_bound (d := d)
  refine ⟨P, hP0, fun {S} hS s hs a ha lam hlam hE g δ hδ ↦ ?_⟩
  set μ := volume.restrict (cube (0 : Vec d) 0) with hμ
  have hu := qiflatS1_sol_memLp a ha g
  have hv := qiflatS1_sol_memLp (fun _ ↦ s • (1 : Mat d)) (const_isUniformlyElliptic hs _) g
  have hw : MemLp (fun x ↦ s⁻¹ * sodirR (qiflatS1_field g) x) 2 μ :=
    hv.ae_eq (qiflatS1_lap_ae s hs g)
  have hB : 0 ≤ lam * (qiflatS1_semi g + δ) / s := by
    have := qiflatS1_semi_nonneg g; positivity
  have hW : 0 ≤ s⁻¹ * P * ‖g‖ := by positivity
  -- the defect
  have he := qiflatS1_defect_le hS hs ha hlam hE g hδ
  have hae : ∀ᵐ x ∂μ, ‖qiflatS1_sol a ha g x - qiflatS1_lap s hs g x‖ ≤
      lam * (qiflatS1_semi g + δ) / s := by
    have h1 := enorm_ae_le_eLpNormEssSup (fun x ↦ qiflatS1_sol a ha g x - qiflatS1_lap s hs g x) μ
    rw [← eLpNorm_exponent_top] at h1
    filter_upwards [h1] with x hx
    rw [← ofReal_norm] at hx
    exact (ENNReal.ofReal_le_ofReal_iff hB).1 (hx.trans he)
    exact hu.aestronglyMeasurable.sub hv.aestronglyMeasurable
  have hee : eLpNorm (fun x ↦ qiflatS1_sol a ha g x - qiflatS1_lap s hs g x) 2 μ ≤
      ENNReal.ofReal (lam * (qiflatS1_semi g + δ) / s) := by
    refine (eLpNorm_le_of_ae_bound (hu.aestronglyMeasurable.sub hv.aestronglyMeasurable) hae).trans ?_
    simp [IntermittentField.sofrac_volume_cube]
  -- the Laplace part
  have hww : eLpNorm (fun x ↦ s⁻¹ * sodirR (qiflatS1_field g) x) 2 μ ≤
      ENNReal.ofReal (s⁻¹ * P * ‖g‖) := by
    rw [← ENNReal.ofReal_toReal hw.eLpNorm_ne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq := toReal_eLpNorm_two_sq_eq_integral_sq hw
    have hint : ∫ x in cube (0 : Vec d) 0, (s⁻¹ * sodirR (qiflatS1_field g) x) ^ 2 =
        s⁻¹ ^ 2 * ∫ x in cube (0 : Vec d) 0, sodirR (qiflatS1_field g) x ^ 2 := by
      rw [← integral_const_mul]; simp only [mul_pow]
    refine abs_le_of_sq_le_sq' ?_ hW |>.2
    rw [hsq, hint]
    calc _ ≤ s⁻¹ ^ 2 * (P * ‖g‖) ^ 2 := by gcongr; exact hP g
      _ = _ := by ring
  have hu2 : eLpNorm (qiflatS1_sol a ha g) 2 μ ≤ ENNReal.ofReal (lam * (qiflatS1_semi g + δ) / s) +
      ENNReal.ofReal (s⁻¹ * P * ‖g‖) := by
    have hsplit : qiflatS1_sol a ha g =ᵐ[μ] ((fun x ↦ qiflatS1_sol a ha g x -
        qiflatS1_lap s hs g x) + fun x ↦ s⁻¹ * sodirR (qiflatS1_field g) x) := by
      filter_upwards [qiflatS1_lap_ae s hs g] with x hx
      simp only [Pi.add_apply, hx]; ring
    rw [eLpNorm_congr_ae hsplit]
    exact (eLpNorm_add_le one_le_two).trans (add_le_add hee hww)
  have hnorm := Algsuperdiff.Section4.Support.normalizedL2On_eq_toReal_eLpNorm_div hu
  rw [IntermittentField.sofrac_volume_cube] at hnorm
  simp only [ENNReal.toReal_one, Real.sqrt_one, div_one] at hnorm
  rw [hnorm]
  have := (ENNReal.toReal_le_toReal hu.eLpNorm_ne_top (by simp)).2 hu2
  rwa [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_ofReal hB,
    ENNReal.toReal_ofReal hW] at this

end QuenchedIntermittency.Flat
