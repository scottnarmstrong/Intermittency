module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Iterated Cauchy bounds using the normalized circle measure in each coordinate
(`12-spectra.tex:157`). -/

public section

open MeasureTheory Set Metric Function Filter
open scoped ENNReal

namespace MatrixChaos.Spectra

private noncomputable def angleVolume : Measure ℝ :=
  (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ioc 0 (2 * Real.pi))

private noncomputable def circleVolume (c : ℂ) (R : ℝ) : Measure ℂ :=
  angleVolume.map (circleMap c R)

private theorem angleVolume_prob : IsProbabilityMeasure angleVolume := by
  constructor
  rw [angleVolume, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top]

private theorem circleVolume_prob (c : ℂ) (R : ℝ) :
    IsProbabilityMeasure (circleVolume c R) := by
  exact (Measure.isProbabilityMeasure_map_iff (continuous_circleMap c R).aemeasurable).2
    angleVolume_prob

private theorem ae_mem_circleVolume (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    ∀ᵐ z ∂circleVolume c R, z ∈ sphere c R :=
  (ae_map_iff (continuous_circleMap c R).aemeasurable (isClosed_sphere.measurableSet)).2
    (Eventually.of_forall (circleMap_mem_sphere c hR))

private theorem cauchy_enorm_le_boundaryMean {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hfm : Measurable f)
    (hR : 0 < R) (hw : w ∈ closedBall c (R / 2)) :
    ‖f w‖ₑ ≤ 2 * ∫⁻ z, ‖f z‖ₑ ∂circleVolume c R := by
  have hw' : w ∈ ball c R := (mem_closedBall.mp hw).trans_lt (half_lt_self hR)
  have hc := (hf.mono closure_ball_subset_closedBall).diffContOnCl
    |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hw'
  rw [← hc, enorm_smul, circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le,
    circleVolume, lintegral_map hfm.enorm (continuous_circleMap c R).measurable, angleVolume,
    lintegral_smul_measure]
  have hπ : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ₑ = (ENNReal.ofReal (2 * Real.pi))⁻¹ := by
    rw [← ofReal_norm, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, ENNReal.ofReal_inv_of_pos Real.two_pi_pos]
  rw [hπ, smul_eq_mul, mul_left_comm (2 : ℝ≥0∞)]
  gcongr 1
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hm : Measurable (fun a => ‖f (circleMap c R a)‖ₑ) :=
    (hfm.comp (continuous_circleMap c R).measurable).enorm
  rw [← lintegral_const_mul 2 hm]
  apply lintegral_mono fun a => ?_
  have hz : dist (circleMap c R a) c = R := circleMap_mem_sphere c hR.le a
  have hdist : R / 2 ≤ ‖circleMap c R a - w‖ := by
    rw [← dist_eq_norm]
    have H := dist_triangle (circleMap c R a) w c
    rw [hz] at H
    linarith only [H, mem_closedBall.mp hw]
  rw [deriv_circleMap, enorm_smul, enorm_smul, ← mul_assoc]
  gcongr 1
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    norm_mul, norm_circleMap_zero, abs_of_pos hR, Complex.norm_I, mul_one, norm_inv]
  calc
    _ ≤ ENNReal.ofReal (R * (R / 2)⁻¹) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (inv_anti₀ (half_pos hR) hdist) hR.le)
    _ = 2 := by rw [show R * (R / 2)⁻¹ = 2 by field_simp, ENNReal.ofReal_ofNat]

/-- At every center in the inner disc, Cauchy's derivative estimate uses only values on
the enclosing circle of half the outer radius. -/
theorem norm_deriv_le_of_tiltDisc {f : ℂ → ℂ} {c w : ℂ} {R M : ℝ}
    (hR : 0 < R) (hf : DifferentiableOn ℂ f (closedBall c R))
    (hM : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) (hw : w ∈ closedBall c (R / 2)) :
    ‖deriv f w‖ ≤ M / (R / 2) := by
  have hsub : closedBall w (R / 2) ⊆ closedBall c R := by
    intro z hz
    rw [Metric.mem_closedBall]
    have H := dist_triangle z w c
    linarith only [H, mem_closedBall.mp hw, mem_closedBall.mp hz]
  have hD := (hf.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
    |>.deriv_eq_smul_circleIntegral (half_pos hR)
  have H := circleIntegral.norm_integral_le_of_norm_le_const (half_pos hR).le
    (C := (R / 2)⁻¹ ^ 2 * M) (f := fun z : ℂ => (1 / (z - w) ^ 2) • f z) (c := w)
    (fun z hz => by
      have hz' : ‖z - w‖ = R / 2 := by rw [← dist_eq_norm]; exact hz
      rw [norm_smul, one_div, norm_inv, norm_pow, hz']
      rw [inv_pow]
      exact mul_le_mul_of_nonneg_left (hM z (hsub (sphere_subset_closedBall hz))) (inv_nonneg.mpr (sq_nonneg _)))
  rw [hD, norm_smul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one] at H
  apply (mul_le_mul_iff_right₀ Real.two_pi_pos).mp
  convert H using 1
  field_simp

private theorem tiltPolydisc_boundary_le {d : ℕ} {f : (Fin d → ℂ) → ℂ}
    {c x : Fin d → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (closedBall c R)) (hfm : Measurable f)
    (hx : x ∈ closedBall c (R / 2)) :
    ‖f x‖ₑ ≤ 2 ^ d * ∫⁻ z, ‖f z‖ₑ ∂Measure.pi (fun i => circleVolume (c i) R) := by
  let μ (i : Fin d) : Measure ℂ := circleVolume (c i) R
  let (i : Fin d) : IsProbabilityMeasure (μ i) := circleVolume_prob _ _
  let g (z : Fin d → ℂ) := ‖f z‖ₑ
  have hg : Measurable g := hfm.enorm
  have hpi (z : Fin d → ℂ) (r : ℝ) (hr : 0 ≤ r) :
      z ∈ closedBall c r ↔ ∀ i, z i ∈ closedBall (c i) r :=
    dist_pi_le_iff hr
  have hmain (S : Finset (Fin d)) (y : Fin d → ℂ) (hy : y ∈ closedBall c R)
      (hyS : ∀ i ∈ S, y i ∈ closedBall (c i) (R / 2)) :
      g y ≤ 2 ^ S.card * lmarginal μ S g y := by
    induction S using Finset.induction generalizing y with
    | empty => simp
    | insert i S hi ih =>
      have hkeep (z : ℂ) (hz : z ∈ closedBall (c i) R) :
          update y i z ∈ closedBall c R := by
        apply (hpi _ _ hR.le).2
        intro j
        by_cases hj : j = i
        · subst j
          simpa only [update_self] using hz
        · simpa only [update_of_ne hj] using (hpi _ _ hR.le).1 hy j
      have hu : Differentiable ℂ (update y i) := differentiable_pi.2 fun j => by
        by_cases hj : j = i
        · subst j
          simp only [update_self]
          fun_prop
        · simpa only [update_of_ne hj] using (differentiable_const (c := y j))
      have hD : DifferentiableOn ℂ (fun z => f (update y i z)) (closedBall (c i) R) := by
        apply hf.comp
        · exact hu.differentiableOn
        · exact hkeep
      have hfm' : Measurable (fun z => f (update y i z)) :=
        hfm.comp hu.continuous.measurable
      calc
        g y ≤ 2 * ∫⁻ z, g (update y i z) ∂μ i := by
          simpa only [update_eq_self] using
            cauchy_enorm_le_boundaryMean hD hfm' hR (hyS i (Finset.mem_insert_self _ _))
        _ ≤ 2 * ∫⁻ z, 2 ^ S.card * lmarginal μ S g (update y i z) ∂μ i := by
          gcongr 1
          apply lintegral_mono_ae
          filter_upwards [ae_mem_circleVolume (c i) hR.le] with z hz
          apply ih _ (hkeep z (sphere_subset_closedBall hz))
          intro j hj
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simpa only [update_of_ne hji] using hyS j (Finset.mem_insert_of_mem hj)
        _ = _ := by
          have h : Measurable (fun z => lmarginal μ S g (update y i z)) :=
            (hg.lmarginal μ).comp hu.continuous.measurable
          rw [Finset.card_insert_of_notMem hi, lmarginal_insert (μ := μ) g hg hi,
            lintegral_const_mul _ h, pow_succ', mul_assoc]
  simpa only [Finset.card_univ, Fintype.card_fin, lmarginal_univ] using
    hmain Finset.univ x (closedBall_subset_closedBall (half_le_self hR.le) hx)
      (fun i _ => (hpi _ _ (half_pos hR).le).1 hx i)

/-- A measurable majorant for the (s)-th powers on a half-radius polydisc.
The expected majorant uses only the individual moments on the outer polydisc. -/
theorem exists_tiltPolydisc_moment_bound {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SigmaFinite P] {F : Ω → (Fin d → ℂ) → ℂ}
    (hFm : Measurable (uncurry F)) {c : Fin d → ℂ} {R s : ℝ}
    (hR : 0 < R) (hs : 1 < s)
    (hF : ∀ᵐ ω ∂P, DifferentiableOn ℂ (F ω) (closedBall c R))
    {M : ℝ≥0∞} (hM : ∀ z ∈ closedBall c R, (∫⁻ ω, ‖F ω z‖ₑ ^ s ∂P) ≤ M) :
    ∃ B : Ω → ℝ≥0∞, Measurable B ∧
      (∀ᵐ ω ∂P, ∀ z ∈ closedBall c (R / 2), ‖F ω z‖ₑ ^ s ≤ B ω) ∧
      (∫⁻ ω, B ω ∂P) ≤ (2 ^ d : ℝ≥0∞) ^ s * M := by
  let μ (i : Fin d) : Measure ℂ := circleVolume (c i) R
  let (i : Fin d) : IsProbabilityMeasure (μ i) := circleVolume_prob _ _
  let ν := Measure.pi μ
  let g (p : Ω × (Fin d → ℂ)) := ‖F p.1 p.2‖ₑ ^ s
  have hg : Measurable g := hFm.enorm.pow_const _
  let B (ω : Ω) : ℝ≥0∞ := (2 ^ d : ℝ≥0∞) ^ s * ∫⁻ z, g (ω,z) ∂ν
  have hBm : Measurable B := hg.lintegral_prod_right.const_mul _
  refine ⟨B, hBm, ?_, ?_⟩
  · filter_upwards [hF] with ω hω z hz
    have hm : Measurable (F ω) := hFm.comp (measurable_const.prodMk measurable_id)
    have h := tiltPolydisc_boundary_le hR hω hm hz
    have hJ := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.conjExponent hs)
      (f := fun z => ‖F ω z‖ₑ) (g := fun _ => 1) hm.enorm.aemeasurable aemeasurable_const
    have hJ' : (∫⁻ z, ‖F ω z‖ₑ ∂ν) ≤ (∫⁻ z, g (ω,z) ∂ν) ^ (1 / s) := by
      simpa only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] using hJ
    have hs0 : 0 < s := zero_lt_one.trans hs
    have hb : ‖F ω z‖ₑ ≤ 2 ^ d * (∫⁻ z, g (ω,z) ∂ν) ^ (1 / s) :=
      h.trans (by gcongr 1)
    refine (ENNReal.rpow_le_rpow hb hs0.le).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, one_div, ENNReal.rpow_inv_rpow hs0.ne']
  · have hsupport : ∀ᵐ z ∂ν, z ∈ closedBall c R := by
      have hcoord (i : Fin d) : ∀ᵐ z ∂ν, z i ∈ sphere (c i) R := by
        exact (ae_map_iff (μ := ν) (f := fun z : Fin d → ℂ => z i)
          (measurable_pi_apply i).aemeasurable (p := fun z => z ∈ sphere (c i) R)
          isClosed_sphere.measurableSet).1 (by
            rw [(measurePreserving_eval μ i).map_eq]
            exact ae_mem_circleVolume (c i) hR.le)
      filter_upwards [ae_all_iff.2 hcoord] with z hz
      exact (dist_pi_le_iff hR.le).2 fun i => (hz i).le
    rw [show (∫⁻ ω, B ω ∂P) = _ from lintegral_const_mul _ hg.lintegral_prod_right,
      ← lintegral_prod _ hg.aemeasurable, lintegral_prod_symm _ hg.aemeasurable]
    gcongr 1
    calc
      _ ≤ (∫⁻ _z, M ∂ν) := lintegral_mono_ae (hsupport.mono hM)
      _ = M := by simp

/-- The moment majorants on finitely many polydiscs give one majorant on a whole
neighborhood of a compact set. The constant and neighborhood precede the family. -/
theorem exists_tiltCompact_moment_bound {d : ℕ} {K U : Set (Fin d → ℂ)}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {s : ℝ} (hs : 1 < s) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∃ V : Set (Fin d → ℂ), IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SigmaFinite P]
        (F : Ω → (Fin d → ℂ) → ℂ),
        Measurable (uncurry F) →
        (∀ᵐ ω ∂P, DifferentiableOn ℂ (F ω) U) →
        ∀ {M : ℝ≥0∞}, (∀ z ∈ U, (∫⁻ ω, ‖F ω z‖ₑ ^ s ∂P) ≤ M) →
          ∃ B : Ω → ℝ≥0∞, Measurable B ∧
            (∀ᵐ ω ∂P, ∀ z ∈ V, ‖F ω z‖ₑ ^ s ≤ B ω) ∧ (∫⁻ ω, B ω ∂P) ≤ C * M := by
  classical
  have hex (x : K) : ∃ r > (0 : ℝ), closedBall (x : Fin d → ℂ) r ⊆ U := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hU x (hKU x.property)
    exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hsub⟩
  let R (x : K) := (hex x).choose
  have hR (x : K) := (hex x).choose_spec
  obtain ⟨T, hT⟩ := hK.elim_nhds_subcover'
    (fun x hx => ball x (R ⟨x,hx⟩ / 2))
    (fun x hx => ball_mem_nhds _ (half_pos (hR ⟨x,hx⟩).1))
  let V := ⋃ x ∈ T, ball (x : Fin d → ℂ) (R x / 2)
  refine ⟨(T.card : ℝ≥0∞) * (2 ^ d : ℝ≥0∞) ^ s, by finiteness,
    V, isOpen_biUnion (fun _ _ => isOpen_ball), hT, ?_, ?_⟩
  · intro x hx
    obtain ⟨a, _, ha⟩ := mem_iUnion₂.mp hx
    exact (hR a).2 (ball_subset_closedBall
      (ball_subset_ball (half_le_self (hR a).1.le) ha))
  · intro Ω _ P _ F hFm hF M hM
    have H (a : K) := exists_tiltPolydisc_moment_bound hFm (hR a).1 hs
      (hF.mono fun _ h => h.mono (hR a).2) (fun z hz => hM z ((hR a).2 hz))
    choose B hBm hBF hBi using H
    refine ⟨fun ω => ∑ a ∈ T, B a ω, Finset.measurable_fun_sum _ (fun a _ => hBm a), ?_, ?_⟩
    · filter_upwards [ae_all_iff.2 (fun a : T => hBF a.val)] with ω hω z hz
      obtain ⟨a, ha, haz⟩ := mem_iUnion₂.mp hz
      exact (hω ⟨a,ha⟩ z (ball_subset_closedBall haz)).trans
        (Finset.single_le_sum (f := fun a => B a ω) (fun _ _ => zero_le) ha)
    · rw [lintegral_finsetSum _ (fun a _ => hBm a)]
      exact (Finset.sum_le_sum fun a _ => hBi a).trans_eq (by simp [mul_assoc])

end MatrixChaos.Spectra
