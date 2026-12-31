module

public import AZCondensed.Frozen.Defs.PointRangeDependence
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Homogenization.Sobolev.Foundations.EuclideanL2CZ
import AZCondensed.Fresh.Sums.Decorrelation
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.HarmonicMeanValue
import Algsuperdiff.Section3.Cutoff.Symmetry
import Homogenization.Sobolev.Fractional.ContinuousInterpolation.UnitCubeGeometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-! # Uniqueness of centred stationary harmonic shell observables -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section3.Provider.Diffusivity
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open scoped ENNReal Topology

namespace AZCondensed.Fresh.Sums2

private theorem aemeasurable_uncurry_of_ae_continuous
    {E Ω : Type*} [MetricSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]
    {ν : Measure E} [SFinite ν] {μ : Measure Ω} [SFinite μ]
    {H : E → Ω → ℝ} (hc : ∀ᵐ ω ∂μ, Continuous (fun x ↦ H x ω))
    (hm : ∀ x, AEMeasurable (H x) μ) :
    AEMeasurable (Function.uncurry H) (ν.prod μ) := by
  let h : StronglyMeasurable (id : E → E) := stronglyMeasurable_id
  let t := h.approx
  let U (n : ℕ) (p : E × Ω) := (hm (t n p.1)).mk (H (t n p.1)) p.2
  have hU (n : ℕ) : Measurable (U n) := by
    have hg : Measurable (fun p : (t n).range × Ω ↦ (hm p.1).mk (H p.1) p.2) :=
      measurable_from_prod_countable_right fun j ↦ (hm j).measurable_mk
    have ht : Measurable (fun p : E × Ω ↦ (⟨t n p.1, SimpleFunc.mem_range_self _ _⟩ : (t n).range)) :=
      ((t n).measurable.comp measurable_fst).subtype_mk
    exact hg.comp (ht.prodMk measurable_snd)
  have heq (n : ℕ) : ∀ᵐ ω ∂μ, ∀ j : (t n).range, H j ω = (hm j).mk (H j) ω :=
    ae_all_iff.2 fun j ↦ (hm j).ae_eq_mk
  have hlim : ∀ᵐ ω ∂μ, ∀ x, Tendsto (fun n ↦ U n (x, ω)) atTop (𝓝 (H x ω)) := by
    filter_upwards [hc, ae_all_iff.2 heq] with ω hw he x
    have hlim := hw.continuousAt.tendsto.comp (h.tendsto_approx x)
    refine hlim.congr fun n ↦ ?_
    exact he n ⟨t n x, SimpleFunc.mem_range_self _ _⟩
  apply aemeasurable_of_tendsto_metrizable_ae' (fun n ↦ (hU n).aemeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_snd (μ := ν) (ν := μ) |>.ae hlim] with p hp
  exact hp p.1

/-- Lemma 4.3 (harmonic stationary zero). A centred square-integrable zero-shell observable whose translates
have a harmonic version is almost surely zero. -/
theorem ae_eq_zero_of_harmonic_translate {d : ℕ} (M : ABKModel d) (hrange : PointRangeDependence M)
    (f : ShellField d → ℝ)
    (hf : MemLp (fun ω : ℤ → ShellField d ↦ f (ω 0)) 2 M.P.toMeasure)
    (hfm : AEStronglyMeasurable[⨆ y : Vec d,
      MeasurableSpace.comap (fun ω : ℤ → ShellField d ↦ ω 0 y) inferInstance]
      (fun ω ↦ f (ω 0)) M.P.toMeasure)
    (hf₀ : ∫ ω, f (ω 0) ∂M.P.toMeasure = 0)
    (hharm : ∃ H : Vec d → (ℤ → ShellField d) → ℝ,
      (∀ x, H x =ᵐ[M.P.toMeasure] fun ω ↦ f (ShellField.translateSequence x ω 0)) ∧
      ∀ᵐ ω ∂M.P.toMeasure, ContDiff ℝ (2 : ℕ) (fun x ↦ H x ω) ∧
        ∀ x, euclideanCoordLaplacian (fun y ↦ H y ω) x = 0) :
    (fun ω ↦ f (ω 0)) =ᵐ[M.P.toMeasure] 0 := by
  have hd := M.shellPrefix.dimension
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨H, hversion, hpath⟩ := hharm
  let μ := M.P.toMeasure
  let a := fun ω : ℤ → ShellField (m + 1) ↦ f (ω 0)
  let I := ∫ ω, a ω ^ 2 ∂μ
  have hi : Integrable (fun ω ↦ a ω ^ 2) μ := by
    rw [show (fun ω ↦ a ω ^ 2) = a * a by funext ω; exact pow_two _]
    exact hf.integrable_mul hf
  have hI : 0 ≤ I := integral_nonneg fun ω ↦ sq_nonneg (a ω)
  have hpres (x : Vec (m + 1)) : MeasurePreserving (ShellField.translateSequence x) μ μ :=
    ⟨ShellField.measurable_translateSequence x, Cutoff.sequenceLaw_stationary M x⟩
  have hH (x : Vec (m + 1)) : MemLp (H x) 2 μ :=
    (memLp_congr_ae (hversion x)).2 (hf.comp_measurePreserving (hpres x))
  have hHsq (x : Vec (m + 1)) : Integrable (fun ω ↦ H x ω ^ 2) μ := by
    rw [show (fun ω ↦ H x ω ^ 2) = H x * H x by funext ω; exact pow_two _]
    exact (hH x).integrable_mul (hH x)
  have hHsqeq (x : Vec (m + 1)) : (∫ ω, H x ω ^ 2 ∂μ) = I := by
    calc
      _ = ∫ ω, a (ShellField.translateSequence x ω) ^ 2 ∂μ :=
        integral_congr_ae ((hversion x).pow_const 2)
      _ = I := by
        have h := integral_map (hpres x).measurable.aemeasurable
          (show AEStronglyMeasurable (fun ω ↦ a ω ^ 2) (μ.map (ShellField.translateSequence x)) by
            rw [(hpres x).map_eq]; exact hi.aestronglyMeasurable)
        rw [(hpres x).map_eq] at h
        exact h.symm
  have hbound (x : Vec (m + 1)) : (∫ ω, ‖a ω * H x ω‖ ∂μ) ≤ I := by
    have h := integral_mono (hf.integrable_mul (hH x)).norm
      ((hi.add (hHsq x)).div_const 2) (fun ω ↦ ?_)
    · change (∫ ω, ‖a ω * H x ω‖ ∂μ) ≤ ∫ ω, (a ω ^ 2 + H x ω ^ 2) / 2 ∂μ at h
      rw [integral_div, integral_add hi (hHsq x), hHsqeq] at h
      linarith only [h]
    · change ‖a ω * H x ω‖ ≤ (a ω ^ 2 + H x ω ^ 2) / 2
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith only [sq_nonneg (|a ω| - |H x ω|), sq_abs (a ω), sq_abs (H x ω)]
  have hjoint : AEMeasurable (Function.uncurry H) (volume.prod μ) :=
    aemeasurable_uncurry_of_ae_continuous (hpath.mono fun _ h ↦ h.1.continuous)
      (fun x ↦ (hH x).aemeasurable)
  have hcov := Sums.tendsto_integral_mul_translate_zero M hrange f f hf hf hfm hfm hf₀ hf₀
  have hcovH (x : Vec (m + 1)) : (∫ ω, a ω * H x ω ∂μ) =
      ∫ ω, a ω * f (ShellField.translateSequence x ω 0) ∂μ :=
    integral_congr_ae ((hversion x).mono fun ω h ↦ congrArg (a ω * ·) h)
  have hzero : I = 0 := by
    apply le_antisymm ?_ hI
    apply le_of_forall_pos_le_add
    intro ε hε
    have hsmall := (Metric.tendsto_nhds.1 hcov ε hε)
    obtain ⟨R, _, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.1 hsmall
    let r := ((m + 1 : ℕ) : ℝ) * max R 1
    have hr : 0 < r := mul_pos (by positivity) (lt_of_lt_of_le zero_lt_one (le_max_right ..))
    let k := annulusBump r (r + 1)
    have hrb : r < r + 1 := by linarith
    have hk : Continuous k := continuous_annulusBump _ _
    have hk0 : ∀ t, t ≤ r → k t = 0 := fun _ ht ↦ annulusBump_eq_zero_of_le hrb ht
    have hkb : ∀ t, r + 1 ≤ t → k t = 0 := fun _ ht ↦ annulusBump_eq_zero_of_ge hrb ht
    let K (x : Vec (m + 1)) := k (Corrector.euclideanNorm (x - 0))
    have hK0 (x : Vec (m + 1)) : 0 ≤ K x := annulusBump_nonneg _ _ _
    have hK : Integrable K volume := integrable_radial hk (by linarith) hkb 0
    have hKpos : 0 < ∫ x, K x ∂volume := integral_radial_pos hk
      (annulusBump_nonneg _ _) (by linarith) hkb (t₀ := r + 1 / 2)
      (by linarith) (annulusBump_pos (by linarith) (by linarith)) 0
    have hsmallK (x : Vec (m + 1)) : (∫ ω, a ω * H x ω ∂μ) * K x ≤ ε * K x := by
      by_cases hx : K x = 0
      · rw [hx, mul_zero, mul_zero]
      have hnr : r < Corrector.euclideanNorm (x - 0) := lt_of_not_ge fun ht ↦ hx (hk0 _ ht)
      have hd' : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
      have hle : Corrector.euclideanNorm (x - 0) ≤ ((m + 1 : ℕ) : ℝ) * ‖x‖ := by
        rw [sub_zero]
        exact Homogenization.euclideanNorm_le_dimension_mul_norm x
      have hnorm : R ≤ ‖x‖ := (le_max_left R 1).trans
        (le_of_mul_le_mul_left ((le_of_lt hnr).trans hle) hd')
      have hc := hR hnorm
      rw [Real.dist_eq, sub_zero, ← hcovH x] at hc
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans hc.le) (hK0 x)
    let G (p : Vec (m + 1) × (ℤ → ShellField (m + 1))) := a p.2 * H p.1 p.2 * K p.1
    have hGm : AEStronglyMeasurable G (volume.prod μ) :=
      ((hf.aemeasurable.comp_snd.mul hjoint).mul hK.aemeasurable.comp_fst).aestronglyMeasurable
    have hG : Integrable G (volume.prod μ) := by
      apply (integrable_prod_iff hGm).2
      refine ⟨.of_forall fun x ↦ (hf.integrable_mul (hH x)).mul_const (K x), ?_⟩
      apply (hK.const_mul I).mono' hGm.norm.integral_prod_right'
      filter_upwards with x
      change ‖∫ ω, ‖a ω * H x ω * K x‖ ∂μ‖ ≤ I * K x
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      simp only [norm_mul (a _ * H x _) (K x), Real.norm_of_nonneg (hK0 x), integral_mul_const]
      exact mul_le_mul_of_nonneg_right (hbound x) (hK0 x)
    have hmean : ∀ᵐ ω ∂μ, (∫ x, G (x, ω) ∂volume) =
        a ω ^ 2 * ∫ x, K x ∂volume := by
      have h0 := hversion 0
      filter_upwards [hpath, h0] with ω hw he
      have he' : H 0 ω = a ω := by
        simpa only [ShellField.translateSequence_apply, ShellField.translate_zero] using he
      have hmv := integral_mul_radial_eq_mul_integral_of_harmonic hw.1 hk hr hrb hk0 hkb
        (radialMoment_annulusBump_pos (m := m) hr hrb) (z := 0) (fun x _ ↦ hw.2 x)
      simp only [G, mul_assoc, integral_const_mul, K]
      rw [hmv, he']
      ring
    have hF := integral_prod_symm G hG
    rw [integral_prod G hG] at hF
    have hEq : (∫ x, (∫ ω, a ω * H x ω ∂μ) * K x ∂volume) =
        I * ∫ x, K x ∂volume := by
      simpa only [G, integral_mul_const, integral_congr_ae hmean, integral_mul_const, I] using hF
    have hle := integral_mono (show Integrable (fun x ↦ (∫ ω, a ω * H x ω ∂μ) * K x) volume by
      simpa only [G, integral_mul_const] using hG.integral_prod_left)
      (hK.const_mul ε) hsmallK
    rw [hEq, integral_const_mul] at hle
    simpa only [zero_add] using le_of_mul_le_mul_right hle hKpos
  have ha := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (a ω)) hi).1 hzero
  filter_upwards [ha] with ω hw
  change a ω = 0
  exact eq_zero_of_pow_eq_zero hw

end AZCondensed.Fresh.Sums2
