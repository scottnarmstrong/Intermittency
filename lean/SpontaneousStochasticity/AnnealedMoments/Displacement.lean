module

public import SpontaneousStochasticity.AnnealedMoments.Tail
public import Algsuperdiff.Section5.Field.StreamProcess
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ParameterizedProcessSemigroup
import SpontaneousStochasticity.AnnealedMoments.Integration
import SpontaneousStochasticity.Viscous.Assembly.PathLawMeasurable
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import Algsuperdiff.Assumptions.ShellField.SequenceLaw
import SpontaneousStochasticity.ABKLawTransfer.Identification
import SpontaneousStochasticity.ABKLawTransfer.Sample
import SpontaneousStochasticity.Model.OmegaReg.BorelCantelli

/-! # The annealed displacement bound for the viscous SS laws -/

public section

namespace SpontaneousStochasticity.AnnealedMoments

open Algsuperdiff.Section5.Support
open Homogenization MarkovProcess MeasureTheory Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section5.Field
open DivergenceFormProcess.Form
open scoped ENNReal NNReal

private theorem viscous_annealed_moment_all (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ c C g0 : ℝ, 0 < c ∧ 0 < C ∧
      ∃ (hg0 : g0 ∈ Ioc (0 : ℝ) (1 / 32)),
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g0)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      ∀ (nu : {v : ℝ // 0 < v}) {A : Set (ShellSequence d)},
        MeasurableSet A → P.toMeasure A = 1 →
        ∀ (hAreg : A ⊆ OmegaReg d gamma)
        (negative : Bool) (L : A → Vec d → PathLaw d),
        (∀ j : A, IsViscousPathFamily ⟨hg.1, hg.2.trans hg0.2⟩
          (if negative then Gauge.negateOmegaReg ⟨j.1, hAreg j.2⟩ else ⟨j.1, hAreg j.2⟩) nu (L j)) →
        ∀ (t : NNReal), 0 < t → ∀ p : ℝ, 1 ≤ p →
          (∫⁻ j : A, (∫⁻ w, ENNReal.ofReal (euclideanNorm (w t) ^ (2 * p))
            ∂(L j 0).toMeasure) ∂(P.toMeasure.comap ((↑) : A → ShellSequence d))) ^ (1 / (2 * p)) ≤
            ENNReal.ofReal (C * Real.sqrt p * intrinsicScale nu.1 cstar gamma (t : ℝ)) := by
  obtain ⟨c, K, g0, hc, hK, hg0, htail⟩ := viscous_annealed_sq_tail d hd cstar hcstar
  let C := Real.sqrt (1 + 4 * (K + 1) / c) * (3 * Real.sqrt (d : ℝ))
  have hdR : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨c, C, g0, hc, hC, hg0, ?_⟩
  intro gamma hg P hP nu A hA hfull hAreg negative L hcharacter t ht p hp
  let hg' : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32 := ⟨hg.1, hg.2.trans hg0.2⟩
  let J (j : A) : OmegaReg d gamma :=
    if negative then Gauge.negateOmegaReg ⟨j.1, hAreg j.2⟩ else ⟨j.1, hAreg j.2⟩
  have hj : Measurable J := by
    have hpos : Measurable (fun j : A => (⟨j.1, hAreg j.2⟩ : OmegaReg d gamma)) :=
      measurable_subtype_coe.subtype_mk
    have hneg : Measurable (Gauge.negateOmegaReg (d := d) (gamma := gamma)) :=
      (ShellField.measurable_negateSequence.comp measurable_subtype_coe).subtype_mk
    cases negative
    · exact hpos
    · exact hneg.comp hpos
  have hL_eq : L = fun j => Viscous.livePathLawFor hd hg' (J j) nu := by
    funext j
    exact Viscous.isViscousPathFamily_unique hd (hcharacter j)
      (Viscous.livePathLawFor_isViscousPathFamily hd hg' (J j) nu)
  have hL : @Measurable _ _ inferInstance (borel (PathLaw d)) (Function.uncurry L) := by
    rw [hL_eq]
    exact (Viscous.measurable_uncurry_viscousPathLaw hd hg' nu).comp
      ((hj.comp measurable_fst).prodMk measurable_snd)
  let μ := (annealedPathLaw P hA hfull L hL).toMeasure
  let R := intrinsicScale nu.1 cstar gamma (t : ℝ)
  let V := 3 * Real.sqrt (d : ℝ) * R
  have hR : 0 < R := intrinsicScale_pos nu.2 hcstar hg.1 ht
  have hV : 0 < V := by dsimp only [V]; positivity
  have hf := (continuous_annealed_displacement (d := d) t).measurable
  have hsq := htail gamma hg P hP nu hA hfull hAreg negative L hL hcharacter t ht
  have hbound := moment_root_le_of_sq_tail μ hc hK
    hf (fun w => euclideanNorm_nonneg (w t)) hV hsq p hp
  have hform := lintegral_annealedPathLaw P hA hfull hL
    (hf.pow_const (2 * p)).ennreal_ofReal
  change (∫⁻ w, ENNReal.ofReal (euclideanNorm (w t) ^ (2 * p)) ∂μ) ^ (1 / (2 * p)) ≤ _ at hbound
  rw [hform] at hbound
  refine hbound.trans_eq ?_
  congr 1
  dsimp only [V, C, R]
  ring

/-- The annealed displacement bound at order `2 * p` in the range from
SS §7, for either sign of the anchored stream. The nonnegative integrals
include finiteness of the averaged moment. -/
theorem viscous_annealed_displacement_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ c C g0 : ℝ, 0 < c ∧ 0 < C ∧
      ∃ (hg0 : g0 ∈ Ioc (0 : ℝ) (1 / 32)),
      ∀ (gamma : ℝ) (hg : 0 < gamma ∧ gamma ≤ g0)
        (P : ProbabilityMeasure (ShellSequence d)), ShellLaw d gamma cstar P →
      ∀ (nu : {v : ℝ // 0 < v}) {A : Set (ShellSequence d)},
        MeasurableSet A → P.toMeasure A = 1 →
        ∀ (hAreg : A ⊆ OmegaReg d gamma)
        (negative : Bool) (L : A → Vec d → PathLaw d),
        (∀ j : A, IsViscousPathFamily ⟨hg.1, hg.2.trans hg0.2⟩
          (if negative then Gauge.negateOmegaReg ⟨j.1, hAreg j.2⟩ else ⟨j.1, hAreg j.2⟩) nu (L j)) →
        ∀ (t : NNReal), 0 < t → ∀ p : ℝ, 1 ≤ p →
          p ≤ c * gamma⁻¹ * (1 + |Real.log gamma|) ^ (-6 : ℤ) →
          (∫⁻ j : A, (∫⁻ w, ENNReal.ofReal (euclideanNorm (w t) ^ (2 * p))
            ∂(L j 0).toMeasure) ∂(P.toMeasure.comap ((↑) : A → ShellSequence d))) ^ (1 / (2 * p)) ≤
            ENNReal.ofReal (C * Real.sqrt p * intrinsicScale nu.1 cstar gamma (t : ℝ)) := by
  obtain ⟨c, C, g0, hc, hC, hg0, hmoment⟩ := viscous_annealed_moment_all d hd cstar hcstar
  refine ⟨c, C, g0, hc, hC, hg0, ?_⟩
  intro gamma hg P hP nu A hA hfull hAreg negative L hcharacter t ht p hp _
  exact hmoment gamma hg P hP nu hA hfull hAreg negative L hcharacter t ht p hp

private theorem lintegral_abk_displacement_eq_viscous
    {d : ℕ} [NeZero d] (M : ABKModel d) (omega : FullSample d M.gamma)
    (hg : 0 < M.gamma ∧ M.gamma ≤ (1 : ℝ) / 32)
    (hreg : omega.1.1 ∈ OmegaReg d M.gamma) {L : Vec d → PathLaw d}
    (hL : IsViscousPathFamily hg ⟨omega.1.1, hreg⟩ ⟨M.nu, M.nu_pos⟩ L)
    (t : NNReal) (r : ℝ) :
    let hag := (streamExhaustionTailInput M omega).toOnePointRegular
    letI := hag.metricSpace
    letI := hag.completeSpace
    (∫⁻ w, ENNReal.ofReal (euclideanNorm (onePointRetract (0 : Vec d) (w t)) ^ r)
        ∂streamProcess M omega ((0 : Vec d) : OnePoint (Vec d))) =
      ∫⁻ w, ENNReal.ofReal (euclideanNorm (w t) ^ r) ∂(L 0).toMeasure := by
  dsimp only
  rw [← ABKLawTransfer.viscousPathLaw_map_eq_streamProcess M omega hg hreg hL 0,
    Viscous.livePath_measurableEmbedding.lintegral_map]
  simp only [Viscous.livePath_apply, onePointRetract_coe]

/-- ABK26 Remark 5.4, equation (5.24), for the native full-sample stream process, with the printed
range at real order `r`. -/
theorem abk_annealed_displacement_moment (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C g0 : ℝ, 0 < C ∧ 0 < g0 ∧
      ∀ (M : ABKModel d), Disorder.cstar M = cstar → M.gamma ≤ g0 →
      ∀ (t : NNReal), 0 < t → ∀ r : ℝ, 2 ≤ r →
        r ≤ C⁻¹ * M.gamma⁻¹ * |Real.log M.gamma| ^ (-6 : ℤ) →
        letI : NeZero d := ⟨by omega⟩
        (∫⁻ omega : FullSample d M.gamma,
          let hag := (streamExhaustionTailInput M omega).toOnePointRegular
          letI := hag.metricSpace
          letI := hag.completeSpace
          ∫⁻ w, ENNReal.ofReal (euclideanNorm (onePointRetract (0 : Vec d) (w t)) ^ r)
            ∂streamProcess M omega ((0 : Vec d) : OnePoint (Vec d)) ∂(fullSampleLaw M).toMeasure) ^
          (1 / r) ≤ ENNReal.ofReal (C * Real.sqrt r * intrinsicScale M.nu cstar M.gamma (t : ℝ)) := by
  classical
  obtain ⟨_, C, g0, _, hC, hg0, hmoment⟩ := viscous_annealed_moment_all d hd cstar hcstar
  refine ⟨C, g0, hC, hg0.1, ?_⟩
  intro M hstrength hg t ht r hr _
  let : NeZero d := ⟨by omega⟩
  have hg' : 0 < M.gamma ∧ M.gamma ≤ g0 := ⟨M.shellPrefix.gamma_pos, hg⟩
  let hgReg : 0 < M.gamma ∧ M.gamma ≤ (1 : ℝ) / 32 := ⟨hg'.1, hg.trans hg0.2⟩
  have hP : ShellLaw d M.gamma cstar M.P :=
    ⟨M.shellPrefix, M.J1, M.J2, M.J3, M.J4, hstrength⟩
  let A := OmegaReg d M.gamma
  have hA : MeasurableSet A := Model.omegaReg_measurableSet _
  have hfull : M.P.toMeasure A = 1 := Model.omegaReg_measure_eq_one M.P hP
  let nu : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  let L : A → Vec d → PathLaw d := fun j => Viscous.livePathLawFor hd hgReg j nu
  have hcharacter (j : A) : IsViscousPathFamily hgReg j nu (L j) :=
    Viscous.livePathLawFor_isViscousPathFamily hd hgReg j nu
  let Q (omega : FullSample d M.gamma) : ℝ≥0∞ :=
    let hag := (streamExhaustionTailInput M omega).toOnePointRegular
    letI := hag.metricSpace
    letI := hag.completeSpace
    ∫⁻ w, ENNReal.ofReal (euclideanNorm (onePointRetract (0 : Vec d) (w t)) ^ r)
      ∂streamProcess M omega ((0 : Vec d) : OnePoint (Vec d))
  let F (j : ShellSequence d) : ℝ≥0∞ :=
    if hj : j ∈ A then ∫⁻ w, ENNReal.ofReal (euclideanNorm (w t) ^ r) ∂(L ⟨j, hj⟩ 0).toMeasure
    else 0
  let val : FullSample d M.gamma → ShellSequence d := fun omega => omega.1.1
  have hval : MeasurableEmbedding val := ABKLawTransfer.abkFullSample_measurableEmbedding
  have hmap : (fullSampleLaw M).toMeasure.map val = M.P.toMeasure := ABKLawTransfer.abkFullSample_map M
  have hreg : ∀ᵐ omega ∂(fullSampleLaw M).toMeasure, val omega ∈ A := by
    apply hval.ae_map_iff.mp
    rw [hmap]
    exact (mem_ae_iff_prob_eq_one hA).2 hfull
  have hQ : (∫⁻ omega, Q omega ∂(fullSampleLaw M).toMeasure) =
      ∫⁻ j : A, (∫⁻ w, ENNReal.ofReal (euclideanNorm (w t) ^ r) ∂(L j 0).toMeasure)
        ∂(M.P.toMeasure.comap ((↑) : A → ShellSequence d)) := by
    calc
      _ = ∫⁻ omega, F (val omega) ∂(fullSampleLaw M).toMeasure := by
        apply lintegral_congr_ae
        filter_upwards [hreg] with omega homega
        dsimp only [F]
        rw [dite_eq_left homega]
        exact lintegral_abk_displacement_eq_viscous M omega hgReg homega
          (hcharacter ⟨val omega, homega⟩) t r
      _ = ∫⁻ j, F j ∂M.P.toMeasure := by rw [← hmap, hval.lintegral_map]
      _ = _ := by
        have hrestrict : M.P.toMeasure.restrict A = M.P.toMeasure :=
          Measure.restrict_eq_self_of_ae_mem ((mem_ae_iff_prob_eq_one hA).2 hfull)
        have hsubmap : (M.P.toMeasure.comap ((↑) : A → ShellSequence d)).map
            ((↑) : A → ShellSequence d) = M.P.toMeasure :=
          (map_comap_subtype_coe hA M.P.toMeasure).trans hrestrict
        conv_lhs => rw [← hsubmap, (MeasurableEmbedding.subtype_coe hA).lintegral_map]
        apply lintegral_congr
        intro j
        simp only [F, dite_eq_left j.2]
  have hp : 1 ≤ r / 2 := by linarith only [hr]
  have hmoment' := hmoment M.gamma hg' M.P hP nu hA hfull
    (subset_rfl : A ⊆ OmegaReg d M.gamma) false L hcharacter t ht (r / 2) hp
  rw [show 2 * (r / 2) = r by ring] at hmoment'
  change (∫⁻ omega, Q omega ∂(fullSampleLaw M).toMeasure) ^ (1 / r) ≤ _
  rw [hQ]
  refine hmoment'.trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith only [hr])) hC.le)
    (intrinsicScale_pos M.nu_pos hcstar hg'.1 ht).le

end SpontaneousStochasticity.AnnealedMoments
