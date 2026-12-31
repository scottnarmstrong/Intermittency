module

public import SpontaneousStochasticity.Holderlocal.TileDepth
public import SpontaneousStochasticity.CoarseObservables.UnboundedSkewContinuity
public import SpontaneousStochasticity.CoarseObservables.Annealed
import all SpontaneousStochasticity.CoarseObservables.UnboundedSkewContinuity
import SpontaneousStochasticity.CoarseObservables.LocalCutoffProperties
import SpontaneousStochasticity.ZeroTraceNegativeNorm.CubeTransport
import SpontaneousStochasticity.Classical.CubeGeometry
import Homogenization.Book.Ch02.Theorems.MultiscaleEllipticity.Finite.Properties
import Mathlib.Topology.ContinuousMap.Compact

/-! # The energy and load prefactors on the common local window -/

public section

namespace SpontaneousStochasticity.Holderlocal

open Homogenization (Vec Mat originCube openCubeSet volumeMeasureOn matTranspose)
open Homogenization.Book.Ch02 MeasureTheory CoarseObservables
open scoped ENNReal Matrix.Norms.Elementwise Topology

variable {d : ℕ} {gamma cstar : ℝ} {P : ProbabilityMeasure (ShellSequence d)}

private noncomputable def centeredSkewExtension {U : Set (Vec d)} (z : Vec d)
    (κ : C(closure U, Mat d)) (x : Vec d) : Mat d := by
  classical
  exact if hx : x + z ∈ closure U then κ ⟨x + z, hx⟩ else 0

private theorem centeredSkew_memLp (z : Vec d) (j : ℤ)
    [CompactSpace (closure (openCube z ((3 : ℝ) ^ j)))]
    (κ : C(closure (openCube z ((3 : ℝ) ^ j)), Mat d)) :
    MemLp (centeredSkewExtension z κ) ⊤ (volumeMeasureOn (openCubeSet (originCube d j))) := by
  let Q := openCubeSet (originCube d j)
  let U := openCube z ((3 : ℝ) ^ j)
  have hsub (x : Vec d) (hx : x ∈ Q) : x + z ∈ closure U :=
    subset_closure (by
      change _ ∈ openCube z ((3 : ℝ) ^ j)
      rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube]
      exact ⟨x, hx, rfl⟩)
  have hc : ContinuousOn (centeredSkewExtension z κ) Q := by
    have hg : ContinuousOn (fun x : Vec d => x + z) Q := (continuous_id.add continuous_const).continuousOn
    rw [continuousOn_iff_continuous_domRestrict]
    have hk := κ.continuous.comp (hg.mapsToRestrict (fun x hx => hsub x hx))
    apply hk.congr
    intro x
    change κ ⟨x.1 + z, hsub x x.2⟩ = centeredSkewExtension z κ x.1
    rw [centeredSkewExtension, dite_eq_left (hsub x x.2)]
  let : Norm C(closure U, Mat d) := ContinuousMap.instNorm
  refine memLp_top_of_bound (hc.aestronglyMeasurable (Homogenization.measurableSet_openCubeSet _))
    ‖κ‖ ?_
  filter_upwards [ae_restrict_mem (Homogenization.measurableSet_openCubeSet (originCube d j))]
    with x hx
  rw [centeredSkewExtension, dite_eq_left (hsub x hx)]
  exact ContinuousMap.norm_coe_le_norm (f := κ) _

private noncomputable def centeredSkewLp (z : Vec d) (j : ℤ)
    [CompactSpace (closure (openCube z ((3 : ℝ) ^ j)))]
    (κ : C(closure (openCube z ((3 : ℝ) ^ j)), Mat d)) :
    Lp (Mat d) ⊤ (volumeMeasureOn (openCubeSet (originCube d j))) :=
  (centeredSkew_memLp z j κ).toLp (centeredSkewExtension z κ)

private theorem continuous_centeredSkewLp (z : Vec d) (j : ℤ)
    [CompactSpace (closure (openCube z ((3 : ℝ) ^ j)))] : Continuous (centeredSkewLp z j) := by
  let : PseudoMetricSpace C(closure (openCube z ((3 : ℝ) ^ j)), Mat d) :=
    ContinuousMap.instPseudoMetricSpace _ _
  have hLip : LipschitzWith 1 (centeredSkewLp z j) := by
    apply LipschitzWith.of_dist_le_mul
    intro κ κ'
    rw [NNReal.coe_one, one_mul, Lp.dist_edist]
    apply ENNReal.toReal_le_of_le_ofReal dist_nonneg
    let f := centeredSkewExtension z κ
    let g := centeredSkewExtension z κ'
    have hdist : edist (centeredSkewLp z j κ) (centeredSkewLp z j κ') =
        eLpNorm (f - g) ⊤ (volumeMeasureOn (openCubeSet (originCube d j))) :=
      Lp.edist_toLp_toLp f g (centeredSkew_memLp z j κ) (centeredSkew_memLp z j κ')
    rw [hdist]
    have hm : AEStronglyMeasurable (f - g) (volumeMeasureOn (openCubeSet (originCube d j))) :=
      ((centeredSkew_memLp z j κ).sub (centeredSkew_memLp z j κ')).aestronglyMeasurable
    have he : eLpNorm (f - g) ⊤ (volumeMeasureOn (openCubeSet (originCube d j))) =
        eLpNormEssSup (f - g) (volumeMeasureOn (openCubeSet (originCube d j))) :=
      eLpNorm_exponent_top hm
    rw [he]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards [ae_restrict_mem (Homogenization.measurableSet_openCubeSet (originCube d j))]
      with x hx
    have hU : x + z ∈ closure (openCube z ((3 : ℝ) ^ j)) :=
      subset_closure (by
        rw [ZeroTraceNegativeNorm.openCube_eq_translateSet_originCube]
        exact ⟨x, hx, rfl⟩)
    change ‖centeredSkewExtension z κ x - centeredSkewExtension z κ' x‖ₑ ≤ _
    rw [centeredSkewExtension, centeredSkewExtension, dite_eq_left hU, dite_eq_left hU]
    have h := ContinuousMap.dist_apply_le_dist (f := κ) (g := κ') ⟨x + z, hU⟩
    have he : ‖κ ⟨x + z, hU⟩ - κ' ⟨x + z, hU⟩‖ₑ =
        ENNReal.ofReal (dist (κ ⟨x + z, hU⟩) (κ' ⟨x + z, hU⟩)) := by
      rw [dist_eq_norm]
      exact (ofReal_norm _).symm
    exact he ▸ ENNReal.ofReal_le_ofReal h
  exact hLip.continuous

private abbrev HolderlocalSkewMap (U : Set (Vec d)) :=
  {κ : C(closure U, Mat d) // ∀ x, matTranspose (κ x) = -κ x}

private noncomputable def centeredSkewSubtype (z : Vec d) (j : ℤ)
    [CompactSpace (closure (openCube z ((3 : ℝ) ^ j)))]
    (κ : HolderlocalSkewMap (openCube z ((3 : ℝ) ^ j))) :
    CutoffSkewLp (openCubeSet (originCube d j)) := by
  refine ⟨centeredSkewLp z j κ.1, ?_⟩
  filter_upwards [(centeredSkew_memLp z j κ.1).coeFn_toLp] with x hx
  change centeredSkewLp z j κ.1 x = _ at hx
  rw [hx, centeredSkewExtension]
  split_ifs with h
  · exact κ.2 ⟨x + z, h⟩
  · simp [matTranspose]

private theorem continuous_centeredSkewSubtype (z : Vec d) (j : ℤ)
    [CompactSpace (closure (openCube z ((3 : ℝ) ^ j)))] :
    Continuous (centeredSkewSubtype z j) :=
  ((continuous_centeredSkewLp z j).comp continuous_subtype_val).subtype_mk _

variable [NeZero d]

/-- The coefficient family on the centered coordinates of the larger window,
obtained from its local cutoff on all shell samples. -/
noncomputable def holderlocalCoeffFamily (nu : {v : ℝ // 0 < v})
    (m : ℤ) (z : Vec d) (ω : ShellSequence d) : TriadicCoeffFamily d := by
  let U := openCube z ((3 : ℝ) ^ (m + 2))
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (m + 2) z)
  let κ : HolderlocalSkewMap U := ⟨localCutoff U m ω, localCutoff_skew U m ω⟩
  exact cutoffLinfFullTriadicFamily (originCube d (m + 2)) nu
    (centeredSkewSubtype z (m + 2) κ)

/-- On each descendant the centered coefficient is the pullback of the
coefficient on the physical window. -/
theorem holderlocalCoeffFamily_ae_eq (nu : {v : ℝ // 0 < v})
    (m : ℤ) (z : Vec d) (ω : ShellSequence d) (R : Homogenization.TriadicCube d)
    (hR : openCubeSet R ⊆ openCubeSet (originCube d (m + 2))) :
    let U := openCube z ((3 : ℝ) ^ (m + 2))
    letI : CompactSpace (closure U) := isCompact_iff_compactSpace.1
      (CutoffRegularity.localDepth_isCompact_closure (m + 2) z)
    ((holderlocalCoeffFamily nu m z ω).coeffOn R).toCoeffField
        =ᵐ[volumeMeasureOn (openCubeSet R)] (fun x => localCutoffCoeff U ω m nu (x + z)) := by
  intro U
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (m + 2) z)
  let κ := localCutoff U m ω
  let k := centeredSkewLp z (m + 2) κ
  dsimp only [holderlocalCoeffFamily]
  unfold cutoffLinfFullTriadicFamily
  refine (cutoffLinfTriadicFamily_ae_eq_on_descendant _ R hR nu _ _).trans ?_
  have h := (centeredSkew_memLp z (m + 2) κ).coeFn_toLp.filter_mono
    (ae_mono (Measure.restrict_mono hR le_rfl))
  filter_upwards [h] with x hx
  change k x = _ at hx
  change nu.1 • (1 : Mat d) + k x = _
  rw [hx]
  rfl

/-- The family is built from the continuous cutoff on the physical window,
so its lower ellipticity index is measurable in the same local sigma algebra. -/
theorem measurable_holderlocal_lambdaSq (nu : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d)
    {s : ℝ} (hs : 0 < s) {q : MultiscaleExponent} (hq : q.IsAdmissible) :
    @Measurable (ShellSequence d) ℝ (Shell.lowerSigma m (openCube z ((3 : ℝ) ^ (m + 2)))) _
      (fun ω => lambdaSq (originCube d (m + 2)) s q (holderlocalCoeffFamily nu m z ω)) := by
  let U := openCube z ((3 : ℝ) ^ (m + 2))
  let Q := originCube d (m + 2)
  let : CompactSpace (closure U) := isCompact_iff_compactSpace.1
    (CutoffRegularity.localDepth_isCompact_closure (m + 2) z)
  let : MeasurableSpace (ShellSequence d) := Shell.lowerSigma m U
  have hz : z ∈ U := by
    change z ∈ openCube z ((3 : ℝ) ^ (m + 2))
    rw [Classical.openCube_eq_supBall _ (by positivity)]
    exact Metric.mem_ball_self (by positivity)
  let toCutoff : ShellSequence d → HolderlocalSkewMap U :=
    fun ω => ⟨localCutoff U m ω, localCutoff_skew U m ω⟩
  have hcut : Measurable toCutoff := (measurable_localCutoff ⟨z, hz⟩ m).subtype_mk
  have hlp : Continuous (centeredSkewSubtype z (m + 2)) := continuous_centeredSkewSubtype z (m + 2)
  have hlam := (continuous_cutoffLinfFull_multiscale Q nu hs 0 q q hq hq).2.1
  have hobs : Continuous (fun κ : HolderlocalSkewMap U =>
      lambdaSq Q s q (cutoffLinfFullTriadicFamily Q nu (centeredSkewSubtype z (m + 2) κ))) :=
    hlam.comp hlp
  exact hobs.measurable.comp hcut

/-- The factor `L_U` in sections/04-fixed-cutoff.tex:674. -/
@[expose] noncomputable def holderlocalInverseEllipticity (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d) (ω : ShellSequence d) : ℝ :=
  (effectiveDiffusivity P hP m nu : ℝ) *
    (lambdaSq (originCube d (m + 2)) (1 / 4) (.finite 2) (holderlocalCoeffFamily nu m z ω))⁻¹

/-- The energy prefactor of sections/04-fixed-cutoff.tex:676. -/
@[expose] noncomputable def holderlocalEnergyPrefactor (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C Creg : ℝ) (m : ℤ) (z : Vec d) (ω : ShellSequence d) : ℝ≥0∞ :=
  ENNReal.ofReal (C * Real.sqrt (holderlocalInverseEllipticity hP nu m z ω)) *
    holderTileDepthFactor hP nu Creg m z ω

/-- The forcing prefactor of sections/04-fixed-cutoff.tex:676. -/
@[expose] noncomputable def holderlocalForcingPrefactor (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C Creg : ℝ) (m : ℤ) (z : Vec d) (ω : ShellSequence d) : ℝ≥0∞ :=
  ENNReal.ofReal (C * (1 + holderlocalInverseEllipticity hP nu m z ω)) *
    holderTileDepthFactor hP nu Creg m z ω

theorem holderlocalInverseEllipticity_pos (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (m : ℤ) (z : Vec d) (ω : ShellSequence d) :
    0 < holderlocalInverseEllipticity hP nu m z ω :=
  mul_pos (effectiveDiffusivity P hP m nu).2
    (inv_pos.mpr (lambdaSq_finite_pos _ _ (by norm_num) (by norm_num)))

/-- Both prefactors use only the shell evaluations through scale `m`
in the larger cube. -/
theorem measurable_holderlocalPrefactors (hP : ShellLaw d gamma cstar P)
    (nu : {v : ℝ // 0 < v}) (C : ℝ) {Creg : ℝ} (hC : 0 ≤ Creg)
    (hβ : Creg * Real.sqrt gamma < 1) (m : ℤ) (z : Vec d) :
    let J := Shell.lowerSigma m (openCube z ((3 : ℝ) ^ (m + 2)))
    @Measurable (ShellSequence d) ℝ≥0∞ J _ (holderlocalEnergyPrefactor hP nu C Creg m z) ∧
      @Measurable (ShellSequence d) ℝ≥0∞ J _ (holderlocalForcingPrefactor hP nu C Creg m z) := by
  intro J
  let : MeasurableSpace (ShellSequence d) := J
  have hp := measurable_holderTileDepthFactor hP nu hC hβ m z
  have hL : Measurable (holderlocalInverseEllipticity hP nu m z) :=
    measurable_const.mul (measurable_holderlocal_lambdaSq nu m z (by norm_num :
      (0 : ℝ) < 1 / 4) (q := .finite 2) (by norm_num [MultiscaleExponent.IsAdmissible])).inv
  exact ⟨(measurable_const.mul hL.sqrt).ennreal_ofReal.mul hp,
    (measurable_const.mul (measurable_const.add hL)).ennreal_ofReal.mul hp⟩

end SpontaneousStochasticity.Holderlocal
