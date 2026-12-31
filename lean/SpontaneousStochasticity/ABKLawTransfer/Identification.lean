module

public import SpontaneousStochasticity.ABKLawTransfer.Occupation
public import SpontaneousStochasticity.Frozen.Defs.IsViscousPathFamily
import SpontaneousStochasticity.ABKLawTransfer.Discount
import SpontaneousStochasticity.Viscous.Tests.Uniqueness
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.ExitMeanValueIdentificationGreen

/-!
# Identification by the killed path tests

The descended ABK family satisfies the same Dirichlet characterization as
the positive-viscosity SS family. The uniqueness theorem iterates the killed
resolvents, exhausts the whole space, and separates the path laws.
-/

public section

namespace SpontaneousStochasticity.ABKLawTransfer

open Algsuperdiff.Section3 Algsuperdiff.Section5.Field
open DivergenceFormProcess.Form Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory Set
open SpontaneousStochasticity.Viscous
open scoped BoundedContinuousFunction ENNReal

noncomputable section

variable {d : ℕ} [NeZero d] (M : ABKModel d) (omega : FullSample d M.gamma)
  (hg : 0 < M.gamma ∧ M.gamma ≤ (1 : ℝ) / 32)
  (hregular : omega.1.1 ∈ OmegaReg d M.gamma)
  {L : Vec d → PathLaw d}
  (hL : IsViscousPathFamily hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ L)

omit [NeZero d] in
private theorem abk_datum_off_cube (z : Vec d) (r : ℝ) (f : openCube z r →ᵇ ℝ) :
    ∀ y ∉ openCube z r, extendCubeDatum (openCube z r) f y = 0 := by
  intro y hy
  rw [extendCubeDatum_apply, dite_eq_right hy]

include hL in
/-- At every start within the cube, the ABK and SS occupations agree at zero
discount for signed bounded continuous cube data. -/
theorem abk_zero_occupation_eq_viscous (z : Vec d) {r : ℝ} (hr : 0 < r)
    (f : openCube z r →ᵇ ℝ) {x : Vec d} (hx : x ∈ openCube z r) :
    (∫ w, cubeOccupation (openCube z r) 0 f w ∂(abkLivePathLaw M omega x).toMeasure) =
      ∫ w, cubeOccupation (openCube z r) 0 f w ∂(L x).toMeasure :=
  (viscousCubeRep_eq_abk_occupation M omega hg hregular z hr 0 le_rfl
    (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f)
    (abk_datum_off_cube z r f) hx).symm.trans
    (viscousCubeRep_eq_competitor_occupation M.shellPrefix.dimension hL z hr 0 le_rfl f hx)

/-- The descended ABK law has the same killed Dirichlet characterization as
the canonical viscous law on each regular full sample. -/
theorem abkLivePathLaw_isViscousPathFamily :
    IsViscousPathFamily hg ⟨omega.1.1, hregular⟩ ⟨M.nu, M.nu_pos⟩ (abkLivePathLaw M omega) := by
  let j : OmegaReg d M.gamma := ⟨omega.1.1, hregular⟩
  let nu : {v : ℝ // 0 < v} := ⟨M.nu, M.nu_pos⟩
  let hd := M.shellPrefix.dimension
  refine ⟨⟨_, abkLivePathLaw_isStrongMarkov M omega⟩, fun z r hr => ⟨fun x hx => ?_, ?_⟩⟩
  · exact abkLivePathLaw_lintegral_exitTime_lt_top M omega hg hregular z hr hx
  · intro lam hlam f
    let Q := openCube z r
    let V := viscousCubeRep hg j nu hd z hr lam hlam (extendCubeDatum Q f)
      (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f)
    let v : C(closure Q, ℝ) := V.comp ⟨Subtype.val, continuous_subtype_val⟩
    obtain ⟨hV₀, u, hu, hweak⟩ := viscousCubeRep_spec hg j nu hd z hr lam hlam
      (extendCubeDatum Q f) (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f)
    refine ⟨u, v, fun x hx => hV₀ x hx, ?_, ?_, fun x hx => ?_⟩
    · filter_upwards [hu] with x hx _
      exact hx
    · rw [funext (viscousAnalyticData_a hg j nu hd)] at hweak
      refine IsScalarForcedWeakSolution.congr_datum hweak ?_
      filter_upwards with x
      rw [extendCubeDatum_apply]
    · change V x = _
      have hocc : V x = ∫ w, cubeOccupation Q lam f w
          ∂(abkLivePathLaw M omega x).toMeasure := by
        rcases hlam.eq_or_lt with hzero | hpos
        · subst lam
          exact viscousCubeRep_eq_abk_occupation M omega hg hregular z hr 0 le_rfl
            (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f)
            (abk_datum_off_cube z r f) hx
        · exact viscousCubeRep_eq_abk_pos_of_zero M omega hg hregular z hr ⟨lam, hpos⟩
            (measurable_extendCubeDatum z r f) (abs_extendCubeDatum_le_norm z r f)
            (abk_datum_off_cube z r f) hx
      rw [hocc]
      apply integral_congr_ae
      filter_upwards with w
      simp only [Q, cubeOccupation, occupationIntegral, extendCubeDatum_apply]

include hL in
/-- Equality as families of Euclidean path laws, at every starting point. -/
theorem abkLivePathLaw_eq_viscous : abkLivePathLaw M omega = L :=
  isViscousPathFamily_unique M.shellPrefix.dimension
    (abkLivePathLaw_isViscousPathFamily M omega hg hregular) hL

include hL in
/-- At every live start, the compactified image of the SS law is the native ABK process. -/
theorem viscousPathLaw_map_eq_streamProcess (x : Vec d) :
    let hreg := (streamExhaustionTailInput M omega).toOnePointRegular
    letI := hreg.metricSpace
    letI := hreg.completeSpace
    (L x).toMeasure.map livePath = streamProcess M omega (x : OnePoint (Vec d)) := by
  rw [← abkLivePathLaw_eq_viscous M omega hg hregular hL]
  exact abkLivePathLaw_map_livePath M omega x

end

end SpontaneousStochasticity.ABKLawTransfer
