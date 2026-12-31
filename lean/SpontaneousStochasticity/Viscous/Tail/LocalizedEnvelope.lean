module

public import SpontaneousStochasticity.Viscous.Data.Localized
public import SpontaneousStochasticity.Viscous.Tail.AgmonEnvelope

/-! # Deterministic envelopes for the localized viscous tail

The V1 split bounds control the effective upper coefficient by the logarithm
of a joint spatial and dimensionless scale. The freezing formula controls the
clipped radius by an inverse integer power of the same scale.

Adapted from the Superdiffusion library: `Algsuperdiff/Section5/Field/LocalizedTailEnvelope.lean`,
`Algsuperdiff/Section5/Field/LocalizedTailProfile.lean`
-/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization Homogenization.Book.Ch02 MarkovProcess.Semigroup
open DivergenceFormProcess.Decay DivergenceFormProcess.Form
open Algsuperdiff.Section5.Field (streamLogWeight)

noncomputable section

variable {d : ℕ} {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v})

/-- The ceiling of the exponent in the freezing radius. -/
@[expose] def viscousFreezingDegree (gamma : ℝ) : ℕ := ⌈2 / gamma⌉₊

/-- The coefficient of the logarithmic envelope for the effective upper bound. -/
@[expose] def viscousAgmonUpperWeight : ℝ :=
  Real.sqrt 2 * (nu.1 + viscousLocalBoundConstant hgamma j +
    2 * viscousLocalBoundConstant hgamma j * Real.sqrt nu.1) * (1 + Real.log (1 + d))

theorem viscousAgmonUpperWeight_pos : 0 < viscousAgmonUpperWeight hgamma j nu := by
  have hC := viscousLocalBoundConstant_pos hgamma j
  have hnu := nu.2
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 1 + d from le_add_of_nonneg_right (Nat.cast_nonneg d))
  unfold viscousAgmonUpperWeight
  positivity

/-- The numerator of the inverse-power lower bound for the clipped freezing radius. -/
@[expose] def viscousAgmonRadiusWeight : ℝ :=
  min (1 / 2) ((viscousFreezingAmplitude hgamma j nu / (1 + d)) ^ viscousFreezingDegree gamma)

theorem viscousAgmonRadiusWeight_pos : 0 < viscousAgmonRadiusWeight hgamma j nu := by
  have ha := viscousFreezingAmplitude_pos hgamma j nu
  unfold viscousAgmonRadiusWeight
  exact lt_min (by norm_num) (by positivity)

private theorem euclideanObservation_le (x : Vec d) {r S : ℝ} (hr : 0 ≤ r) (hrS : r ≤ S) :
    1 + euclideanNorm x + r ≤ (1 + d) * (1 + ‖x‖ + S) := by
  have hE := euclideanNorm_le_dimension_mul_norm x
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hx := norm_nonneg x
  have hS := hr.trans hrS
  nlinarith only [hE, hd, hx, hrS, mul_nonneg hd hS]

private theorem effectiveUpper_le (x : Vec d) {mu r S : ℝ} (hmu : 1 ≤ mu)
    (hr : 0 ≤ r) (hrS : r ≤ S) :
    localizedAgmonUpper nu.1 mu (viscousLocalSplitBound hgamma j x r)
        (viscousLocalSplitBound hgamma j x r) ≤
      viscousAgmonUpperWeight hgamma j nu * (1 + Real.log (1 + ‖x‖ + S)) := by
  let D : ℝ := 1 + d
  let Z : ℝ := 1 + ‖x‖ + S
  let W := 1 + Real.log Z
  let H := 1 + Real.log D
  let C := viscousLocalBoundConstant hgamma j
  let U := viscousLocalSplitBound hgamma j x r
  have hC : 0 < C := viscousLocalBoundConstant_pos hgamma j
  have hnu := nu.2
  have hD : 1 ≤ D := le_add_of_nonneg_right (Nat.cast_nonneg d)
  have hZ : 1 ≤ Z := by dsimp only [Z]; linarith only [norm_nonneg x, hr, hrS]
  have hlogD := Real.log_nonneg hD
  have hlogZ := Real.log_nonneg hZ
  have hobs : 0 < 1 + euclideanNorm x + r := by
    linarith only [euclideanNorm_nonneg x, hr]
  have hlog := Real.log_le_log hobs (euclideanObservation_le x hr hrS)
  change Real.log (1 + euclideanNorm x + r) ≤ Real.log (D * Z) at hlog
  rw [Real.log_mul (zero_lt_one.trans_le hD).ne' (zero_lt_one.trans_le hZ).ne'] at hlog
  have hHW : 1 ≤ H * W := by
    dsimp only [H, W]
    nlinarith only [hlogD, hlogZ, mul_nonneg hlogD hlogZ]
  have hU : U ≤ C * (H * W) := by
    apply mul_le_mul_of_nonneg_left _ hC.le
    dsimp only [U, viscousLocalSplitBound, streamLogWeight, H, W]
    nlinarith only [hlog, mul_nonneg hlogD hlogZ]
  have hU0 : 0 ≤ U := viscousLocalSplitBound_nonneg hgamma j x r hr
  have hroot := Real.sqrt_le_sqrt (div_le_self hnu.le hmu)
  have hupper : nu.1 + U + 2 * U * Real.sqrt (nu.1 / mu) ≤
      (nu.1 + C + 2 * C * Real.sqrt nu.1) * (H * W) := by
    have hnuScale := mul_le_mul_of_nonneg_left hHW hnu.le
    rw [mul_one] at hnuScale
    have hfirst := mul_le_mul_of_nonneg_left hroot (show 0 ≤ 2 * U by positivity)
    have hsecond := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hU (show (0 : ℝ) ≤ 2 by norm_num)) (Real.sqrt_nonneg nu.1)
    nlinarith only [hnuScale, hU, hfirst, hsecond]
  unfold localizedAgmonUpper viscousAgmonUpperWeight
  change Real.sqrt 2 * (nu.1 + U + 2 * U * Real.sqrt (nu.1 / mu)) ≤
    Real.sqrt 2 * (nu.1 + C + 2 * C * Real.sqrt nu.1) * H * W
  rw [mul_assoc (Real.sqrt 2 * _), mul_assoc (Real.sqrt 2)]
  exact mul_le_mul_of_nonneg_left hupper (Real.sqrt_nonneg 2)

private theorem freezing_lower (x : Vec d) {S : ℝ} (hS : 0 ≤ S) :
    viscousAgmonRadiusWeight hgamma j nu / (1 + ‖x‖ + S) ^ viscousFreezingDegree gamma ≤
      viscousFreezingRadius hgamma j nu x := by
  let N := viscousFreezingDegree gamma
  let a := viscousFreezingAmplitude hgamma j nu
  let D : ℝ := 1 + d
  let Z : ℝ := 1 + ‖x‖ + S
  let H := 1 + euclideanNorm x
  have hZ : 1 ≤ Z := by dsimp only [Z]; linarith only [norm_nonneg x, hS]
  have hD : 0 < D := by dsimp only [D]; positivity
  have hH : 1 ≤ H := le_add_of_nonneg_right (euclideanNorm_nonneg x)
  have hHpos := zero_lt_one.trans_le hH
  have ha : 0 < a := viscousFreezingAmplitude_pos hgamma j nu
  have haH : a / H ≤ 1 := (div_le_self ha.le hH).trans
    ((viscousFreezingAmplitude_le_half hgamma j nu).trans (by norm_num))
  have hHZ : H ≤ D * Z := by
    simpa only [add_zero] using euclideanObservation_le x (r := 0) le_rfl hS
  have hpow : (a / (D * Z)) ^ N ≤ (a / H) ^ N :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left ha.le hHpos hHZ) N
  calc
    _ ≤ (a / D) ^ N / Z ^ N :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = (a / (D * Z)) ^ N := by rw [← div_pow, div_div]
    _ ≤ (a / H) ^ N := hpow
    _ ≤ _ := by
      change (a / H) ^ N ≤ (a / H) ^ (2 / gamma)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge (div_pos ha hHpos) haH (Nat.le_ceil _)

variable [NeZero d] (hd : 2 ≤ d)

/-- An Agmon envelope with constants independent of the start, radius and shift. -/
theorem viscousLocalizedTail_le_envelope (mu : PositiveShift) (hmu : 1 ≤ (mu : ℝ))
    (x : Vec d) {r : ℝ} (hr : 0 < r) (hS : 1 ≤ Real.sqrt (mu : ℝ) * r) :
    let S := Real.sqrt (mu : ℝ) * r
    let Z : ℝ := 1 + ‖x‖ + S
    let K := viscousAgmonUpperWeight hgamma j nu
    let F := viscousAgmonRadiusWeight hgamma j nu
    (viscousLocalizedSplit hgamma j nu hd).tail mu x r ≤
      viscousAgmonAmplitude d nu.1 K F * Z ^ viscousAgmonDegree d (viscousFreezingDegree gamma) *
        Real.exp (-(agmonTailRate d nu.1 K (1 / 2) * S / (1 + Real.log Z))) := by
  let S := Real.sqrt (mu : ℝ) * r
  let Z : ℝ := 1 + ‖x‖ + S
  let F := viscousAgmonRadiusWeight hgamma j nu
  let N := viscousFreezingDegree gamma
  let U := viscousLocalSplitBound hgamma j x r
  let L := localizedAgmonUpper nu.1 (mu : ℝ) U U
  have hS0 := zero_le_one.trans hS
  have hSZ : S ≤ Z := by dsimp only [Z]; linarith only [norm_nonneg x]
  have hZ : 1 ≤ Z := hS.trans hSZ
  have hroot : 1 ≤ Real.sqrt (mu : ℝ) := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hmu
  have hrS : r ≤ S := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hroot hr.le
  have hF : 0 < F := viscousAgmonRadiusWeight_pos hgamma j nu
  have hFhalf : F ≤ (1 : ℝ) / 2 := min_le_left _ _
  have hfloor : F / Z ^ N ≤ Real.sqrt (mu : ℝ) *
      (viscousLocalizedSplit hgamma j nu hd).clippedFreezingRadius x r := by
    rw [WholeSpaceLocalizedSplitData.clippedFreezingRadius, mul_min_of_nonneg _ _ (Real.sqrt_nonneg _)]
    refine le_min ?_ ?_
    · change _ ≤ Real.sqrt (mu : ℝ) * viscousFreezingRadius hgamma j nu x
      exact (freezing_lower hgamma j nu x hS0).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hroot
          (viscousFreezingRadius_pos hgamma j nu x).le)
    · rw [← mul_div_assoc]
      exact (div_le_self hF.le (one_le_pow₀ hZ)).trans (hFhalf.trans
        (div_le_div_of_nonneg_right hS (by norm_num)))
  have hclip : Real.sqrt (mu : ℝ) *
      (viscousLocalizedSplit hgamma j nu hd).clippedFreezingRadius x r ≤ S / 2 := by
    change _ ≤ (Real.sqrt (mu : ℝ) * r) / 2
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      ((viscousLocalizedSplit hgamma j nu hd).clippedFreezingRadius_le_half x r) (Real.sqrt_nonneg _)
  have hU := viscousLocalSplitBound_nonneg hgamma j x r hr.le
  have hL : 0 < L := localizedAgmonUpper_pos nu.2 hU hU
  unfold WholeSpaceLocalizedSplitData.tail
  simp only [viscousAnalyticData_nu, viscousLocalizedSplit_holderExponent,
    viscousLocalizedSplit_roughBound, viscousLocalizedSplit_smoothDivBound]
  exact viscousAgmonTail_le_envelope d N hd nu.2 (viscousAgmonUpperWeight_pos hgamma j nu)
    hF (hFhalf.trans (by norm_num)) hL hS hSZ hfloor hclip
    (effectiveUpper_le hgamma j nu x hmu hr.le hrS)

end

end SpontaneousStochasticity.Viscous
