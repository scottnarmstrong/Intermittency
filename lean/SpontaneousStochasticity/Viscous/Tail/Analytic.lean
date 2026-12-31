module

public import SpontaneousStochasticity.Viscous.Tail.LocalizedEnvelope
public import SpontaneousStochasticity.Viscous.Tail.Profile
import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.Vanishing

/-! # Uniform analytic minimal-resolvent tail for the viscous coefficient

Adapted from the Superdiffusion library: `Algsuperdiff/Section5/Field/ExhaustionTailInput.lean`,
`Algsuperdiff/Section5/Field/LocalizedTailProfile.lean`
-/

public section

namespace SpontaneousStochasticity.Viscous

open Homogenization MarkovProcess.Semigroup
open DivergenceFormProcess.Decay DivergenceFormProcess.Form
open Algsuperdiff.Section5.Field (streamExhaustionAmp streamExhaustionAmp_pos)
open scoped ENNReal

noncomputable section

variable {d : ℕ} {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v})

/-- The coefficient-dependent cutoff scale of the analytic profile. -/
@[expose] def viscousExhaustionScale : ℝ :=
  viscousTailScale (viscousAgmonDegree d (viscousFreezingDegree gamma))
    (agmonTailRate d nu.1 (viscousAgmonUpperWeight hgamma j nu) (1 / 2))

theorem one_le_viscousExhaustionScale : 1 ≤ viscousExhaustionScale hgamma j nu :=
  le_max_left _ _

variable [NeZero d]

/-- The coefficient-dependent amplitude of the analytic profile. -/
@[expose] def viscousExhaustionAmplitude : ℝ :=
  viscousAgmonAmplitude d nu.1 (viscousAgmonUpperWeight hgamma j nu)
    (viscousAgmonRadiusWeight hgamma j nu)

theorem viscousExhaustionAmplitude_pos : 0 < viscousExhaustionAmplitude hgamma j nu :=
  viscousAgmonAmplitude_pos d nu.2 (viscousAgmonUpperWeight_pos hgamma j nu)
    (viscousAgmonRadiusWeight_pos hgamma j nu)

variable (hd : 2 ≤ d)

/-- The normalized analytic minimal resolvent of a datum in `[0,1]` has a
uniform tail when the datum is zero on the amplified source-free ball. -/
theorem viscous_analyticTail (mu : PositiveShift) (hmu : 1 ≤ (mu : ℝ))
    {f : Vec d → ℝ} (hf : Measurable f) (hf0 : ∀ y, 0 ≤ f y) (hf1 : ∀ y, |f y| ≤ 1)
    (x : Vec d) (r : ℝ) (hr : 0 < r)
    (hzero : ∀ y ∈ euclideanBall x (streamExhaustionAmp x r), f y = 0) :
    ENNReal.ofReal (mu : ℝ) *
        (viscousAnalyticData hgamma j nu hd).analyticMinimalResolvent mu f hf hf1 x ≤
      ENNReal.ofReal (viscousTailProfile (viscousExhaustionScale hgamma j nu)
        (viscousExhaustionAmplitude hgamma j nu) (mu : ℝ) (Real.sqrt (mu : ℝ) * r)) := by
  let A := viscousAnalyticData hgamma j nu hd
  let ar := streamExhaustionAmp x r
  let B := viscousExhaustionScale hgamma j nu
  let C := viscousExhaustionAmplitude hgamma j nu
  let s := Real.sqrt (mu : ℝ) * r
  change ENNReal.ofReal (mu : ℝ) * A.analyticMinimalResolvent mu f hf hf1 x ≤
    ENNReal.ofReal (viscousTailProfile B C (mu : ℝ) s)
  by_cases hcut : s ≤ viscousTailCutoff B (mu : ℝ)
  · rw [viscousTailProfile, ite_eq_left hcut]
    calc
      _ ≤ ENNReal.ofReal (mu : ℝ) * ENNReal.ofReal (1 / (mu : ℝ)) := by
        gcongr
        exact A.analyticMinimalResolvent_le mu hf hf0 zero_le_one hf1 x
      _ = ENNReal.ofReal 1 := by
        rw [← ENNReal.ofReal_mul mu.property.le, mul_one_div_cancel mu.property.ne']
  · have hscale : s ≤ Real.sqrt (mu : ℝ) * ar :=
      mul_le_mul_of_nonneg_left (viscousTail_amp_ge x r) (Real.sqrt_nonneg _)
    have hS : 1 ≤ Real.sqrt (mu : ℝ) * ar :=
      (one_le_viscousTailCutoff (one_le_viscousExhaustionScale hgamma j nu) _).trans
        ((lt_of_not_ge hcut).le.trans hscale)
    have har : 0 < ar := streamExhaustionAmp_pos hr
    have hlocal := A.mul_toReal_analyticMinimalResolvent_le_localizedTail
      (viscousLocalizedSplit hgamma j nu hd) mu hf hf0 hf1 har hzero
    have henv := viscousLocalizedTail_le_envelope hgamma j nu hd mu hmu x har hS
    have hk := agmonTailRate_pos d nu.2 (viscousAgmonUpperWeight_pos hgamma j nu)
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hprofile := viscousTail_envelope_le_profile x hk
      (viscousExhaustionAmplitude_pos hgamma j nu).le hmu hr (lt_of_not_ge hcut)
    have hfinite := A.analyticMinimalResolvent_ne_top mu hf hf0 zero_le_one hf1 x
    rw [← ENNReal.ofReal_toReal hfinite, ← ENNReal.ofReal_mul mu.property.le]
    exact ENNReal.ofReal_le_ofReal (hlocal.trans (henv.trans hprofile))

end

end SpontaneousStochasticity.Viscous
