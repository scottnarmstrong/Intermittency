module

public import AnomalousScaling.FirstOrder.OneShell12.ConditionalNorm
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Common.SubGaussian.Cond.Law

/-!
# Changing the conditioning in the centred bound

In AZ 13:383–385 each summand is estimated under the σ-algebra omitting its
forcing shell. The datum controlling that estimate is independent of the
lower-shell σ-algebra.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AnomalousScaling.FirstOrder

/-- An independent majorant for the conditional norm at the larger σ-algebra gives
an ordinary moment majorant at the smaller σ-algebra. -/
theorem foCondNorm_le_of_indep_majorant {Ω : Type*} {mΩ G H : MeasurableSpace Ω}
    {μ : @Measure Ω mΩ} [IsProbabilityMeasure μ] (hGH : G ≤ H) (hH : H ≤ mΩ)
    {q : ℝ} (hq : 0 < q) {X Y : Ω → ℝ≥0∞}
    (hY : Measurable[mΩ] Y) (hind : Indep G (MeasurableSpace.comap Y inferInstance) μ)
    (hXY : @foCondNorm Ω mΩ H μ q X ≤ᵐ[μ] Y) :
    @foCondNorm Ω mΩ G μ q X ≤ᵐ[μ] fun _ ↦ (∫⁻ ω, Y ω ^ q ∂μ) ^ (1 / q) := by
  let Z : Ω → ℝ≥0∞ := fun ω ↦ X ω ^ q
  have hmajor : μ⁻[Z | H] ≤ᵐ[μ] fun ω ↦ Y ω ^ q := by
    filter_upwards [hXY] with ω hw
    have hh := ENNReal.rpow_le_rpow hw hq.le
    simpa only [foCondNorm, one_div, ENNReal.rpow_inv_rpow hq.ne'] using hh
  have htower : μ⁻[μ⁻[Z | H] | G] =ᵐ[μ] μ⁻[Z | G] :=
    ae_eq_condLExp (hGH.trans hH) _ Z (measurable_condLExp _ _ _) fun s hs ↦ by
      rw [setLIntegral_condLExp (hGH.trans hH) _ _ hs, setLIntegral_condLExp hH _ _ (hGH s hs)]
  have hindep := AnomalousScaling.SubGaussian.condLExp_comp_of_indep (μ := μ) (m := G)
    (hGH.trans hH) hY hind (f := fun z ↦ z.2 ^ q) (measurable_snd.pow_const q)
  filter_upwards [htower, condLExp_mono (mΩ := G) hmajor, hindep] with ω ht hm hi
  change (μ⁻[Z | G] ω) ^ (1 / q) ≤ _
  rw [← ht]
  exact ENNReal.rpow_le_rpow (hm.trans_eq hi) (one_div_nonneg.mpr hq.le)

end AnomalousScaling.FirstOrder
