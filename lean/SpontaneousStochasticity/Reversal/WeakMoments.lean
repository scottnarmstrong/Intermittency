module

public import SpontaneousStochasticity.Interfaces.Reversal
public import Algsuperdiff.Section5.Support.IntrinsicScale
import SpontaneousStochasticity.Reversal.Mean
import SpontaneousStochasticity.AnnealedMoments.Scale
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # The scale limit and lower semicontinuity of annealed moments -/

public section

namespace SpontaneousStochasticity.Reversal

open Algsuperdiff.Section5.Support
open Filter Homogenization MarkovProcess MeasureTheory
open scoped ENNReal NNReal Topology

/-- The scale in the viscous estimates tends to the prescribed inviscid scale. -/
theorem tendsto_reversal_intrinsicScale {gamma cstar : ℝ} (t : ℝ≥0)
    (hg : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32) (hcstar : 0 < cstar) :
    Tendsto (fun nu : ℝ => intrinsicScale nu cstar gamma (t : ℝ)) (𝓝 0)
      (𝓝 (inviscidSpreadingLength hg hcstar t)) := by
  let a := 2 - gamma
  have ha : 0 < a := by dsimp only [a]; linarith only [hg.2]
  let b := cstar / gamma * (t : ℝ) ^ (2 : ℕ)
  let f (nu : ℝ) := ((nu * (t : ℝ)) ^ a + b) ^ (1 / (2 * a))
  have hf : Continuous f :=
    (((continuous_id.mul continuous_const).rpow_const (fun _ => Or.inr ha.le)).add
      continuous_const).rpow_const (fun _ => Or.inr (by positivity))
  have h0 : f 0 = inviscidSpreadingLength hg hcstar t := by
    have hs : (Real.sqrt (cstar / gamma) * (t : ℝ)) ^ (2 : ℕ) = b := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hcstar.le hg.1.le)]
    rw [show f 0 = b ^ (1 / (2 * a)) by
      simp only [f, zero_mul, Real.zero_rpow ha.ne', zero_add]]
    rw [← hs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inviscidSpreadingLength]
    congr 1
    change (2 : ℝ) * (1 / (2 * a)) = 1 / a
    field_simp
  rw [← h0]
  exact (hf.tendsto 0).congr (fun nu => (AnnealedMoments.intrinsicScale_eq_ss_formula nu cstar gamma t).symm)

/-- Pointwise weak convergence on the whole supplied carrier at a fixed start. -/
theorem tendsto_reversal_viscousPathLaw {d : ℕ} {gamma : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)}
    {A : Set (ShellSequence d)} {hAreg : A ⊆ OmegaReg d gamma}
    {viscous : OmegaReg d gamma → {v : ℝ // 0 < v} → Vec d → PathLaw d}
    {L : A → Vec d → PathLaw d}
    (hL : IsInviscidLimitFamily P viscous A hAreg L) (j : A) (x : Vec d)
    {nu : ℕ → {v : ℝ // 0 < v}} (hnu : Tendsto (fun n => (nu n).1) atTop (𝓝 0)) :
    Tendsto (fun n => viscous ⟨j.1, hAreg j.2⟩ (nu n) x) atTop (𝓝 (L j x)) := by
  let : MetricSpace (ContinuousPath (Vec d)) := TopologicalSpace.metrizableSpaceMetric _
  have hDist : Tendsto (fun n => LevyProkhorov.ofMeasure
      (viscous ⟨j.1, hAreg j.2⟩ (nu n) x)) atTop (𝓝 (LevyProkhorov.ofMeasure (L j x))) := by
    refine Metric.tendsto_nhds.2 fun eps heps => ?_
    obtain ⟨delta, hdelta, h⟩ := hL.2.2.2 j {x} isCompact_singleton eps heps
    filter_upwards [hnu.eventually_lt_const hdelta] with n hn
    exact h (nu n) hn x (Set.mem_singleton x)
  exact LevyProkhorov.continuous_toMeasure_probabilityMeasure.continuousAt.tendsto.comp hDist

/-- Fatou's lemma for nonnegative continuous tests integrated against
pointwise weakly convergent kernels. -/
theorem reversal_lintegral_le_liminf {d : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Measure S) {F : ℕ → S → PathLaw d} {L : S → PathLaw d}
    (hF : ∀ n, @Measurable _ _ inferInstance (borel (PathLaw d)) (F n))
    (hL : ∀ j, Tendsto (fun n => F n j) atTop (𝓝 (L j)))
    {f : ContinuousPath (Vec d) → ℝ} (hf : Continuous f) (hf0 : 0 ≤ f) :
    (∫⁻ j, ∫⁻ w, ENNReal.ofReal (f w) ∂(L j).toMeasure ∂μ) ≤
      liminf (fun n => ∫⁻ j, ∫⁻ w, ENNReal.ofReal (f w) ∂(F n j).toMeasure ∂μ) atTop := by
  have hm (n : ℕ) : Measurable (fun j => ∫⁻ w, ENNReal.ofReal (f w) ∂(F n j).toMeasure) :=
    (Measure.measurable_lintegral hf.measurable.ennreal_ofReal).comp (measurable_reversal_toMeasure (hF n))
  refine (lintegral_mono fun j => ?_).trans (lintegral_liminf_le hm)
  exact lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hf hf0
    (fun _ hU => ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hL j) hU)

end SpontaneousStochasticity.Reversal
