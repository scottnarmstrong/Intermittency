module

public import SpontaneousStochasticity.Viscous.Kernel.Barrier
public import SpontaneousStochasticity.Viscous.Tail.Analytic
public import SpontaneousStochasticity.Viscous.Tail.Budget
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.WholeSpace.Process
import Algsuperdiff.Process.Kernel.OnePointExhaustionTail
import SpontaneousStochasticity.Viscous.Kernel.Identification

/-!
# Compactified viscous process

The live kernel inherits the analytic tail by testing against the indicator
of the complement of the amplified ball. The exhaustion metric then gives
a continuous process, and live conservativity prevents exit to infinity.

Adapted from the Superdiffusion library: `Algsuperdiff/Section5/Field/ExhaustionTailInput.lean`
(indicator test and tail assembly).
-/

public section

namespace SpontaneousStochasticity.Viscous

open Algsuperdiff.Section5.Field
open DivergenceFormProcess.Form
open Homogenization MarkovProcess MarkovProcess.Semigroup MeasureTheory ProbabilityTheory Set
open MarkovProcess.SubMarkovKernelSemigroup
open scoped ENNReal NNReal

noncomputable section

variable {d : ℕ} [NeZero d] {gamma : ℝ} (hgamma : 0 < gamma ∧ gamma ≤ (1 : ℝ) / 32)
  (j : OmegaReg d gamma) (nu : {v : ℝ // 0 < v}) (hd : 2 ≤ d)

/-- The normalized resolvent potential outside the amplified live ball is
bounded by the coefficient-dependent analytic tail profile. -/
theorem viscous_liveTail (mu : PositiveShift) (hmu : 1 ≤ (mu : ℝ))
    (x : Vec d) (r : ℝ) (hr : 0 < r) :
    ENNReal.ofReal (mu : ℝ) *
        (viscousC0BarrierData hgamma j nu hd).resolvent.kernelSemigroup.resolventPotential
          (mu : ℝ) x (Metric.ball x (streamExhaustionAmp x r))ᶜ ≤
      ENNReal.ofReal (viscousTailProfile (viscousExhaustionScale hgamma j nu)
        (viscousExhaustionAmplitude hgamma j nu) (mu : ℝ) (Real.sqrt (mu : ℝ) * r)) := by
  let R := (viscousC0BarrierData hgamma j nu hd).resolvent
  let ar := streamExhaustionAmp x r
  let S := (Metric.ball x ar)ᶜ
  let f : Vec d → ℝ := S.indicator (fun _ ↦ 1)
  have hS : MeasurableSet S := Metric.isOpen_ball.measurableSet.compl
  have hf : Measurable f := measurable_const.indicator hS
  have hf0 : ∀ z, 0 ≤ f z := fun z ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hf1 (z : Vec d) : |f z| ≤ 1 := by
    rw [abs_of_nonneg (hf0 z)]
    exact indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
  have hzero (z : Vec d) (hz : z ∈ euclideanBall x ar) : f z = 0 :=
    indicator_of_notMem
      (show z ∉ S from fun hn ↦ hn
        (euclideanBall_subset_metricBall (streamExhaustionAmp_pos hr) hz)) _
  have hofReal : (fun z ↦ ENNReal.ofReal (f z)) = S.indicator 1 := by
    change (fun z ↦ ENNReal.ofReal (S.indicator (fun _ ↦ 1) z)) =
      S.indicator (fun _ ↦ 1)
    simpa only [ENNReal.ofReal_one] using
      (Set.comp_indicator_const (s := S) (1 : ℝ) ENNReal.ofReal ENNReal.ofReal_zero)
  have hpotential : R.kernelSemigroup.kernelResolvent (mu : ℝ) (S.indicator 1) x =
      R.kernelSemigroup.resolventPotential (mu : ℝ) x S := by
    rw [← R.kernelSemigroup.lintegral_resolventPotential (mu : ℝ)
      (measurable_one.indicator hS) x, lintegral_indicator_one hS]
  have hid := (viscous_kernel_identification hgamma j nu hd).2 mu hf hf0 hf1 x
  change ENNReal.ofReal (mu : ℝ) * R.kernelSemigroup.resolventPotential (mu : ℝ) x S ≤ _
  rw [← hpotential, ← hofReal, hid]
  exact viscous_analyticTail hgamma j nu hd mu hmu hf hf0 hf1 x r hr hzero

/-- The reciprocal-norm exhaustion and the viscous tail profile supply the
compactified resolvent-tail input with time exponent three halves. -/
@[expose] def viscousExhaustionTailInput :
    WholeSpaceVariableExhaustionResolventTailInput (viscousC0BarrierData hgamma j nu hd).resolvent where
  rho := streamExhaustionRho
  continuous_rho := continuous_streamExhaustionRho
  rho_pos := streamExhaustionRho_pos
  lipschitz_rho := lipschitzWith_streamExhaustionRho
  isCompact_superlevel := fun _ hε ↦ isCompact_streamExhaustionRho_superlevel hε
  rho_le_one := streamExhaustionRho_le_one
  phi := viscousTailProfile (viscousExhaustionScale hgamma j nu)
    (viscousExhaustionAmplitude hgamma j nu)
  phi_nonneg := viscousTailProfile_nonneg (viscousExhaustionAmplitude_pos hgamma j nu).le
  hasTail := by
    intro mu hmu
    exact Algsuperdiff.Process.PositiveC0ContractiveResolvent.hasResolventTail_onePoint_of_amplified
      (viscousC0BarrierData hgamma j nu hd).resolvent
      (viscous_kernel_identification hgamma j nu hd).1
      streamExhaustionRho continuous_streamExhaustionRho streamExhaustionRho_pos
      lipschitzWith_streamExhaustionRho
      (fun _ hε ↦ isCompact_streamExhaustionRho_superlevel hε)
      streamExhaustionAmp (fun _ _ _ ↦ streamExhaustionAmp_le_dist)
      (viscous_liveTail hgamma j nu hd mu hmu)
  cutoff := viscousTailCutoff (viscousExhaustionScale hgamma j nu)
  cutoff_nonneg := viscousTailCutoff_nonneg (zero_le_one.trans (one_le_viscousExhaustionScale hgamma j nu))
  budget := viscousTailBudget (viscousExhaustionAmplitude hgamma j nu)
  budget_nonneg := viscousTailBudget_nonneg _
  integral_le := fun mu _ ↦ viscousTail_integral_le
    (zero_le_one.trans (one_le_viscousExhaustionScale hgamma j nu))
    (viscousExhaustionAmplitude_pos hgamma j nu).le (mu : ℝ)
  timeExponent := 3 / 2
  one_lt_timeExponent := by norm_num
  timeExponent_le_two := by norm_num
  cutoffGrowth := (25 * viscousExhaustionScale hgamma j nu) ^ 12
  cutoffGrowth_nonneg := pow_nonneg
    (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_viscousExhaustionScale hgamma j nu))) _
  cutoff_pow_le := fun _ hmu ↦ viscousTailCutoff_pow_le
    (zero_le_one.trans (one_le_viscousExhaustionScale hgamma j nu)) hmu

/-- The exhaustion metric and Kolmogorov regularity for the viscous resolvent. -/
@[expose] def viscousOnePointRegular : (viscousC0BarrierData hgamma j nu hd).resolvent.OnePointRegular :=
  (viscousExhaustionTailInput hgamma j nu hd).toOnePointRegular

theorem viscousOnePointRegular_eq :
    viscousOnePointRegular hgamma j nu hd =
      (viscousExhaustionTailInput hgamma j nu hd).toOnePointRegular :=
  rfl

/-- The canonical continuous process for the viscous coefficient on the
one-point compactification. -/
@[expose] def viscousOnePointProcess :
    let hreg := viscousOnePointRegular hgamma j nu hd
    letI := hreg.metricSpace
    letI := hreg.completeSpace
    Kernel (OnePoint (Vec d)) (ContinuousPath (OnePoint (Vec d))) :=
  onePointProcess (viscousOnePointRegular hgamma j nu hd)

theorem viscousOnePointProcess_eq :
    viscousOnePointProcess hgamma j nu hd =
      onePointProcess (viscousOnePointRegular hgamma j nu hd) :=
  rfl

/-- The viscous path kernel is Markov and realizes the finite-dimensional
laws of the compactified resolvent semigroup. -/
theorem viscousOnePointProcess_spec :
    let hreg := viscousOnePointRegular hgamma j nu hd
    letI := hreg.metricSpace
    letI := hreg.completeSpace
    IsMarkovKernel (viscousOnePointProcess hgamma j nu hd) ∧
      ∀ I : Finset NNReal,
        (viscousOnePointProcess hgamma j nu hd).map (ContinuousPath.finsetEvaluation I) =
          finiteSetKernel (viscousC0BarrierData hgamma j nu hd).resolvent.onePointKernelSemigroup I :=
  onePointProcess_spec (viscousOnePointRegular hgamma j nu hd)

/-- From every live starting point the viscous path stays in the live carrier
for all finite times almost surely. -/
theorem viscousOnePointProcess_ae_stays_live (x : Vec d) :
    let hreg := viscousOnePointRegular hgamma j nu hd
    letI := hreg.metricSpace
    letI := hreg.completeSpace
    ∀ᵐ omega ∂viscousOnePointProcess hgamma j nu hd (x : OnePoint (Vec d)),
      ContinuousPath.exitTime (Set.range ((↑) : Vec d → OnePoint (Vec d))) omega = ⊤ :=
  onePointProcess_ae_stays_live (viscousOnePointRegular hgamma j nu hd)
    (viscous_kernel_identification hgamma j nu hd).1 x

end

end SpontaneousStochasticity.Viscous
