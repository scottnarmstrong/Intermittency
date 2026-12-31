module

public import SpontaneousStochasticity.Reinsert.Close.FirstOscillationMoment
import SpontaneousStochasticity.Reinsert.Pair.CenteredScalar
import SpontaneousStochasticity.Dirmean.LocalPairing
import SpontaneousStochasticity.Resolvent.Killed.Variational

/-! # The oscillation moment modulo a random additive constant -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization MeasureTheory FractionalNecas Algsuperdiff.Section4.Support
open scoped ENNReal

/-- A measurable scalar representative of the same gradient suffices
for the oscillation moment of a potential. -/
theorem reinsertion_radial_oscillation_moment_of_gradient {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} (p : ℝ≥0∞) (hp : 1 ≤ p) (m : ℤ) (z : Vec d) :
    let r := (3 : ℝ) ^ (m + 2)
    let Q := openCube z ((3 : ℝ) ^ (m + 3))
    let U := openCube z r
    let η := necasCubeMeasure z r
    ∀ (w w' : Ω → H1Function Q),
      (@AEMeasurable _ _ (borel _) _ (fun ω => (w' ω).toScalarL2) μ) →
      (∀ᵐ ω ∂μ, (w' ω).grad =ᵐ[volumeMeasureOn Q] (w ω).grad) →
    ∀ (N b : Ω → ℝ≥0∞) (κ : ℝ≥0∞), κ < ∞ → MemLp N p μ → MemLp b p μ →
      (∀ᵐ ω ∂μ, (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ *
        eLpNorm (fun x => (w ω).toFun x - volumeAverage U (w ω).toFun) 2 η ≤ κ * (N ω + b ω)) →
    let O (ω : Ω) := (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation U (w ω).toFun
    MemLp O p μ ∧ eLpNorm O p μ ≤ κ * (eLpNorm N p μ + eLpNorm b p μ) := by
  intro r Q U η w w' hw'm heq N b κ hκ hNp hB hpoint O
  have hQ := Resolvent.killed_openCube_domain z ((3 : ℝ) ^ (m + 3))
  have hU := Resolvent.killed_openCube_domain z r
  have hUQ : U ⊆ Q := Dirmean.dirichlet_openCube_mono z (by omega)
  let : IsFiniteMeasure (volumeMeasureOn Q) := hQ.isFiniteMeasure_restrict_volume
  have hv (r : ℝ) (hr : 0 < r) : (volume (openCube z r)).toReal ≠ 0 := by
    rw [Classical.volume_openCube_side z hr, ENNReal.toReal_ofReal (by positivity)]
    positivity
  let wc (ω : Ω) := (w ω).subAverage
  have hwcm := reinsertion_centered_scalar_aemeasurable hQ (hv _ (by positivity)) w' w hw'm heq
  have hosc (ω : Ω) : Classical.normalizedCubeOscillation U (wc ω).toFun =
      Classical.normalizedCubeOscillation U (w ω).toFun :=
    reinsertion_centered_oscillation_restrict hU hUQ (hv _ (by positivity)) (w ω)
  have hpoint' : ∀ᵐ ω ∂μ, (ENNReal.ofReal ((3 : ℝ) ^ m))⁻¹ *
      eLpNorm (fun x => (wc ω).toFun x - volumeAverage U (wc ω).toFun) 2
        (necasCubeMeasure z ((3 : ℝ) ^ (m + 2))) ≤ κ * (N ω + b ω) := by
    filter_upwards [hpoint] with ω hω
    have he := reinsertion_centered_values_ae_eq hU
      ((wc ω).restrict hU.isOpen hUQ) ((w ω).restrict hU.isOpen hUQ)
      (Filter.Eventually.of_forall ((w ω).grad_subAverage)) (hv _ (by positivity))
    have he' : (fun x => (wc ω).toFun x - volumeAverage U (wc ω).toFun) =ᵐ[
        necasCubeMeasure z ((3 : ℝ) ^ (m + 2))]
        (fun x => (w ω).toFun x - volumeAverage U (w ω).toFun) := by
      rw [necas_cube_measure_eq_restrict z (by positivity : 0 < (3 : ℝ) ^ (m + 2))]
      exact Measure.ae_smul_measure he _
    exact (mul_le_mul_right (eLpNorm_congr_ae (p := 2) he').le _).trans hω
  obtain ⟨hOp, hOn⟩ := reinsertion_radial_oscillation_moment p hp m z wc hwcm
    N b κ hκ hNp hB hpoint'
  have heO : (fun ω => (3 : ℝ) ^ (-m) * Classical.normalizedCubeOscillation U (wc ω).toFun) = O :=
    funext fun ω => congrArg ((3 : ℝ) ^ (-m) * ·) (hosc ω)
  rw [heO] at hOp hOn
  exact ⟨hOp, hOn⟩

end SpontaneousStochasticity.Reinsert
