module

public import SpontaneousStochasticity.Bilinear.ViscosityIntegral
public import SpontaneousStochasticity.Frozen.Defs.ShellLaw
import SpontaneousStochasticity.Diffres.Viscosity
import Mathlib.MeasureTheory.Measure.Prod

/-! # Averaging the viscosity integral -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal Interval

/-- Integrate the sample inequality on the common regularity event, then
interchange the nonnegative viscosity and sample integrals
(sections/06-rate.tex:403–409). -/
theorem bilinear_annealed_integral_le {d : ℕ} [NeZero d] {γ cstar : ℝ}
    (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    (hP : ShellLaw d γ cstar P) (M : ℕ) (lam : Ioi (0 : ℝ))
    (f g : ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ M)))
    (μ ν : Ioi (0 : ℝ)) (hμν : (μ : ℝ) ≤ ν) :
    let r := (3 : ℝ) ^ M
    let R := fun (j : ShellSequence d) (t : Ioi (0 : ℝ)) h =>
      killedResolventOnSamples hγ j 0 r t.property lam.property.le h
    let D := fun (j : ShellSequence d) (t : ℝ) =>
      if ht : 0 < t then
        ENNReal.ofReal |inner ℝ
          (gradient (R (ShellField.negateSequence j) ⟨t, ht⟩ g))
          (gradient (R j ⟨t, ht⟩ f))|
      else 0
    (∫⁻ j, ENNReal.ofReal |inner ℝ g (toL2 (R j μ f) - toL2 (R j ν f))| ∂P.toMeasure) ≤
      ∫⁻ t in Ioc (μ : ℝ) (ν : ℝ), ∫⁻ j, D j t ∂P.toMeasure := by
  intro r R D
  obtain ⟨hm, hp, _⟩ := Diffres.killedResolvent_viscosity_on_OmegaReg hγ P hP
  have hfull : ∀ᵐ j ∂P.toMeasure, j ∈ OmegaReg d γ := (mem_ae_iff_prob_eq_one hm).2 hp
  have hD : Measurable (Function.uncurry D) :=
    bilinear_viscosity_integrand_measurable hγ 0 r lam f g
  rw [← lintegral_lintegral_swap (μ := P.toMeasure)
    (ν := volume.restrict (Ioc (μ : ℝ) (ν : ℝ))) hD.aemeasurable]
  apply lintegral_mono_ae
  filter_upwards [hfull] with j hj
  let jreg : OmegaReg d γ := ⟨j, hj⟩
  let Dreg (t : ℝ) := if ht : 0 < t then inner ℝ
      (gradient (killedResolvent hγ (killedNegateSample jreg) 0 r ht lam.property.le g))
      (gradient (killedResolvent hγ jreg 0 r ht lam.property.le f))
    else 0
  have hi := bilinear_viscosity_integral_on_OmegaReg hγ 0 r lam f g jreg μ ν hμν
  have hjneg : ShellField.negateSequence j ∈ OmegaReg d γ := (killedNegateSample jreg).property
  have hR (t : Ioi (0 : ℝ)) (b : ScalarL2 (openCube (0 : Vec d) r)) :
      R j t b = killedResolvent hγ jreg 0 r t.property lam.property.le b := by
    simp only [R, killedResolventOnSamples, dite_eq_left hj, jreg]
  have hRneg (t : Ioi (0 : ℝ)) :
      R (ShellField.negateSequence j) t g =
        killedResolvent hγ (killedNegateSample jreg) 0 r t.property lam.property.le g := by
    simp only [R, killedResolventOnSamples, dite_eq_left hjneg, killedNegateSample, jreg]
  have hEq (t : ℝ) : D j t = ENNReal.ofReal |Dreg t| := by
    by_cases ht : 0 < t
    · simp only [D, Dreg, dite_eq_left ht, hR, hRneg]
    · simp only [D, Dreg, dite_eq_right ht, abs_zero, ENNReal.ofReal_zero]
  rw [hR, hR]
  refine (ENNReal.ofReal_le_ofReal hi.2).trans_eq ?_
  rw [intervalIntegral.integral_of_le hμν]
  rw [ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hμν).mp hi.1)
    (Filter.Eventually.of_forall fun t => abs_nonneg (Dreg t))]
  simp only [hEq, Dreg]

end SpontaneousStochasticity.Bilinear
