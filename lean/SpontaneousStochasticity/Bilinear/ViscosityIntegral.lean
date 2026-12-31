module

public import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import SpontaneousStochasticity.Diffres.Viscosity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Integrating the signed resolvent derivative -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal Interval

variable {d : ℕ} [NeZero d] {γ : ℝ}

/-- The gradient pairing divided by the viscosity weight in the FTC is
jointly measurable on the full shell space. -/
theorem bilinear_viscosity_integrand_measurable
    (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ)
    (lam : Ioi (0 : ℝ)) (f g : ScalarL2 (openCube z r)) :
    Measurable (fun p : ShellSequence d × ℝ =>
      if ht : 0 < p.2 then
        ENNReal.ofReal |inner ℝ
          (gradient (killedResolventOnSamples hγ (ShellField.negateSequence p.1) z r
            ht lam.property.le g))
          (gradient (killedResolventOnSamples hγ p.1 z r ht lam.property.le f))|
      else 0) := by
  let S : Set (ShellSequence d × ℝ) := Prod.snd ⁻¹' Ioi 0
  let _ : DecidablePred (· ∈ S) := by
    change DecidablePred (fun p : ShellSequence d × ℝ => 0 < p.2)
    infer_instance
  have hS : MeasurableSet S := measurable_snd measurableSet_Ioi
  let V (p : S) : Ioi (0 : ℝ) := ⟨p.1.2, p.property⟩
  have hV : Measurable V := (measurable_snd.comp measurable_subtype_coe).subtype_mk
  have hJ : Measurable (fun p : S => p.1.1) := measurable_fst.comp measurable_subtype_coe
  have hR := killedResolventOnSamples_measurable hγ z r lam.property.le
  have hf := hR.comp (hJ.prodMk (hV.prodMk (measurable_const (a := f))))
  have hg := hR.comp ((ShellField.measurable_negateSequence.comp hJ).prodMk
    (hV.prodMk (measurable_const (a := g))))
  exact Measurable.dite
    (ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((continuous_inner (𝕜 := ℝ)).measurable.comp
        ((gradient.continuous.measurable.comp hg).prodMk
          (gradient.continuous.measurable.comp hf)))))
    measurable_const hS

/-- On the regularity event the resolvent difference is bounded by the
positive-viscosity integral of the absolute gradient pairing. The interval
integral is finite on every compact subinterval of positive viscosities. -/
theorem bilinear_viscosity_integral_on_OmegaReg
    (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ)
    (lam : Ioi (0 : ℝ)) (f g : ScalarL2 (openCube z r)) (j : OmegaReg d γ)
    (μ ν : Ioi (0 : ℝ)) (hμν : (μ : ℝ) ≤ ν) :
    let R := fun (t : Ioi (0 : ℝ)) =>
      killedResolvent hγ j z r t.property lam.property.le f
    let D := fun t : ℝ => if ht : 0 < t then
      inner ℝ
        (gradient (killedResolvent hγ (killedNegateSample j) z r ht lam.property.le g))
        (gradient (R ⟨t, ht⟩))
      else 0
    IntervalIntegrable (fun t => |D t|) volume μ ν ∧
      |inner ℝ g (toL2 (R μ) - toL2 (R ν))| ≤ ∫ t in (μ : ℝ)..(ν : ℝ), |D t| := by
  intro R D
  let F (t : ℝ) := if ht : 0 < t then inner ℝ g (toL2 (R ⟨t, ht⟩)) else 0
  have hvis := Diffres.killedResolvent_viscosity hγ j z r lam.property f g
  have hpos : [[(μ : ℝ), (ν : ℝ)]] ⊆ Ioi 0 := by
    rw [uIcc_of_le hμν]
    exact fun _ ht => μ.property.trans_le ht.1
  have hD (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt F (-D t) t := by
    have ht' : 0 < t := ht
    simpa only [D, dite_eq_left ht'] using (hvis.2 t ht').1
  have hc : ContinuousOn (fun t => -D t) (Ioi 0) := by
    apply (hvis.1.continuousOn_deriv_of_isOpen isOpen_Ioi (by norm_num)).congr
    exact fun t ht => (hD t ht).deriv.symm
  have hi : IntervalIntegrable (fun t => -D t) volume μ ν :=
    (hc.mono hpos).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hD t (hpos ht)) hi
  have hbound := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun t => -D t) hμν
  rw [hFTC] at hbound
  simp only [Real.norm_eq_abs, abs_neg] at hbound
  refine ⟨?_, ?_⟩
  · simpa only [Real.norm_eq_abs, abs_neg] using hi.norm
  · have hμ : 0 < (μ : ℝ) := μ.property
    have hν : 0 < (ν : ℝ) := ν.property
    rw [inner_sub_right, abs_sub_comm]
    simpa only [F, dite_eq_left hμ, dite_eq_left hν] using hbound

end SpontaneousStochasticity.Bilinear
