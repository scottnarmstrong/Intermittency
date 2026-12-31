module

public import SpontaneousStochasticity.Bilinear.SampleEnergy
public import SpontaneousStochasticity.Bilinear.CellScale
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Annealed pairing in the coarse-cell branch -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal

private theorem coarse_viscosity_factor {κ₁ ν : ℝ} (hκ₁ : 0 < κ₁)
    (hν : 0 < ν) (hν₁ : ν ≤ 1) (M : ℤ)
    (hcoarse : M - (M - ⌊(κ₁ / 4) * Real.logb 3 ν⁻¹⌋) < 6) :
    1 ≤ 27 * ν ^ (κ₁ / 8) := by
  have hlo := (bilinear_cellScale_bounds hκ₁ hν hν₁ M).2.2.2 hcoarse
  have hk : 0 ≤ κ₁ / 8 := div_nonneg hκ₁.le (by norm_num)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) _)
    hlo.le hk
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)] at hpow
  have hexp : (-6 / (κ₁ / 4)) * (κ₁ / 8) = (-3 : ℝ) := by
    field_simp [hκ₁.ne']
    ring
  have hcast : (-3 : ℝ) = ((-3 : ℤ) : ℝ) := by norm_num
  rw [hexp, hcast, Real.rpow_intCast] at hpow
  norm_num at hpow
  linarith only [hpow]

/-- In the coarse branch the sample Cauchy–Schwarz bound implies the target
power of viscosity with the exponent from sections/06-rate.tex:326–348. -/
theorem bilinear_coarse_case {d : ℕ} [NeZero d] {γ κ₁ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (P : ProbabilityMeasure (ShellSequence d))
    (hκ₁ : 0 < κ₁) (M : ℕ) (ν lam : Ioi (0 : ℝ)) (hν₁ : (ν : ℝ) ≤ 1)
    (hcoarse : (M : ℤ) - ((M : ℤ) - ⌊(κ₁ / 4) * Real.logb 3 (ν : ℝ)⁻¹⌋) < 6)
    (f g : ScalarL2 (openCube (0 : Vec d) ((3 : ℝ) ^ M)))
    (hf : MemLp f ∞ (volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ M))))
    (hg : MemLp g ∞ (volume.restrict (openCube (0 : Vec d) ((3 : ℝ) ^ M)))) :
    let r := (3 : ℝ) ^ M
    let Q := openCube (0 : Vec d) r
    let R := fun (j : ShellSequence d) h =>
      killedResolventOnSamples hγ j 0 r ν.property lam.property.le h
    (∫⁻ j, ENNReal.ofReal |(ν : ℝ) *
      inner ℝ (gradient (R (ShellField.negateSequence j) g)) (gradient (R j f))|
        ∂P.toMeasure) ≤
      ENNReal.ofReal ((27 * ((volume Q).toReal / (4 * lam : ℝ))) * (ν : ℝ) ^ (κ₁ / 8) *
        (eLpNorm f ∞ (volume.restrict Q)).toReal *
        (eLpNorm g ∞ (volume.restrict Q)).toReal) := by
  intro r Q R
  let A := (volume Q).toReal / (4 * lam : ℝ)
  let F := (eLpNorm f ∞ (volume.restrict Q)).toReal
  let G := (eLpNorm g ∞ (volume.restrict Q)).toReal
  have hA : 0 ≤ A :=
    div_nonneg ENNReal.toReal_nonneg (mul_nonneg (by norm_num) lam.property.le)
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  have hr : 0 < r := pow_pos (by norm_num) _
  have hbound (j : ShellSequence d) :
      |(ν : ℝ) * inner ℝ (gradient (R (ShellField.negateSequence j) g)) (gradient (R j f))|
        ≤ A * F * G := by
    by_cases hj : j ∈ OmegaReg d γ
    · let jreg : OmegaReg d γ := ⟨j, hj⟩
      have hn : ShellField.negateSequence j ∈ OmegaReg d γ := (killedNegateSample jreg).property
      simpa only [R, killedResolventOnSamples, dite_eq_left hj, dite_eq_left hn,
        killedNegateSample, jreg, A, F, G] using
        bilinear_sample_pairing_le hγ jreg 0 hr ν lam f g hf hg
    · simpa only [R, killedResolventOnSamples, dite_eq_right hj, map_zero, inner_zero_right,
        mul_zero, abs_zero] using mul_nonneg (mul_nonneg hA hF) hG
  refine (lintegral_mono fun j => ENNReal.ofReal_le_ofReal (hbound j)).trans ?_
  rw [lintegral_const, measure_univ, mul_one]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_right (coarse_viscosity_factor hκ₁ ν.property hν₁ M hcoarse)
    (mul_nonneg (mul_nonneg hA hF) hG)
  change A * F * G ≤ 27 * A * (ν : ℝ) ^ (κ₁ / 8) * F * G
  convert h using 1 <;> ring

end SpontaneousStochasticity.Bilinear
