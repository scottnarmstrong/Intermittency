module

public import SpontaneousStochasticity.Interfaces.Bilinear
public import SpontaneousStochasticity.Resolvent.Killed.MeasurableClass
public import SpontaneousStochasticity.Resolvent.Killed.Resolvent
import SpontaneousStochasticity.Bilinear.GradientRate
import SpontaneousStochasticity.Bilinear.AnnealedIntegral
import SpontaneousStochasticity.Bilinear.PowerIntegral
import SpontaneousStochasticity.Bilinear.ViscosityIntegral
import SpontaneousStochasticity.Resolvent.Killed.SampleMeasurability
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Proposition 2.5 and its resolvent rate -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Frozen.Assumptions Homogenization Interfaces MeasureTheory Resolvent Set
open DivergenceFormProcess.Form DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal

/-- The viscosity-weighted absolute pairing in sections/06-rate.tex:405
is jointly measurable with the zero extension used by the resolvent. -/
theorem bilinear_weighted_viscosity_integrand_measurable {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ)
    (lam : Ioi (0 : ℝ)) (f g : ScalarL2 (openCube z r)) :
    Measurable (fun p : ShellSequence d × ℝ =>
      if ht : 0 < p.2 then
        ENNReal.ofReal |p.2 * inner ℝ
          (gradient (killedResolventOnSamples hγ (ShellField.negateSequence p.1) z r
            ht lam.property.le g))
          (gradient (killedResolventOnSamples hγ p.1 z r ht lam.property.le f))|
      else 0) := by
  have hm := (ENNReal.measurable_ofReal.comp
    (measurable_snd : Measurable (Prod.snd : ShellSequence d × ℝ → ℝ))).mul
      (bilinear_viscosity_integrand_measurable hγ z r lam f g)
  convert hm using 1
  funext p
  by_cases ht : 0 < p.2
  · simp only [Pi.mul_apply, Function.comp_apply, dite_eq_left ht, abs_mul, abs_of_pos ht,
      ENNReal.ofReal_mul ht.le]
  · simp only [Pi.mul_apply, dite_eq_right ht, mul_zero]

private theorem sample_resolvent_measurable {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (z : Vec d) (r : ℝ)
    (lam t : Ioi (0 : ℝ)) (b : ScalarL2 (openCube z r)) :
    @Measurable (ShellSequence d) (ZeroTraceSobolev (openCube z r)) inferInstance
      (killedSobolevMeasurableSpace (openCube z r))
      (fun j => killedResolventOnSamples hγ j z r t.property lam.property.le b) := by
  let embed : ShellSequence d → ShellSequence d × Ioi (0 : ℝ) × ScalarL2 (openCube z r) :=
    fun j => (j, t, b)
  let solve : ShellSequence d × Ioi (0 : ℝ) × ScalarL2 (openCube z r) →
      ZeroTraceSobolev (openCube z r) := fun p =>
    killedResolventOnSamples hγ p.1 z r p.2.1.property lam.property.le p.2.2
  have he : Measurable embed :=
    measurable_id.prodMk (measurable_const (a := (t, b)))
  have hs : Measurable solve := killedResolventOnSamples_measurable hγ z r lam.property.le
  change Measurable (solve ∘ embed)
  exact hs.comp he

/-- Apply the paired viscosity derivative on the common regularity event,
and use the gradient rate after interchanging viscosity and expectation.
The hypothesis supplies `e.rate.iterate`. -/
theorem rateIIStmt_cond (h_iterate : Iterate.rateIterateStmt) :
    Interfaces.Bilinear.rateIIStmt := by
  intro d cstar hd hcs
  cases d with
  | zero => omega
  | succ d =>
    obtain ⟨κ₁, gamma0, hκ₁, hg₀, hgcap, hrate⟩ :=
      bilinear_gradient_rate_cond h_iterate d cstar hd hcs
    let κ := κ₁ / 8
    have hκ : 0 < κ := div_pos hκ₁ (by norm_num)
    refine ⟨κ, hκ, gamma0, hg₀, hgcap, ?_⟩
    intro γ hγ hsmall M lam
    let hreg := And.intro hγ (hsmall.trans hgcap)
    obtain ⟨C, hC, hgrad⟩ := hrate γ hγ hsmall M lam
    refine ⟨C * (1 + κ⁻¹), by positivity, ?_⟩
    intro P hP
    unfold Common.signedResolventPairingBound
    intro r Q f g μ ν hμν hν₁ R F G
    let A := lpNorm f.1 ∞ (volume.restrict Q)
    let B := lpNorm g.1 ∞ (volume.restrict Q)
    have hA : 0 ≤ A := lpNorm_nonneg
    have hB : 0 ≤ B := lpNorm_nonneg
    have hR (t : Ioi (0 : ℝ)) (b : KilledBoundedLoad Q) :
        Measurable (fun j => R j t b) :=
      sample_resolvent_measurable hreg 0 r lam t b.1
    have hfm := gradient.continuous.measurable.comp (hR ν f)
    have hgm := gradient.continuous.measurable.comp ((hR ν g).comp ShellField.measurable_negateSequence)
    have hFm : Measurable F :=
      continuous_abs.measurable.comp
        ((((continuous_inner (𝕜 := ℝ)).measurable.comp (hgm.prodMk hfm))).const_mul (ν : ℝ))
    have hGm : Measurable G :=
      continuous_abs.measurable.comp ((continuous_inner (𝕜 := ℝ)).measurable.comp
        (measurable_const.prodMk
          ((toL2.continuous.measurable.comp (hR μ f)).sub
            (toL2.continuous.measurable.comp (hR ν f)))))
    refine ⟨hFm.aemeasurable, hGm.aemeasurable, ?_⟩
    have hν := hgrad P hP ν hν₁ f.1 g.1 f.2 g.2
    let D (j : ShellSequence (d + 1)) (t : ℝ) :=
      if ht : 0 < t then ENNReal.ofReal
        |inner ℝ (gradient (R (ShellField.negateSequence j) ⟨t, ht⟩ g))
          (gradient (R j ⟨t, ht⟩ f))| else 0
    have hG := bilinear_annealed_integral_le hreg P hP (M : ℕ) lam f.1 g.1 μ ν hμν
    have hDom : (∫⁻ t in Ioc (μ : ℝ) (ν : ℝ), ∫⁻ j, D j t ∂P.toMeasure) ≤
        ∫⁻ t in Ioc (μ : ℝ) (ν : ℝ), ENNReal.ofReal (C * A * B * t ^ (κ - 1)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht₀ := μ.property.trans ht.1
      let S : ShellSequence (d + 1) → ℝ≥0∞ := fun j =>
        ENNReal.ofReal |t * inner ℝ (gradient (R (ShellField.negateSequence j) ⟨t, ht₀⟩ g))
          (gradient (R j ⟨t, ht₀⟩ f))|
      have he (j) : D j t = ENNReal.ofReal t⁻¹ * S j := by
        dsimp only [D, S]
        rw [dite_eq_left ht₀, ← ENNReal.ofReal_mul (inv_nonneg.mpr ht₀.le),
          abs_mul, abs_of_pos ht₀, ← mul_assoc, inv_mul_cancel₀ ht₀.ne', one_mul]
      simp_rw [he]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have h := hgrad P hP ⟨t, ht₀⟩ (ht.2.trans hν₁) f.1 g.1 f.2 g.2
      refine (mul_le_mul_right h (ENNReal.ofReal t⁻¹)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ht₀.le)]
      apply congrArg ENNReal.ofReal
      rw [Real.rpow_sub ht₀, Real.rpow_one, div_eq_mul_inv]
      change t⁻¹ * (C * t ^ κ * A * B) = C * A * B * (t ^ κ * t⁻¹)
      ring
    have hDiff := hG.trans (hDom.trans
      (bilinear_power_lintegral_le hκ μ.property.le ν.property
        (show 0 ≤ C * A * B by positivity)))
    refine (add_le_add hν hDiff).trans_eq ?_
    rw [toReal_eLpNorm, toReal_eLpNorm]
    change ENNReal.ofReal (C * (ν : ℝ) ^ κ * A * B) +
      ENNReal.ofReal (C * A * B * (κ⁻¹ * (ν : ℝ) ^ κ)) =
      ENNReal.ofReal (C * (1 + κ⁻¹) * (ν : ℝ) ^ κ * A * B)
    have hνpow : 0 ≤ (ν : ℝ) ^ κ := Real.rpow_nonneg ν.property.le _
    rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (mul_nonneg hC.le hνpow) hA) hB)
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le hA) hB)
        (mul_nonneg (inv_nonneg.mpr hκ.le) hνpow))]
    apply congrArg ENNReal.ofReal
    ring

/-- Proposition 2.5 with both clauses in the source order.
The hypotheses supply `e.rate.iterate` and `p.rate`(i). -/
theorem rateStmt_cond (h_iterate : Iterate.rateIterateStmt) (h_rateI : Iterate.rateIStmt) :
    Interfaces.Bilinear.rateStmt :=
  ⟨h_rateI, rateIIStmt_cond h_iterate⟩

end SpontaneousStochasticity.Bilinear
