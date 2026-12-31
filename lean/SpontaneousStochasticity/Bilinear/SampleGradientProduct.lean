module

public import SpontaneousStochasticity.Bilinear.SampleEnergy

/-! # The uniform product of the global gradient norms -/

public section

namespace SpontaneousStochasticity.Bilinear

open Algsuperdiff.Frozen.Assumptions Homogenization MeasureTheory Resolvent Set
open DivergenceFormProcess.Form.ZeroTraceSobolev
open scoped ENNReal

/-- The energy estimates bound the product of the two gradient norms on
every sample. This also applies after a bounded spatial weight is inserted. -/
theorem bilinear_sample_gradient_product_le {d : ℕ} [NeZero d] {γ : ℝ}
    (hγ : 0 < γ ∧ γ ≤ (1 : ℝ) / 32) (j : ShellSequence d)
    (z : Vec d) {r : ℝ} (hr : 0 < r) (ν lam : Ioi (0 : ℝ)) :
    let Q := openCube z r
    ∀ (f g : ScalarL2 Q), MemLp f ∞ (volume.restrict Q) → MemLp g ∞ (volume.restrict Q) →
      let R := fun j f => killedResolventOnSamples hγ j z r ν.property lam.property.le f
      (ν : ℝ) * (‖gradient (R j f)‖ * ‖gradient (R (ShellField.negateSequence j) g)‖) ≤
        ((volume Q).toReal / (4 * lam : ℝ)) *
          lpNorm f ∞ (volume.restrict Q) * lpNorm g ∞ (volume.restrict Q) := by
  intro Q f g hf hg R
  let A := (volume Q).toReal / (4 * lam : ℝ)
  let F := lpNorm f ∞ (volume.restrict Q)
  let G := lpNorm g ∞ (volume.restrict Q)
  have hA : 0 ≤ A := div_nonneg ENNReal.toReal_nonneg (mul_nonneg (by norm_num) lam.property.le)
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hG : 0 ≤ G := ENNReal.toReal_nonneg
  have hν : 0 ≤ (ν : ℝ) := ν.property.le
  by_cases hj : j ∈ OmegaReg d γ
  · let jreg : OmegaReg d γ := ⟨j, hj⟩
    have hn : ShellField.negateSequence j ∈ OmegaReg d γ := (killedNegateSample jreg).property
    have hu : (ν : ℝ) * ‖gradient (R j f)‖ ^ 2 ≤ A * F ^ 2 := by
      simpa only [R, killedResolventOnSamples, dite_eq_left hj, jreg, A, F, lpNorm, div_mul_eq_mul_div]
        using bilinear_sample_energy hγ jreg z hr ν lam f hf
    have hv : (ν : ℝ) * ‖gradient (R (ShellField.negateSequence j) g)‖ ^ 2 ≤ A * G ^ 2 := by
      simpa only [R, killedResolventOnSamples, dite_eq_left hn, killedNegateSample, jreg, A, G, lpNorm,
        div_mul_eq_mul_div] using bilinear_sample_energy hγ (killedNegateSample jreg) z hr ν lam g hg
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    calc
      _ = ((ν : ℝ) * ‖gradient (R j f)‖ ^ 2) *
          ((ν : ℝ) * ‖gradient (R (ShellField.negateSequence j) g)‖ ^ 2) := by ring
      _ ≤ (A * F ^ 2) * (A * G ^ 2) := mul_le_mul hu hv (by positivity) (by positivity)
      _ = _ := by ring
  · simpa only [R, killedResolventOnSamples, dite_eq_right hj, map_zero, norm_zero,
      zero_mul, mul_zero] using mul_nonneg (mul_nonneg hA hF) hG

end SpontaneousStochasticity.Bilinear
