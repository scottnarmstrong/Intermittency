module

public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.harmonicCubeFun
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.Decay.LocalizedSkewDivergence
import AZCondensed.Local.Response.HarmonicPair
import AZCondensed.Local.Response.Homogeneity
import Algsuperdiff.Section3.Provider.Diffusivity.Corrector.FreshShellL8

/-! Applying the normalized restriction estimate to an affine harmonic parent. -/

public section

open MeasureTheory Homogenization Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open Algsuperdiff.Section3.Provider.Diffusivity.Corrector
open DivergenceFormProcess.Decay
open scoped ENNReal

namespace AZCondensed.Local.Response

variable {d : ℕ}

/-- The forcing size of a unit harmonic loading is bounded by the normalized
restriction estimate times the maximum-principle loading factor. -/
theorem harmonic_parent_forcing_size_le (M : ABKModel d) (m L : ℤ)
    (z : Vec d) (hV : cube z L ⊆ cube (0 : Vec d) m) (ω : ℤ → ShellField d)
    (e : Vec d) (he : vecNorm e = 1) {B : ℝ≥0∞}
    (hmax : ∀ (ξ : Vec d) (u : H1Function (cube (0 : Vec d) m)),
      u.toFun =ᵐ[volume.restrict (cube (0 : Vec d) m)] harmonicCubeFun M 0 m ω ξ →
      normalizedSize M m (cube (0 : Vec d) m) u 0 ≤ ENNReal.ofReal (Real.sqrt d * vecNorm ξ))
    (hdrift : ∀ (u : H1Function (cube (0 : Vec d) m)),
      IsNormalizedPair M m (cube (0 : Vec d) m) (coeffField M.nu m ω) u 0 →
      sizeDelta M L (cube z L) (fun x ↦ (u x - volumeAverage (cube z L) u) •
        skewFieldDiv (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L ω y) x) ≤ B) :
    let V := cube z L
    let u := harmonicCubeFun M 0 m ω e
    sizeDelta M L V (fun x ↦ (u x - volumeAverage V u) •
        skewFieldDiv (fun y ↦ coeffField M.nu m ω y - coeffField M.nu L ω y) x) ≤
      ENNReal.ofReal (Real.sqrt d) * B := by
  let V := cube z L
  let W := cube (0 : Vec d) m
  let c := Real.sqrt (d : ℝ)
  let ξ := c⁻¹ • e
  have hc : 0 < c := Real.sqrt_pos.2 (by
    have := neZero_of_model M
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))
  obtain ⟨u, hu, hsol⟩ := exists_harmonicCubeFun_weakPair M 0 m ω ξ
  have hnorm : IsNormalizedPair M m W (coeffField M.nu m ω) u 0 := by
    refine ⟨hsol, (hmax ξ u hu).trans_eq ?_⟩
    rw [show (ξ : Vec d) = c⁻¹ • e from rfl, vecNorm_smul, he, mul_one, abs_of_nonneg (inv_nonneg.2 hc.le)]
    change ENNReal.ofReal (c * c⁻¹) = 1
    rw [mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
  have h := harmonicCubeFun_smul_ae M 0 m ω c ξ
  have heξ : c • ξ = e := smul_inv_smul₀ hc.ne' e
  rw [heξ] at h
  have heU : harmonicCubeFun M 0 m ω e =ᵐ[volume.restrict V] (fun x ↦ c * u x) := by
    apply ae_mono (Measure.restrict_mono hV le_rfl)
    exact h.trans (hu.mono fun _ hx ↦ congrArg (c * ·) hx.symm)
  change sizeDelta M L V (fun x ↦
    (harmonicCubeFun M 0 m ω e x - volumeAverage V (harmonicCubeFun M 0 m ω e)) • _) ≤
    ENNReal.ofReal c * B
  rw [centered_forcing_size_of_ae_const_mul M L _ hc.le heU]
  exact mul_le_mul' le_rfl (hdrift u hnorm)

end AZCondensed.Local.Response
