module

public import IntermittentField.Signed.Mollify.Kernel
public import SpontaneousStochasticity.Frozen.Defs.HasSobolevNormLE
import SpontaneousStochasticity.Endpoint.FourierConvolution
import SpontaneousStochasticity.Fractional.BesselNorm
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Group.Integral

/-!
# `S_ε` on the Bessel carrier: the representatives of `S_ε f`

If `f` has the representatives `(u, v)` of `SpontaneousStochasticity.HasSobolevNormLE s f C` (`J^s u = v`),
then `S_ε f` has the representatives `(κ * u, κ * v)` with `κ = ρ_ε`, and `𝓕(κ * v) = 𝓕κ · 𝓕v`
(`sgmol_exists_conv`). The kernel enters only through `κ` smooth with compact support.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform TemperedDistribution SpontaneousStochasticity
open scoped Convolution

variable {d : ℕ}

local notation "mulℝ" => ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)
local notation "smulℂ" => ContinuousLinearMap.lsmul ℝ ℝ (E := ℂ)
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "L²" => Lp (α := EuclideanSpace ℝ (Fin d)) ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))

/-- `S_ε f = ρ_ε * f`, as a Mathlib convolution. -/
theorem sgmolS_apply_eq_convolution (ρ : E → ℝ) (ε : ℝ) (f : E → ℝ) (x : E) :
    sgmolS ρ ε f x = (sgmolRho ρ ε ⋆[mulℝ] f) x := by
  rw [sgmolS, convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have := integral_sub_left_eq_self (μ := (volume : Measure E))
    (fun y ↦ sgmolRho ρ ε (x - y) * f y) x
  rw [← this]
  simp

/-- The representatives of the convolution `κ * u` of `u ∈ L²` with a smooth compactly supported kernel:
`κ * u ∈ L²`, with Fourier transform `𝓕κ · 𝓕u`, and `J^s (κ * u) = κ * v` when `J^s u = v`. -/
theorem sgmol_exists_conv {κ : E → ℝ} (hκ : ContDiff ℝ (⊤ : ℕ∞) κ) (hc : HasCompactSupport κ) (s : ℝ)
    (u v : L²) (huv : besselPotential E ℂ s (Lp.toTemperedDistribution u) = Lp.toTemperedDistribution v) :
    ∃ u' v' : L², (u' : E → ℂ) =ᵐ[volume] (κ ⋆[smulℂ] (u : E → ℂ)) ∧
      besselPotential E ℂ s (Lp.toTemperedDistribution u') = Lp.toTemperedDistribution v' ∧
      ((𝓕 u' : L²) : E → ℂ) =ᵐ[volume] (fun ξ ↦ 𝓕 (Complex.ofReal ∘ κ) ξ * (𝓕 u : L²) ξ) ∧
      ((𝓕 v' : L²) : E → ℂ) =ᵐ[volume] fun ξ ↦ 𝓕 (Complex.ofReal ∘ κ) ξ * (𝓕 v : L²) ξ := by
  obtain ⟨u', hu1, hu2⟩ := Endpoint.exists_convolutionLp_fourier_ae hκ hc u
  obtain ⟨v', hv1, hv2⟩ := Endpoint.exists_convolutionLp_fourier_ae hκ hc v
  refine ⟨u', v', hu1, ?_, hu2, hv2⟩
  refine (Fractional.besselPotential_eq_lp_iff_ae_fourier s u' v').2 ?_
  filter_upwards [hu2, hv2, (Fractional.besselPotential_eq_lp_iff_ae_fourier s u v).1 huv] with ξ h1 h2 h3
  rw [h2, h3]
  simp only [h1]
  ring

end IntermittentField
