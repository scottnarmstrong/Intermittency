module

public import MatrixChaos.Frozen.Defs.energyExponent
public import MatrixChaos.Frozen.Defs.symRadonApply
public import MatrixChaos.Frozen.Defs.IsEnergyLimit
public import MatrixChaos.Frozen.Defs.IsSepNoise
public import MatrixChaos.Frozen.Defs.SatisfiesK2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MatrixChaos.Comparisons.BallMoments.Directional
import MatrixChaos.Energy.L2.Singular

/-! Proof of `MatrixChaos.lintegral_energyLimit_ball_sq_eq_top`: Theorem 5.4(iv), second clause: if `d ≤ a_E < 2d`
then `E[(e · 𝓜_∞(B(0, ℓ)) e)²] = ∞` for every `ℓ > 0` and unit `e`. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Metric
open scoped NNReal ENNReal

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {σS2 σΩ2 : ℝ}
  {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Theorem 5.4(iv), second clause: in the setting of Theorem 4.5 with (K2), if
`d ≤ a_E < 2d`, then `E[(e · 𝓜_∞(B(0, ℓ)) e)²] = ∞` for every `ℓ > 0` and `e ∈ S^{d-1}`. (The third
clause, `𝓜_∞ = 0` if `a_E ≥ 2d`, is `ae_energyLimit_eq_zero`.) -/
theorem lintegral_energyLimit_ball_sq_eq_top (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ)
    (hX : IsSepNoise P X σS2 σΩ2 k₀) {β : ℝ} (hβ : β ≠ 0)
    (haE : (d : ℝ) ≤ energyExponent d σS2 β) (haE' : energyExponent d σS2 β < 2 * d)
    {ν : Ω → Measure (EuclideanSpace ℝ (Fin d))}
    {dens : Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hν : IsEnergyLimit hX β ν dens) {e : Fin d → ℝ} (he : e ⬝ᵥ e = 1) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∫⁻ ω, ENNReal.ofReal
      ((e ⬝ᵥ (symRadonApply (ν ω) (dens ω) (Metric.ball 0 ℓ) *ᵥ e)) ^ 2) ∂P = ⊤ := by
  obtain ⟨c, hc, h⟩ := Comparisons.energyLimit_directional_moment_bounds hd hS hΩ hβ k₀ haE'
  obtain ⟨-, hlo, -⟩ := h φ hk₀ P X hX ν dens hν (Metric.ball 0 ℓ)
    measurableSet_ball Metric.isBounded_ball e he
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ℓ
  have hdiv : ∫⁻ p in {p | ‖p.1 - p.2‖ < 1},
      ENNReal.ofReal (‖p.1 - p.2‖ ^ (-energyExponent d σS2 β))
        ∂((volume.restrict B).prod (volume.restrict B)) = ⊤ := by
    by_contra hfin
    exact haE.not_gt (Energy.energyL2_lt_of_lintegral_ne_top (by omega)
      (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) hℓ) one_pos hfin)
  dsimp only at hlo
  rw [hdiv, ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', top_le_iff] at hlo
  exact hlo

end MatrixChaos.Provider
