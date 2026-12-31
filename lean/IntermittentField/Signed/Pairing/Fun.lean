module

public import IntermittentField.Signed.Pairing.Dense
import SpontaneousStochasticity.Fractional.BesselNorm
import MatrixChaos.Common.Euler.MomentsQ.Increment
import IntermittentField.Inviscid.Balance.Flux.Pairing

/-!
# Pairing with an `L²` field

`sections/07-inviscid.tex:190–196`: the `H^{-s}`–`H^s` pairing of the functional
`Φ ↦ ⟨Φ, F⟩ = ∫ Φ : F` (`F ∈ L²`) with a compactly supported `g ∈ H^s` is `∫ g : F`.
-/

public section

namespace IntermittentField

open MeasureTheory Filter Topology SpontaneousStochasticity MatrixChaos Homogenization FourierTransform
open scoped ENNReal

variable {d : ℕ}

/-- `H^s ⊆ L²` for `s ≥ 0`, with the same constant. -/
theorem sgpair_lintegral_le {s : ℝ} (hs : 0 ≤ s) {h : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (H : HasSobolevNormLE s (fun y : Vec d ↦ h (WithLp.toLp 2 y)) ε) :
    ∫⁻ x, ‖h x‖ₑ ^ 2 ≤ ENNReal.ofReal ε ^ 2 := by
  obtain ⟨u, v, hu, hv, hn⟩ := H
  have hC : 0 ≤ ε := (norm_nonneg v).trans hn
  have h1 := (Fractional.exists_besselPotential_eq_lp_norm_le_iff s u hC).1 ⟨v, hv, hn⟩
  have h2 : ∫⁻ x, ‖(𝓕 u) x‖ₑ ^ (2 : ℕ) ≤ ENNReal.ofReal ε ^ (2 : ℕ) := by
    refine le_trans (lintegral_mono fun x ↦ ?_) h1
    refine le_mul_of_one_le_left zero_le ?_
    exact ENNReal.one_le_ofReal.2 (Real.one_le_rpow (by nlinarith [sq_nonneg ‖x‖]) hs)
  rw [Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _), ← Lp.enorm_def,
    show ‖𝓕 u‖ₑ = ‖u‖ₑ from LinearIsometryEquiv.enorm_map (Lp.fourierTransformₗᵢ _ ℂ) u] at h2
  refine le_trans (le_of_eq ?_) h2
  rw [Lp.enorm_def, ← Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ (Lp.aestronglyMeasurable _)]
  exact lintegral_congr_ae (by filter_upwards [hu] with x hx; rw [hx]; simp only [WithLp.toLp_ofLp, ← ofReal_norm, Complex.norm_real])

/-- Cauchy–Schwarz: `|∫ h F| ≤ ε ‖F‖_{L²}` if `‖h‖_{H^s} ≤ ε`, `s ≥ 0`. -/
theorem sgpair_abs_integral_le {s : ℝ} (hs : 0 ≤ s) {h F : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (H : HasSobolevNormLE s (fun y : Vec d ↦ h (WithLp.toLp 2 y)) ε) (hF : MemLp F 2) :
    |∫ x, h x * F x| ≤ ε * (eLpNorm F 2 volume).toReal := by
  have hε : 0 ≤ ε := ivflux_bound_nonneg H
  have hh : MemLp h 2 := sgdual_memLp_of_hasSobolevNormLE H
  have h1 : eLpNorm h 2 volume ≤ ENNReal.ofReal ε := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [← Fractional.lintegral_enorm_sq_eq_eLpNorm_sq _ _ hh.aestronglyMeasurable]
    exact sgpair_lintegral_le hs H
  have h2 : ‖hh.toLp h‖ ≤ ε := by
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hε h1
  have h3 := abs_real_inner_le_norm (hh.toLp h) (hF.toLp F)
  rw [L2.inner_def, Lp.norm_toLp F hF] at h3
  have h4 : ∫ x, inner ℝ ((hh.toLp h) x) ((hF.toLp F) x) = ∫ x, h x * F x :=
    integral_congr_ae (by
      filter_upwards [hh.coeFn_toLp, hF.coeFn_toLp] with x h5 h6
      rw [h5, h6, real_inner_eq_re_inner]
      simp [mul_comm])
  rw [h4] at h3
  exact h3.trans (mul_le_mul_of_nonneg_right (by simpa [Lp.norm_toLp] using h2) ENNReal.toReal_nonneg)

end IntermittentField
