module

public import SpontaneousStochasticity.Frozen.Defs.HasSobolevNormLE
import SpontaneousStochasticity.Fractional.FrozenDuality

/-!
# Sobolev duality for real functions (Lemma 7.3)

The pairing `∫ g f` of a function of `H^{-s}(ℝ^d)` with one of `H^s(ℝ^d)` is bounded by the product of
the two Bessel-potential norm bounds (SS's `HasSobolevNormLE`). This is the `H^{-s_0}`-`H^{s_0}`
pairing of (e.inv.flux) (`sections/07-inviscid.tex:190-194`).
-/

public section

open MeasureTheory Homogenization SpontaneousStochasticity TemperedDistribution
open scoped ComplexInnerProductSpace

namespace IntermittentField

variable {d : ℕ}

/-- **Duality**: `|∫ g f| ≤ A B` if `g ∈ H^{-s}` with norm `≤ A` and `f ∈ H^s` with norm `≤ B`. -/
theorem ivbal_dual_le {s A B : ℝ} {g f : Vec d → ℝ} (hg : HasSobolevNormLE (-s) g A)
    (hf : HasSobolevNormLE s f B) : |∫ x, g x * f x| ≤ A * B := by
  obtain ⟨u, v, hu, hv, hA⟩ := hg
  obtain ⟨w, z, hw, hz, hB⟩ := hf
  have h := Fractional.inner_eq_inner_opposite_besselPotential (X := EuclideanSpace ℝ (Fin d))
    s u w v z hv hz
  have hint : ⟪u, w⟫ = ((∫ x, g x * f x : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    have : ∀ᵐ x : EuclideanSpace ℝ (Fin d) ∂volume, ⟪(u : EuclideanSpace ℝ (Fin d) → ℂ) x, (w : EuclideanSpace ℝ (Fin d) → ℂ) x⟫
        = ((g (WithLp.ofLp x) * f (WithLp.ofLp x) : ℝ) : ℂ) := by
      filter_upwards [hu, hw] with x hx hy
      rw [hx, hy]
      simp [mul_comm]
    rw [integral_congr_ae this, integral_complex_ofReal]
    congr 1
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).integral_comp' (g := fun x ↦ g x * f x)
  have hn : |∫ x, g x * f x| = ‖⟪v, z⟫‖ := by
    rw [← h, hint, Complex.norm_real, Real.norm_eq_abs]
  rw [hn]
  exact (norm_inner_le_norm v z).trans (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))

end IntermittentField
