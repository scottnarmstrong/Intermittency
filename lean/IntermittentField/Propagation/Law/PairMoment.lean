module

public import IntermittentField.Propagation.Law.Moment

/-! # Moments of the law of the pair of tuples

The marginals of `designPairLaw` are `designLaw` (`pglaw_lintegral_pair_fst`), so the `p`-th moment of the pair is
at most twice that of `pglaw_moment`. -/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

/-- `U ↦ ‖U‖^p` is Borel measurable on tuples. -/
theorem pglaw_measurable_norm_rpow {d r : ℕ} (p : ℝ) (hp : 0 ≤ p) :
    Measurable fun U : Fin r → Mat d ↦ ‖U‖ ^ p := by
  have : SecondCountableTopology (Mat d) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℝ))
  have : BorelSpace (Mat d) := inferInstanceAs (BorelSpace (Fin d → Fin d → ℝ))
  have : BorelSpace (Fin r → Mat d) := inferInstance
  have hc : Continuous fun U : Fin r → Mat d ↦ ‖U‖ ^ p := continuous_norm.rpow_const fun _ ↦ Or.inr hp
  exact hc.measurable

/-- The `p`-th moment of the law of the pair of tuples is bounded for `H_s(n_j) ≤ B`. -/
theorem pglaw_moment_pair (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (r : ℕ) (K R B p : ℝ) (hR : 0 ≤ R) (hp : 2 ≤ p) :
    ∃ C Hstar γ₀ : ℝ, 1 ≤ Hstar ∧ 0 < γ₀ ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → Hstar * (1 + R) ≤ blockLength κ γ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ nflat : ℤ, molecularRatio M.nu γ cstar (nflat + 2) ≤ R →
    ∀ D : Design d r, D.HasMarginalConstant K → (∀ j, nflat ≤ D.slot j) →
    ∀ s : ℤ, ∀ hs : D.ambient + 2 ≤ s, (∀ j, height M.nu γ cstar s (D.slot j) ≤ B) →
      ∫⁻ U, ENNReal.ofReal (‖U‖ ^ p) ∂designPairLaw M D s hs ≤ ENNReal.ofReal C := by
  obtain ⟨C, Hs, γ₀, hHs, hγ₀, H⟩ := pglaw_moment d hd cstar hcstar κ hκ r K R B p hR hp
  refine ⟨2 * C, Hs, γ₀, hHs, hγ₀, fun γ hγ hγle hh M hM hRot nflat hrat D hK hn s hs hB ↦ ?_⟩
  have hm : Measurable fun U : Fin r → Mat d ↦ ENNReal.ofReal (‖U‖ ^ p) :=
    ENNReal.measurable_ofReal.comp (pglaw_measurable_norm_rpow p (by linarith))
  have hm1 : Measurable fun U : (Fin r → Mat d) × (Fin r → Mat d) ↦ ENNReal.ofReal (‖U.1‖ ^ p) :=
    hm.comp measurable_fst
  have h1 := H γ hγ hγle hh M hM hRot nflat hrat D hK hn s hs hB
  calc ∫⁻ U, ENNReal.ofReal (‖U‖ ^ p) ∂designPairLaw M D s hs
      ≤ ∫⁻ U, (ENNReal.ofReal (‖U.1‖ ^ p) + ENNReal.ofReal (‖U.2‖ ^ p)) ∂designPairLaw M D s hs := by
        refine lintegral_mono fun U ↦ ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Prod.norm_def]
        rcases le_total ‖U.1‖ ‖U.2‖ with h | h
        · rw [max_eq_right h]
          linarith [Real.rpow_nonneg (norm_nonneg U.1) p]
        · rw [max_eq_left h]
          linarith [Real.rpow_nonneg (norm_nonneg U.2) p]
    _ ≤ _ := by
        rw [lintegral_add_left hm1, pglaw_lintegral_pair_fst M D s hs hm,
          pglaw_lintegral_pair_snd M D s hs hm, ← two_mul, ENNReal.ofReal_mul zero_le_two]
        exact mul_le_mul' (by simp) h1

end IntermittentField
