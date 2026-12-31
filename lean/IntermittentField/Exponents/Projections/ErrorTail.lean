module

public import AnomalousScaling.Prelim.HomogModel.ErrorBounds

/-!
# Error tails at the matching cutoff

The matching-cutoff contribution to the probability bound in Lemma 8.2(a).
-/

public section

open MeasureTheory Homogenization Homogenization.IndependentSums
open AnomalousScaling Algsuperdiff.Section3
open scoped ENNReal

namespace IntermittentField

/-- At the matching cutoff the error is bounded on the quadratic scale with
an exponential upper tail, uniformly in the observation cube and viscosity. -/
theorem exproj_matching_error_tail (d : ℕ) [NeZero d] {cstar : ℝ} (hcstar : 0 < cstar)
    {θ : ℝ} (hθ : 1 ≤ θ) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        γ ≤ γ₀ → ∀ (i : ℤ) (x : Vec d) (t : ℝ), 1 ≤ t →
        M.P.toMeasure {ω | C * (1 + t) ^ 2 <
          homogErrorS (1 / 32) 1 x i (coeffField M.nu i ω).toFun (Annealed.sigmaBar M i)} ≤
        ENNReal.ofReal (2 * Real.exp (-(θ * t))) := by
  obtain ⟨A, γA, hA, hγA, HA⟩ := Prelim.homogErrorS_tail_and_moment d cstar hcstar
  refine ⟨32 * A * θ + θ ^ 2, min (1 / 256) γA, by positivity, lt_min (by norm_num) hγA.1,
    fun γ M hM hrot hγ i x t ht ↦ ?_⟩
  have hγsmall := hγ.trans (min_le_left _ _)
  have hγ₀ : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨Y, Z, _, _, hE, hY, hZ⟩ := (HA γ M hM hrot (hγ.trans (min_le_right _ _)) i (1 / 32)
    ⟨by linarith only [hγsmall], by norm_num⟩ 1 (one_mem _) x).1
  let w := θ * t
  have hw : 1 ≤ w := one_le_mul_of_one_le_of_one_le hθ ht
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  have hYtail := hY (t := Real.sqrt w) (Real.one_le_sqrt.mpr hw)
  have hZtail := hZ (t := w ^ 2) (one_le_pow₀ hw)
  rw [gammaSigma_inv, Real.rpow_two, Real.sq_sqrt hw₀] at hYtail
  rw [gammaSigma_inv, ← Real.sqrt_eq_rpow, Real.sqrt_sq hw₀] at hZtail
  let a := A * (1 / 32 : ℝ)⁻¹ * Real.sqrt γ * Real.sqrt w
  let b := Real.exp (-1 / (A * γ)) * w ^ 2
  have hYμ : M.P.toMeasure (upperTailEvent Y a) ≤ ENNReal.ofReal (Real.exp (-w)) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hYtail
  have hZμ : M.P.toMeasure (upperTailEvent Z b) ≤ ENNReal.ofReal (Real.exp (-w)) := by
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal hZtail
  have hγroot : Real.sqrt γ ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [hγsmall])
  have hwroot : Real.sqrt w ≤ w := by
    rw [Real.sqrt_le_left hw₀]
    exact le_self_pow₀ hw two_ne_zero
  have hwt : w ≤ θ * (1 + t) ^ 2 := by
    refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hθ)
    nlinarith only [ht, sq_nonneg t]
  have ha : a ≤ 32 * A * θ * (1 + t) ^ 2 := by
    dsimp only [a]
    have hA₀ : 0 ≤ A := zero_le_one.trans hA
    calc
      _ ≤ A * (1 / 32 : ℝ)⁻¹ * 1 * w :=
        mul_le_mul (mul_le_mul_of_nonneg_left hγroot (by positivity)) hwroot
          (Real.sqrt_nonneg _) (by positivity)
      _ ≤ A * (1 / 32 : ℝ)⁻¹ * 1 * (θ * (1 + t) ^ 2) :=
        mul_le_mul_of_nonneg_left hwt (by positivity)
      _ = _ := by ring
  have hb : b ≤ θ ^ 2 * (1 + t) ^ 2 := by
    have hexp : Real.exp (-1 / (A * γ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    calc
      b ≤ w ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hexp
      _ ≤ (θ * (1 + t)) ^ 2 :=
        pow_le_pow_left₀ hw₀ (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hθ)) _
      _ = _ := mul_pow _ _ _
  have hev : {ω | (32 * A * θ + θ ^ 2) * (1 + t) ^ 2 <
      homogErrorS (1 / 32) 1 x i (coeffField M.nu i ω).toFun (Annealed.sigmaBar M i)}
      ≤ᵐ[M.P.toMeasure] upperTailEvent Y a ∪ upperTailEvent Z b := by
    filter_upwards [hE] with ω hω hgt
    by_contra hn
    simp only [Set.mem_union, upperTailEvent, Set.mem_ofPred_eq, not_or, not_lt] at hn
    change _ < _ at hgt
    linarith only [ha, hb, hω, hgt, hn.1, hn.2, add_mul (32 * A * θ) (θ ^ 2) ((1 + t) ^ 2)]
  calc
    _ ≤ M.P.toMeasure (upperTailEvent Y a ∪ upperTailEvent Z b) := measure_mono_ae hev
    _ ≤ M.P.toMeasure (upperTailEvent Y a) + M.P.toMeasure (upperTailEvent Z b) :=
      measure_union_le _ _
    _ ≤ _ := by
      rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
      exact add_le_add hYμ hZμ

end IntermittentField
