module

public import AnomalousScaling.Weighted.BaseEvent.Condition

/-!
# Conditional second moment at the bottom of the tree

The last step of AZ Lemma `l.wt.base` (08:377) transfers the conditional
bound for the exponential envelope to a nonnegative observable it dominates.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root

/-- A nonnegative observable bounded by the local regularity envelope has a
finite second moment and the conditional bound of Step 5. -/
theorem windowBase_integrable_sq_condExp_sqrt_le (d : ℕ) (cstar : ℝ) (hcstar : 0 < cstar)
    (csep : ℝ) (hsep : 0 < csep) (hsep' : csep ≤ 1) (C₀ : ℝ) (hC₀ : 1 ≤ C₀) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ M : ABKModel d, Disorder.cstar M = cstar →
      IsRotationInvariant M → PointRangeDependence M → ∀ h : ℕ, 2 ≤ h → ∀ cT : ℝ, 0 < cT →
      cT ≤ 1 → ∀ p : ℝ, 1 ≤ p → p ≤ c / (M.gamma * (h : ℝ) ^ 3) →
      ∀ (w : Window d) (top : ℤ) (X : (ℤ → ShellField d) → ℝ),
      @AEStronglyMeasurable _ ℝ _ (completedSigma M) _ X (completedLaw M) →
      (∀ᵐ ω ∂completedLaw M, 0 ≤ X ω ∧ X ω ≤
        (C₀ * Real.exp (C₀ *
          (windowDepth M.gamma (baseThreshold cstar M.gamma (csep / h))
            (windowShellSum M.gamma top w ω) + windowMinScale M w (csep / h) ω))) ^ p) →
      Integrable (fun ω ↦ X ω ^ 2) (completedLaw M) ∧
        ∀ᵐ ω ∂completedLaw M,
          Real.sqrt ((completedLaw M)[(fun ω ↦ X ω ^ 2) | outsideSigma M w] ω) ≤
            C ^ p * (1 + windowShellSum M.gamma top w ω / thetaOne cT cstar M.gamma h) ^ (C * p) := by
  obtain ⟨c, C, hc, hC, hbound⟩ := windowBase_condExp_le d cstar hcstar csep hsep hsep' C₀ hC₀
  refine ⟨c, C, hc, hC, ?_⟩
  intro M hM hrot hrange h hh cT hcT hcT' p hp hp' w top X hX hle
  obtain ⟨hF, hcond⟩ := hbound M hM hrot hrange h hh cT hcT hcT' p hp hp' w top
  have hsquare : ∀ᵐ ω ∂completedLaw M, ‖X ω ^ 2‖ ≤
      (C₀ * Real.exp (C₀ *
        (windowDepth M.gamma (baseThreshold cstar M.gamma (csep / h))
          (windowShellSum M.gamma top w ω) + windowMinScale M w (csep / h) ω))) ^ (2 * p) := by
    filter_upwards [hle] with ω ⟨h₀, hω⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_comm 2 p, Real.rpow_mul (by positivity)]
    simpa only [Real.rpow_two] using pow_le_pow_left₀ h₀ hω 2
  have hI := hF.mono' (hX.pow 2) hsquare
  have hmono := condExp_mono (m := outsideSigma M w) hI hF
    (hsquare.mono fun ω hω ↦ (le_abs_self (X ω ^ 2)).trans (by simpa only [Real.norm_eq_abs] using hω))
  refine ⟨hI, ?_⟩
  filter_upwards [hmono, hcond] with ω hω hcondω
  have ht : 0 < thetaOne cT cstar M.gamma h := by
    unfold thetaOne
    have := M.shellPrefix.gamma_pos
    have : 0 < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
    positivity
  have hfirst : 1 ≤ C ^ p := Real.one_le_rpow hC (zero_le_one.trans hp)
  have hsecond : 1 ≤ (1 + windowShellSum M.gamma top w ω /
      thetaOne cT cstar M.gamma h) ^ (C * p) :=
    Real.one_le_rpow (le_add_of_nonneg_right
      (div_nonneg (windowShellSum_nonneg _ _ _ _) ht.le)) (by positivity)
  have hB := one_le_mul_of_one_le_of_one_le hfirst hsecond
  exact (Real.sqrt_le_sqrt (hω.trans hcondω)).trans (Real.sqrt_le_self_iff.2 (Or.inr hB))

end AnomalousScaling.Weighted
