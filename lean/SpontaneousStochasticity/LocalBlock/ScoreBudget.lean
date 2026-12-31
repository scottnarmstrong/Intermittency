module

public import SpontaneousStochasticity.Pairing.Moments
import all SpontaneousStochasticity.LocalBlock.ScoreAverage

/-! # Passing the pathwise local block estimates to the fourth moment -/

public section

namespace SpontaneousStochasticity.LocalBlock

open MeasureTheory Homogenization Pairing
open scoped ENNReal

/-- On the common regular carrier, split the score according to the
upper event and apply Minkowski to the lower-shell contributions.
The exceptional part uses the original score on the complementary
upper event. -/
theorem localBlock_scoreBudget {d : ℕ} {γ cstar : ℝ}
    {P : ProbabilityMeasure (ShellSequence d)} (hP : ShellLaw d γ cstar P)
    (Creg : ℝ) (hβ₀ : 0 ≤ Creg * Real.sqrt γ) (hβ : Creg * Real.sqrt γ < 1 / 2)
    (m : ℤ) (ν : {v : ℝ // 0 < v}) (E : Set (ShellSequence d)) (hE : MeasurableSet E)
    {ι : Type*} (S : Finset ι) (f : ι → ShellSequence d → ℝ)
    (A : ℝ≥0∞) (B : ι → ℝ≥0∞)
    (hbad : (∫⁻ ω, (Eᶜ.indicator (localPairingRandomScore hP Creg m ν 0) ω) ^ (4 : ℕ)
        ∂P.toMeasure) ^ (1 / 4 : ℝ) ≤ A)
    (hgood : ∀ᵐ ω ∂P.toMeasure, ω ∈ E →
      (localPairingRandomScore hP Creg m ν 0 ω).toReal ≤ ∑ i ∈ S, f i ω)
    (hF : ∀ i ∈ S, eLpNorm (E.indicator (f i)) 4 P.toMeasure ≤ B i) :
    localPairingFourthMoment hP Creg m ν ≤ A + ∑ i ∈ S, B i := by
  let R := localPairingRandomScore hP Creg m ν 0
  let g (ω : ShellSequence d) := (R ω).toReal
  have heLp : eLpNorm g 4 P.toMeasure = localPairingFourthMoment hP Creg m ν :=
    localBlock_score_eLpNorm hP Creg hβ₀ hβ m ν 0
  have hgMeas : Measurable g :=
    ((measurable_localPairingRandomScore hP Creg hβ₀ hβ m ν 0).mono
      (Shell.restrictionSigma_le_ambient _ _) le_rfl).ennreal_toReal
  have hBad : eLpNorm (Eᶜ.indicator g) 4 P.toMeasure ≤ A := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      (hgMeas.indicator hE.compl).aestronglyMeasurable]
    have hn (ω : ShellSequence d) : ‖Eᶜ.indicator g ω‖ₑ = Eᶜ.indicator R ω := by
      by_cases hw : ω ∈ Eᶜ
      · rw [Set.indicator_of_mem hw, Set.indicator_of_mem hw, Real.enorm_eq_ofReal_abs,
          abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
            (localPairingRandomScore_lt_top hP Creg hβ₀ hβ m ν 0 ω).ne]
      · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hw, enorm_zero]
    simp_rw [hn]
    simpa only [ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, Nat.cast_ofNat] using hbad
  have hpoint : ∀ᵐ ω ∂P.toMeasure, ‖g ω‖ ≤
      Eᶜ.indicator g ω + ∑ i ∈ S, E.indicator (f i) ω := by
    filter_upwards [hgood] with ω hh
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    by_cases hw : ω ∈ E
    · simpa only [Set.indicator_of_mem hw, Set.indicator_of_notMem
        (show ω ∉ Eᶜ from Set.notMem_compl_iff.mpr hw), zero_add] using hh hw
    · simp only [Set.indicator_of_mem (show ω ∈ Eᶜ from hw), Set.indicator_of_notMem hw,
        Finset.sum_const_zero, add_zero, g, le_rfl]
  rw [← heLp]
  refine (eLpNorm_mono_ae_real hgMeas.aestronglyMeasurable hpoint).trans ?_
  have hsum : eLpNorm (∑ i ∈ S, E.indicator (f i)) 4 P.toMeasure ≤ ∑ i ∈ S, B i :=
    (eLpNorm_sum_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans (Finset.sum_le_sum hF)
  have he : (fun ω => Eᶜ.indicator g ω + ∑ i ∈ S, E.indicator (f i) ω) =
      Eᶜ.indicator g + ∑ i ∈ S, E.indicator (f i) := by
    funext ω
    rw [Pi.add_apply, Finset.sum_apply]
  rw [he]
  exact (eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 4)).trans (add_le_add hBad hsum)

end SpontaneousStochasticity.LocalBlock
