module

public import AZCondensed.Local.Localized.Witness
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The layer-cake moment of the localized witness. -/

public section

open MeasureTheory Homogenization Filter Set
open Algsuperdiff.Section3
open scoped ENNReal Topology

namespace AZCondensed.Local

private theorem lintegral_rpow_le_two_of_exp_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → ℝ≥0∞) (hD : AEMeasurable D μ)
    {b : ℝ} (hb : 0 < b)
    (htail : ∀ t : ℝ, 0 ≤ t → μ {ω | ENNReal.ofReal (Real.exp (b * t)) < D ω} ≤
      ENNReal.ofReal (Real.exp (-2 * t))) :
    (∫⁻ ω, (D ω) ^ (1 / b) ∂μ) ≤ 2 := by
  have hf : ∀ᵐ ω ∂μ, D ω ≠ ∞ := by
    rw [ae_iff]
    apply le_antisymm _ bot_le
    have hlim : Tendsto (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-2 * t))) atTop (𝓝 0) := by
      have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos (show (0 : ℝ) < 2 by norm_num)).2 tendsto_id)
      simpa only [Function.comp_def, id_eq, neg_mul, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    refine (measure_mono (t := {ω | ENNReal.ofReal (Real.exp (b * t)) < D ω})
      (fun ω hω ↦ ?_)).trans (htail t ht)
    change ¬ D ω ≠ ∞ at hω
    change ENNReal.ofReal (Real.exp (b * t)) < D ω
    rw [not_not.mp hω]
    exact ENNReal.ofReal_lt_top
  let f (ω : Ω) : ℝ := (D ω).toReal ^ (1 / b)
  have hf0 : ∀ ω, 0 ≤ f ω := fun ω ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hfm : AEMeasurable f μ :=
    (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / b)).measurable.comp_aemeasurable
      hD.ennreal_toReal
  have hfeq : (fun ω ↦ D ω ^ (1 / b)) =ᵐ[μ] fun ω ↦ ENNReal.ofReal (f ω) := by
    filter_upwards [hf] with ω hω
    rw [show D ω = ENNReal.ofReal (D ω).toReal from (ENNReal.ofReal_toReal hω).symm,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity)]
  rw [lintegral_congr_ae hfeq, lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hf0) hfm]
  have htail' (ρ : ℝ) (hρ : 1 < ρ) : μ {ω | ρ < f ω} ≤ ENNReal.ofReal (ρ ^ (-2 : ℝ)) := by
    have hp : 0 < ρ := zero_lt_one.trans hρ
    have hsub : {ω | ρ < f ω} ⊆ {ω | ENNReal.ofReal (Real.exp (b * Real.log ρ)) < D ω} := by
      intro ω hω
      by_cases htop : D ω = ∞
      · change ENNReal.ofReal (Real.exp (b * Real.log ρ)) < D ω
        rw [htop]
        exact ENNReal.ofReal_lt_top
      have h := Real.rpow_lt_rpow hp.le (show ρ < (D ω).toReal ^ (1 / b) from hω) hb
      rw [← Real.rpow_mul ENNReal.toReal_nonneg,
        one_div_mul_cancel hb.ne', Real.rpow_one] at h
      change ENNReal.ofReal (Real.exp (b * Real.log ρ)) < D ω
      rw [mul_comm b, ← Real.rpow_def_of_pos hp, ← ENNReal.ofReal_toReal htop,
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.rpow_nonneg hp.le _)]
      exact h
    exact (measure_mono hsub).trans (by
      rw [Real.rpow_def_of_pos hp, mul_comm (Real.log ρ)]
      exact htail _ (Real.log_nonneg hρ.le))
  have hs : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := by
    ext x
    simp only [mem_Ioi, mem_union, mem_Ioc]
    constructor
    · intro h
      rcases le_or_gt x 1 with h' | h'
      · exact Or.inl ⟨h, h'⟩
      · exact Or.inr h'
    · rintro (⟨h, _⟩ | h)
      · exact h
      · exact zero_lt_one.trans h
  have hdis : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    disjoint_left.2 fun _ hx hy ↦ not_lt_of_ge hx.2 hy
  rw [hs, lintegral_union measurableSet_Ioi hdis, ← one_add_one_eq_two]
  apply add_le_add
  · calc
      _ ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) := lintegral_mono fun ρ ↦
        (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := μ))
      _ = 1 := by rw [lintegral_const, one_mul, Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num
  · calc
      _ ≤ ∫⁻ ρ in Ioi (1 : ℝ), ENNReal.ofReal (ρ ^ (-2 : ℝ)) :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ ↦ htail' ρ hρ)
      _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one)
          ((ae_restrict_mem measurableSet_Ioi).mono fun ρ hρ ↦
            Real.rpow_nonneg (zero_le_one.trans (le_of_lt hρ)) _)]
        rw [integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one, Real.one_rpow]
        norm_num

/-- Proposition 5.1 (moment). The common witness has moment at exponent `1/(a²√γ)` at most two. The
extended integral also controls its almost-sure finiteness. -/
theorem exists_localizedWitness_moment (d : ℕ) {cstar : ℝ} (hcstar : 0 < cstar) :
    ∃ a₀ γ₀ : ℝ, 0 < a₀ ∧ 0 < γ₀ ∧
      ∀ a : ℝ, a₀ ≤ a →
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → 0 < γ → γ ≤ γ₀ →
      ∀ (z : Vec d) (K : ℤ),
        (∫⁻ ω, localizedWitness M z K a γ ω ^ (1 / (a ^ 2 * Real.sqrt γ))
          ∂(Cutoff.cutoffSampleLaw M).toMeasure) ≤ 2 := by
  obtain ⟨a₀, γ₀, ha₀, hγ₀, htail⟩ := exists_localizedWitness_tail d hcstar
  refine ⟨a₀, γ₀, ha₀, hγ₀, ?_⟩
  intro a ha γ M hM hγ hsmall z K
  have ha' := ha₀.trans_le ha
  exact lintegral_rpow_le_two_of_exp_tail _ _ (aemeasurable_localizedWitness M z K a γ)
    (by positivity) (htail a ha γ M hM hγ hsmall z K)

end AZCondensed.Local
