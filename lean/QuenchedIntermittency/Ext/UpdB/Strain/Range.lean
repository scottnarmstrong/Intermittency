module

public import QuenchedIntermittency.Ext.UpdB.Strain.Coefficients
public import QuenchedIntermittency.Frozen.Defs.IsInviscidExponent
public import QuenchedIntermittency.Frozen.Defs.IsDissipationExponent
import IntermittentField.Exponents.Existence.UnitVec
import Mathlib.Analysis.Convex.Slope

/-! # Real coefficient cutoffs and exponent compatibility

The extents of the two order ranges can be read from the real
coefficients. The defining limits force any two exponent functions
to agree at every order where both satisfy the defining predicate.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 AnomalousScaling IntermittentField

namespace QuenchedIntermittency

/-- On the model zero-shell domain, the real parts recover the coefficients
and give strict critical and closed terminal cutoffs for positive orders. -/
theorem strainCoeff_toReal_ranges {d : ℕ} [NeZero d] (cstar : ℝ)
    (ρ : ProbabilityMeasure (ShellField d)) (hρ : IsModelZeroShellLaw cstar ρ) :
    ∃ hc : ∃ c : ℝ, criticalCoeff cstar ρ hρ = (c : EReal),
      let Υ := strainProfile cstar ρ hρ
      let c := (criticalCoeff cstar ρ hρ).toReal
      let t := (terminalCoeff cstar ρ hρ hc).toReal
      criticalCoeff cstar ρ hρ = (c : EReal) ∧ terminalCoeff cstar ρ hρ hc = (t : EReal) ∧
      ∀ s : ℝ, 0 < s →
        (s * deriv Υ s - Υ s < d ↔ s < c) ∧ (Υ s ≤ s * deriv Υ c ↔ s ≤ t) := by
  obtain ⟨c, t, hc, ht, hmono, -, -, hc₀, hct, hcD, -, htΥ⟩ :=
    criticalCoeff_roots_of_tendsto cstar ρ hρ
      (tendsto_strainProfile_critical_difference cstar ρ hρ)
  refine ⟨⟨c, hc⟩, ?_⟩
  let Υ := strainProfile cstar ρ hρ
  have hc' : (criticalCoeff cstar ρ hρ).toReal = c := by rw [hc, EReal.toReal_coe]
  have ht' : (terminalCoeff cstar ρ hρ ⟨c, hc⟩).toReal = t := by rw [ht, EReal.toReal_coe]
  dsimp only
  rw [hc', ht']
  refine ⟨hc, ht, fun s hs ↦ ⟨?_, ?_⟩⟩
  · rw [← hcD]
    exact hmono.lt_iff_lt hs.le hc₀.le
  · obtain ⟨h0, -, -, -, hcv, -⟩ := strainProfile_analytic_properties cstar ρ hρ
    have hφ : StrictMonoOn (fun s : ℝ ↦ Υ s / s) (Set.Ioi 0) := by
      intro x hx y hy hxy
      simpa only [h0, sub_zero] using hcv.secant_strict_mono (a := 0)
        (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _) hx.ne' hy.ne' hxy
    have ht₀ := hc₀.trans hct
    have he : Υ t / t = deriv Υ c := by
      apply (div_eq_iff ht₀.ne').2
      simpa only [mul_comm] using htΥ
    rw [← hφ.le_iff_le hs ht₀, he, div_le_iff₀ hs, mul_comm]

/-- Independently of the admissible order range, two inviscid exponent
witnesses at the same order agree. -/
theorem IsInviscidExponent.eq_of_same_order {d : ℕ} {M : ABKModel d} {p x y : ℝ}
    (hx : IsInviscidExponent M p x) (hy : IsInviscidExponent M p y) : x = y := by
  obtain ⟨e, he⟩ := exexist_unit_vec d M.shellPrefix.dimension
  exact EReal.coe_injective (tendsto_nhds_unique (hx e he) (hy e he))

/-- Once a model energy measure exists, dissipation exponent witnesses
at a common order of two ranges agree. -/
theorem IsDissipationExponent.eq_of_same_order {d : ℕ} {M : ABKModel d} {q x y : ℝ}
    {μ : (ℤ → ShellField d) → VectorMeasure (Vec d) (Mat d)} (hμ : IsEnergyMeasure M 0 μ)
    (hx : IsDissipationExponent M q x) (hy : IsDissipationExponent M q y) : x = y :=
  EReal.coe_injective (tendsto_nhds_unique (hx μ hμ) (hy μ hμ))

end QuenchedIntermittency
