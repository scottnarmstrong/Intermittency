module

public import SpontaneousStochasticity.Interfaces.Diffroot
public import SpontaneousStochasticity.Interfaces.Iterate
public import SpontaneousStochasticity.Interfaces.Reinsert
import SpontaneousStochasticity.Credit.Cascade.Reinsertion
import SpontaneousStochasticity.DiffusivityTheorem.Root

import SpontaneousStochasticity.Credit.CascadeR.Rate

/-! # Inviscid effective diffusivity

Pass through the exact viscous scale covariance and the relative comparison
with the explicit viscous profile after constructing the positive right limit.
-/

public section

namespace SpontaneousStochasticity.Provider

open Filter MeasureTheory Interfaces
open scoped Topology

/-- The proof of SS Theorem 1.5, conditional on `e.rate.sensitivity`. -/
theorem inviscidEffectiveDiffusivity_cond (h_rate : Iterate.rateSensitivityStmt)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (kappa1 C : ℝ),
      0 < kappa1 ∧
      ∀ (gamma : ℝ), 0 < gamma ∧ gamma ≤ gamma0.1 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          ∃ s0 : ℤ → ℝ,
            (∀ m : ℤ, 0 < s0 m ∧
              Tendsto (fun nu => (effectiveDiffusivity P hP m nu : ℝ))
                (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (s0 m)) ∧
              s0 m = Real.rpow 3 (gamma * (m : ℝ)) * s0 0) ∧
            |s0 0 - Real.sqrt (cstar / gamma)| ≤ C * Real.sqrt gamma * |Real.log gamma| * s0 0 ∧
            ∀ (m : ℤ) (nu : {v : ℝ // 0 < v}),
              nu.1 ≤ Real.sqrt (cstar / gamma) * Real.rpow 3 (gamma * (m : ℝ)) →
              |(effectiveDiffusivity P hP m nu : ℝ) - s0 m| ≤
                C * s0 m * Real.rpow (nu.1 / s0 m) kappa1 := by
  obtain ⟨g, k, C, hk, h⟩ := Diffroot.diffusivityStmt_cond h_rate d hd cstar hcstar
  refine ⟨g, k, C, hk, fun gamma hgamma P hP => ?_⟩
  obtain ⟨s, hlim, hsize, hrate⟩ := h gamma hgamma P hP
  refine ⟨s, fun m => ⟨(hlim m).1.1, (hlim m).1.2, (hlim m).2⟩, hsize, hrate⟩

/-- The root statement from the joint reinsertion estimate. -/
theorem inviscidEffectiveDiffusivity_givenR_cond (hR : Interfaces.Reinsert.reinsertionStmt)
    (d : ℕ) (_hd : 2 ≤ d)
    (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (kappa1 C : ℝ),
      0 < kappa1 ∧
      ∀ (gamma : ℝ), 0 < gamma ∧ gamma ≤ gamma0.1 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          ∃ s0 : ℤ → ℝ,
            (∀ m : ℤ, 0 < s0 m ∧
              Tendsto (fun nu => (effectiveDiffusivity P hP m nu : ℝ))
                (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (s0 m)) ∧
              s0 m = Real.rpow 3 (gamma * (m : ℝ)) * s0 0) ∧
            |s0 0 - Real.sqrt (cstar / gamma)| ≤ C * Real.sqrt gamma * |Real.log gamma| * s0 0 ∧
            ∀ (m : ℤ) (nu : {v : ℝ // 0 < v}),
              nu.1 ≤ Real.sqrt (cstar / gamma) * Real.rpow 3 (gamma * (m : ℝ)) →
              |(effectiveDiffusivity P hP m nu : ℝ) - s0 m| ≤
                C * s0 m * Real.rpow (nu.1 / s0 m) kappa1 :=
  inviscidEffectiveDiffusivity_cond (CascadeR.rateSensitivityStmt_givenR_cond hR)
    d _hd cstar _hcstar

/-- The proof of `inviscidEffectiveDiffusivity`, without hypotheses. -/
theorem inviscidEffectiveDiffusivity (d : ℕ) (_hd : 2 ≤ d)
    (cstar : ℝ) (_hcstar : 0 < cstar) :
    ∃ (gamma0 : {g : ℝ // 0 < g ∧ g ≤ (1 : ℝ) / 32}) (kappa1 C : ℝ),
      0 < kappa1 ∧
      ∀ (gamma : ℝ), 0 < gamma ∧ gamma ≤ gamma0.1 →
        ∀ (P : ProbabilityMeasure (ShellSequence d)) (hP : ShellLaw d gamma cstar P),
          ∃ s0 : ℤ → ℝ,
            (∀ m : ℤ, 0 < s0 m ∧
              Tendsto (fun nu => (effectiveDiffusivity P hP m nu : ℝ))
                (Filter.comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (s0 m)) ∧
              s0 m = Real.rpow 3 (gamma * (m : ℝ)) * s0 0) ∧
            |s0 0 - Real.sqrt (cstar / gamma)| ≤ C * Real.sqrt gamma * |Real.log gamma| * s0 0 ∧
            ∀ (m : ℤ) (nu : {v : ℝ // 0 < v}),
              nu.1 ≤ Real.sqrt (cstar / gamma) * Real.rpow 3 (gamma * (m : ℝ)) →
              |(effectiveDiffusivity P hP m nu : ℝ) - s0 m| ≤
                C * s0 m * Real.rpow (nu.1 / s0 m) kappa1 :=
  inviscidEffectiveDiffusivity_givenR_cond Reinsert.reinsertionStmt_holds d _hd cstar _hcstar

end SpontaneousStochasticity.Provider
