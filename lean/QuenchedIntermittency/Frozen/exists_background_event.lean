module

import QuenchedIntermittency.Provider.exists_background_event
public import AnomalousScaling.Exports.Ellipticity
public import AnomalousScaling.Frozen.Defs.cutoffSum
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.CountGeo.ShellSize
public import QuenchedIntermittency.Frozen.Defs.Separation_qibTilde

/-! # `exists_background_event`

Source: *Quenched intermittency*, `sections/08-separation.tex:8-16`. -/

public section

open Filter MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open QuenchedIntermittency.Separation
open scoped ENNReal

namespace QuenchedIntermittency

/-- Lemma 10.1. A measurable event with the stated probability has locally uniform
cutoff convergence, small centered homogenization errors and bounded normalized shell sizes. -/
theorem exists_background_event (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ B γ₁ : ℝ, 1 ≤ B ∧ 0 < γ₁ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ → γ ≤ 1 / 4 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ n m : ℤ, n ≤ m → ∃ G : Set (ℤ → ShellField d), MeasurableSet G ∧
        ENNReal.ofReal (Real.exp (-B * ((m : ℝ) - n + 1))) ≤ M.P.toMeasure G ∧
        ∀ ω ∈ G,
          (∀ (l ell : ℤ) (i j : Fin d),
            TendstoUniformlyOn
              (fun q x ↦ Cutoff.finiteLowerCutoff l q ω x i j)
              (fun x ↦ cutoffSum l ω x i j) atTop (cube (0 : Vec d) ell)) ∧
          (∀ r : ℤ, n ≤ r → r ≤ m →
            homogErrorS (1 / 64) 1 0 r (qibTilde M.nu ω m r) (sigmaBar M r) ≤ B * Real.sqrt γ) ∧
          (∀ k : ℤ, n ≤ k → k ≤ m → countShellSup γ k (cube 0 k) (ω k) ≤ ENNReal.ofReal B) :=
  by exact QuenchedIntermittency.Provider.exists_background_event d hd cstar _hcstar

end QuenchedIntermittency
