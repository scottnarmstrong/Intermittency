module

import QuenchedIntermittency.Provider.structureFn_scale_comparison
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.tau
public import IntermittentField.Frozen.Defs.structureFn

/-! # `structureFn_scale_comparison`

Source: *Quenched intermittency*, `sections/03-moments.tex:110-132`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open IntermittentField
open scoped ENNReal

namespace QuenchedIntermittency

/-- Lemma 5.5, with a single constant for the residue estimate, comparison within one block,
and almost monotonicity between ordered scales. -/
theorem structureFn_scale_comparison (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (κ : ℝ) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ C cw : ℝ, 1 ≤ C ∧ cw ∈ Set.Ioc 0 1 ∧
    ∀ Cmol ≥ (0 : ℝ), ∃ γflat ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ cflat ∈ Set.Ioc 0 cw, ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ cflat γflat →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e' : Vec d, vecNorm e' = 1 →
      let h := blockLength κ γ
      (∀ r : ℕ, (r : ℤ) < h → ∀ b₁ b : ℕ, b₁ ≤ b →
        let m₁ := residueScale n h r b₁
        let m := residueScale n h r b
        ∀ (hm₁ : n + 2 ≤ m₁) (hm : n + 2 ≤ m),
          0 < structureFn M e' p m₁ n hm₁ ∧ structureFn M e' p m₁ n hm₁ < ⊤ ∧
          0 < structureFn M e' p m n hm ∧ structureFn M e' p m n hm < ⊤ ∧
          |Real.log ((structureFn M e' p m n hm).toReal / (structureFn M e' p m₁ n hm₁).toReal) -
              growthExponent d p * tau M.nu γ cstar m₁ (m - m₁).toNat| ≤
            C * p * Real.sqrt γ + C * ((b : ℝ) - b₁) * p ^ 2 * γ) ∧
      (∀ s s' : ℤ, ∀ (hs : n + 2 ≤ s) (hs' : n + 2 ≤ s'), |s - s'| ≤ h →
        ENNReal.ofReal (C ^ (-p)) * structureFn M e' p s' n hs' ≤ structureFn M e' p s n hs ∧
        structureFn M e' p s n hs ≤ ENNReal.ofReal (C ^ p) * structureFn M e' p s' n hs') ∧
      (∀ s₁ s₂ : ℤ, ∀ (h₁ : n + 2 ≤ s₁) (h₂ : s₁ ≤ s₂),
        structureFn M e' p s₁ n h₁ ≤
          2 * ENNReal.ofReal (C ^ p) * structureFn M e' p s₂ n (h₁.trans h₂)) :=
  by exact QuenchedIntermittency.Provider.structureFn_scale_comparison d hd cstar hcstar κ hκ

end QuenchedIntermittency
