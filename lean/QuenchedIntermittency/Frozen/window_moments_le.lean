module

import QuenchedIntermittency.Provider.window_moments_le
public import IntermittentField.Frozen.Defs.structureFn
public import Mathlib.Order.CompletePartialOrder
public import QuenchedIntermittency.Frozen.Defs.Moments_cubeOscAvg
public import QuenchedIntermittency.Frozen.Defs.Moments_windowCellAvg

/-! # `window_moments_le`

Source: *Quenched intermittency*, `sections/03-moments.tex:69-81, sections/03-moments.tex:90-94`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Root.Algebra
open AnomalousScaling.Weighted IntermittentField QuenchedIntermittency.Moments
open scoped ENNReal

namespace QuenchedIntermittency

/-- Proposition 5.4, both window estimates with a common constant, including the product
estimate for one or two separated windows. -/
theorem window_moments_le (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (κ : ℝ) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ C Cδ cw : ℝ, 1 ≤ C ∧ 1 ≤ Cδ ∧ cw ∈ Set.Ioc 0 1 ∧
    ∀ Cmol ≥ (0 : ℝ), ∃ γflat ∈ Set.Ioc (0 : ℝ) (1 / 256),
    ∀ cflat ∈ Set.Ioc 0 cw, ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ cflat γflat →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ n : ℤ, molecularRatio M.nu γ cstar (n + 2) ≤ Cmol / blockLength κ γ →
    ∀ e' : Vec d, vecNorm e' = 1 →
    ∀ (l : ℤ) (hl : n + 2 ≤ l),
      (∀ w : Window d, w.rot = 1 → w.scale = l →
        ∀ lbar : ℤ, l ≤ lbar → ∀ e'' : Vec d, vecNorm e'' = 1 →
          (∫⁻ ω, flatObservable (sigmaBar M) Cδ M.nu n e'' p lbar w ω ∂M.P.toMeasure) ≤
            ENNReal.ofReal (C ^ p) * structureFn M e' p l n hl) ∧
      (∀ jd : ℕ, IsLeast {j : ℕ | 4 ≤ j ∧
          1 + (rhoC d + 4) * Real.sqrt d ≤ (3 : ℝ) ^ j / 2} jd →
        ∀ m : ℤ, l ≤ m → ∀ r : ℕ, 1 ≤ r → r ≤ 2 →
        ∀ (w : Fin r → Window d) (x : Fin r → Vec d),
          ∀ hw : ∀ a, (w a).rot = 1 ∧ (w a).scale = l,
          (∀ a, (∃ k : Fin d → ℤ, x a = latticePt l k) ∧
            ∀ k : Fin d → ℤ, ‖(w a).centre - x a‖ ≤ ‖(w a).centre - latticePt l k‖) →
          Pairwise (fun a b ↦ (3 : ℝ) ^ (l + jd + 5) < ‖(w a).centre - (w b).centre‖) →
          ∀ hcl : ∀ a, closure (cube (x a) (l + jd + 4)) ⊆ cube 0 m,
          ∀ hI : ∀ a, cube (w a).centre ((w a).scale - 2) ⊆ cube 0 m,
          ∀ ξ : Vec d, vecNorm ξ = 1 →
            (∫⁻ ω, ∏ a, windowCellAvg M n m p (w a) (hl.trans_eq (hw a).2.symm) (hI a) ξ ω
              ∂M.P.toMeasure) ≤
              ENNReal.ofReal (C ^ p) * structureFn M e' p l n hl ^ r *
                ∑ b, (∫⁻ ω, cubeOscAvg M (l + jd) m (x b) ξ (subset_closure.trans (hcl b)) ω ^
                  (10 / 7 * ((r : ℝ) * p)) ∂M.P.toMeasure) ^ (7 / 10 : ℝ)) :=
  by exact QuenchedIntermittency.Provider.window_moments_le d hd cstar hcstar κ hκ

end QuenchedIntermittency
