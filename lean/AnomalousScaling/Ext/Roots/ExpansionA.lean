module

public import AnomalousScaling.Root.ExpA.Estimate
/-!
# Errors near a root from order one

This module retains the original explicit range binders for AZ Theorem 7.2(a)
as used in *The multifractal structure*, Section 6.1.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.Root

/-- **t.root.expansion(a)** (`07:98-106`) for `1 ≤ p ≤ c (γh)^{-1/2}`: the statement of
`root_expansion_a` with the range `𝓡_1(c, γ₀)` of *The multifractal structure* in place of
`admissibleRange`. -/
theorem root_expansion_a_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1) :
    ∃ Chom₀ : ℝ, 8 ≤ Chom₀ ∧ ∀ Chom : ℝ, Chom₀ ≤ Chom →
      ∀ (Nstar : ℕ) (s₀ : ℝ), s₀ ∈ Set.Ioc 0 (1 / 32) →
      ∀ cT ∈ Set.Ioc (0 : ℝ) 1, ∀ Ct : ℝ, 1 ≤ Ct →
        ∃ C c₀ : ℝ, 1 ≤ C ∧ c₀ ∈ Set.Ioc 0 1 ∧
          ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
            ∀ (γ p : ℝ), 0 < γ → γ ≤ γ₀ → 1 ≤ p →
              p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
              ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
                ∀ (V : Window d) (cV : ℤ) (T : Finset ℤ),
                  let h := (blockLength κ γ).toNat
                  IsRoot h Nstar V cV T →
                  ∀ (x : Vec d) (i L : ℤ),
                    (∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (V.scale - 2) • fun a ↦ (z a : ℝ)) →
                    V.scale ≤ i → i ≤ V.scale + (Nstar : ℤ) * h + 10 → V.scale ≤ L →
                    ∀ s ∈ Set.Icc s₀ (1 / 4), ∀ (CX δcnt ε₀ : ℝ) (D aStar : ℕ), 3 ≤ D →
                      let rs := rStar cT cstar γ h
                      let R : Mat d := V.rot
                      let Y := fun ω ↦ ENNReal.ofReal (homogErrorS s R x i
                        (fun z ↦ coeffField M.nu L ω z - rootCutoffShift M.nu R x i L ω)
                        (Annealed.sigmaBar M (min i L)))
                      ∃ (ι : Type) (hι : Countable ι),
                        let : Countable ι := hι
                        ∃ E : RootExpansion M M.nu γ (fun l ↦ Annealed.sigmaBar M l)
                            CX δcnt ε₀ h T V cV s₀ rs ι Y,
                          (∀ j, (E.index j).Admissible D aStar ∧ (E.index j).rate = 0 ∧
                            ∃ n ≤ 3, (E.index j).factors = List.replicate n ((.plus, true), 0)) ∧
                          (¬ V.IsNear (rotCube R x i) → ∀ j, (E.index j).factors = []) ∧
                          ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
                            let t := max (0 : ℝ) ((i : ℝ) - L)
                            let cs := min s (2 * Chom * Real.log 3)⁻¹
                            E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                              ENNReal.ofReal (C * Real.sqrt (max p q * γ) *
                                ((1 + t) * (3 : ℝ) ^ (-cs * t) + Real.sqrt γ)) := by
  simpa only [pressureRange, Set.mem_ofPred_eq, and_imp] using
    root_expansion_a_pressure d hd cstar κ hcstar hκ

end AnomalousScaling.Root
