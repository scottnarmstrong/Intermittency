module

public import AnomalousScaling.Root.ExpB.Estimate
/-!
# Inverse ellipticities near a root from order one

This module retains the original explicit range binders for AZ Theorem 7.2(b)
as used in *The multifractal structure*, Section 6.1.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root.Algebra
open scoped ENNReal Pointwise Classical

namespace AnomalousScaling.Root

/-- **t.root.expansion(b)** (`07:108-116`) for `1 ≤ p ≤ c (γh)^{-1/2}`: the statement of
`root_expansion_b` with the range `𝓡_1(c, γ₀)` of *The multifractal structure* in place of
`admissibleRange`. -/
theorem root_expansion_b_of_one_le (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar κ : ℝ)
    (hcstar : cstar ∈ Set.Ioc 0 (3 / 2)) (hκ : κ ∈ Set.Ioo (2 / 3) 1)
    (Nstar : ℕ) (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Ioc 0 (1 / 32))
    (cT : ℝ) (hcT : cT ∈ Set.Ioc (0 : ℝ) 1) (Ct : ℝ) (hCt : 1 ≤ Ct) :
    ∃ (Cb : ℝ → ℝ) (c₀ : ℝ), (∀ C_Q ≥ 1, 1 ≤ Cb C_Q) ∧ c₀ ∈ Set.Ioc 0 1 ∧
      ∀ c ∈ Set.Ioc (0 : ℝ) c₀, ∃ γ₀ : ℝ, γ₀ ∈ Set.Ioc 0 (1 / 256) ∧
        ∀ (γ p : ℝ), 0 < γ → γ ≤ γ₀ → 1 ≤ p →
          p ≤ c * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
          ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
            ∀ (V : Window d) (cV : ℤ) (T : Finset ℤ),
              let h := (blockLength κ γ).toNat
              IsRoot h Nstar V cV T →
              let rs := rStar cT cstar γ h
              let R : Mat d := V.rot
              ∀ (L : ℤ), V.scale ≤ L → ∀ C_Q : ℝ, 1 ≤ C_Q →
                ∀ (l₁ l₂ l₃ : ℤ), l₁ ≤ l₂ → V.scale < l₁ →
                  l₂ ≤ V.scale + (Nstar : ℤ) * h + 9 → l₁ ≤ l₃ → l₃ ≤ l₁ + (Nstar : ℤ) * h →
                  ∀ (Q : ℤ → Finset (Vec d)),
                    (∀ l ≤ l₂, ∀ x ∈ Q l, l + 1 ≤ L - 1 ∧
                      ∃ z : Fin d → ℤ, x = (3 : ℝ) ^ (if l ≤ V.scale then l else V.scale - 2) •
                        fun i ↦ (z i : ℝ)) →
                    (∀ l ≤ l₂, ((Q l).card : ℝ) ≤ C_Q *
                      (3 : ℝ) ^ ((d : ℝ) * max 0 ((l₃ : ℝ) - l))) →
                    (∀ l, V.scale < l → l ≤ l₂ →
                      (((Q l).filter fun x ↦ V.IsNear (rotCube R x (l + 1))).card : ℝ) ≤ C_Q) →
                    ∀ (w : ℤ → ℝ), (∀ l ≤ l₂, 0 ≤ w l) →
                      (∀ l ≤ l₁, w l ≤ 9 * (3 : ℝ) ^ (-((l₁ - l : ℤ) : ℝ))) →
                      (∀ l, l₁ < l → l ≤ l₂ → w l ≤ 9 * (3 : ℝ) ^ (-((l₂ - l : ℤ) : ℝ))) →
                      ∀ (CX δcnt ε₀ : ℝ) (D aStar : ℕ), 3 ≤ D →
                        let Y := fun ω ↦ (1 + ∑' l : Set.Iic l₂, ENNReal.ofReal (w l) *
                          ⨆ x : Q l, rootInverseEllipticity M R x l (l + 1) L ω) ^ (1 / 2 : ℝ)
                        ∃ E : RootExpansion M M.nu γ (fun l ↦ Annealed.sigmaBar M l)
                            CX δcnt ε₀ h T V cV s₀ rs (Fin 4) Y,
                          (∀ j, (E.index j).Admissible D aStar ∧ (E.index j).rate = 0 ∧
                            (E.index j).factors = List.replicate j.val ((.plus, true), 0)) ∧
                          ∀ q ∈ Set.Icc 1 (c₀ / (γ * (h : ℝ) ^ 2)),
                            E.norm CX (radiusProfile Ct p γ rs) (ENNReal.ofReal q) ≤
                              ENNReal.ofReal (Cb C_Q) := by
  simpa only [pressureRange, Set.mem_ofPred_eq, and_imp] using
    root_expansion_b_pressure d hd cstar κ hcstar hκ Nstar s₀ hs₀ cT hcT Ct hCt

end AnomalousScaling.Root
