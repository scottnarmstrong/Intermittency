module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.laggedFactor
public import AnomalousScaling.Frozen.Defs.coarseSlope
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.matInner
import AnomalousScaling.FirstOrder.Decoupling.Indep
import AnomalousScaling.Frozen.one_shell_changes
import AnomalousScaling.Frozen.local_stability

/-!
# Theorem 3.18, generalized

Proof of `AnomalousScaling.coarse_slope_decoupling_indep`:
`AnomalousScaling.FirstOrder.coarse_slope_decoupling_indep_of_if` applied to the Proposition 3.16 and Theorem 3.17.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

/-- AZ Theorem 3.18 (decoupling of the coarse slope), generalized: one test map per pair, which may depend on an independent random element. -/
theorem coarse_slope_decoupling_indep (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    ∃ C c₀ : ℝ, 1 ≤ C ∧ 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 / 256 ∧ ∀ γ p : ℝ, (γ, p) ∈ admissibleRange κ c γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      AlmostMonotone M n e e' p κ r 2 (b - 1) →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m)
      (Ω' : Type) [MeasurableSpace Ω'] (μ' : Measure Ω') [IsProbabilityMeasure μ']
      (Φ : pairIndex d n L' L m → (ℤ → ShellField d) × Ω' → Mat d → Mat d),
      (∀ i A, Measurable[(sigmaLE M L' (cube (latticePt n i.1.2) L')).prod ‹MeasurableSpace Ω'›]
        fun z ↦ Φ i z A) →
      (∀ i, ∀ᵐ z ∂M.P.toMeasure.prod μ', ∀ A A' : Mat d,
        Book.Ch02.matrixOperatorNorm (Φ i z A) ≤
          Real.exp ((p - 1) * Book.Ch02.matrixOperatorNorm (A - 1)) *
            ((structureFunction M n e e' p L').toReal + cellAvg (pairCells d n L' i.1)
              fun y ↦ Book.Ch02.vecNorm (obsGrand M hs e' y z.1) ^ p) ∧
        Book.Ch02.matrixOperatorNorm (Φ i z A - Φ i z A') ≤
          p * Real.exp ((p - 2) * (Book.Ch02.matrixOperatorNorm (A - 1) +
              Book.Ch02.matrixOperatorNorm (A - A'))) * Book.Ch02.matrixOperatorNorm (A - A') *
            ((structureFunction M n e e' p L').toReal + cellAvg (pairCells d n L' i.1)
              fun y ↦ Book.Ch02.vecNorm (obsGrand M hs e' y z.1) ^ p)) →
      Integrable (fun z ↦ (∑ᶠ i, matInner (Φ i z (laggedFactor M hs i z.1))
          (coarseSlope M hs i z.1 - ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure)) /
            Nat.card (pairIndex d n L' L m)) (M.P.toMeasure.prod μ') ∧
      |∫ z, (∑ᶠ i, matInner (Φ i z (laggedFactor M hs i z.1))
          (coarseSlope M hs i z.1 - ∫ ω, coarseSlope M hs i ω ∂M.P.toMeasure)) /
            Nat.card (pairIndex d n L' L m) ∂M.P.toMeasure.prod μ'| ≤
        C * p * γ * (structureFunction M n e e' p L').toReal :=
  AnomalousScaling.FirstOrder.coarse_slope_decoupling_indep_of_if AnomalousScaling.one_shell_changes AnomalousScaling.local_stability d hd cstar hcstar κ hκ

end
end AnomalousScaling.Provider
