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
public import AnomalousScaling.Frozen.Defs.pairCellAvg
public import AnomalousScaling.Frozen.Defs.matInner
import AnomalousScaling.FirstOrder.Decoupling.Main
import AnomalousScaling.Frozen.coarse_slope_decoupling_indep

/-!
# Theorem 3.18: coarse-slope decoupling

Proof of `AnomalousScaling.coarse_slope_decoupling`: the special case of the generalized theorem
`AnomalousScaling.coarse_slope_decoupling_indep` with a one-point independent factor and the pair map the average of
the cell maps (`AnomalousScaling.FirstOrder.coarse_slope_decoupling_of_indep_stmt`).
-/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

/-- AZ Theorem 3.18 (decoupling of the coarse slope). -/
theorem coarse_slope_decoupling (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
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
      (Φ : ∀ i : pairIndex d n L' L m, pairCells d n L' i.1 → (ℤ → ShellField d) → Mat d → Mat d),
      (∀ i y A, Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')] fun ω ↦ Φ i y ω A) →
      (∀ i y, ∀ᵐ ω ∂M.P.toMeasure, ∀ A A' : Mat d,
        Book.Ch02.matrixOperatorNorm (Φ i y ω A) ≤
          Real.exp ((p - 1) * Book.Ch02.matrixOperatorNorm (A - 1)) *
            ((structureFunction M n e e' p L').toReal + Book.Ch02.vecNorm (obsGrand M hs e' y ω) ^ p) ∧
        Book.Ch02.matrixOperatorNorm (Φ i y ω A - Φ i y ω A') ≤
          p * Real.exp ((p - 2) * (Book.Ch02.matrixOperatorNorm (A - 1) +
              Book.Ch02.matrixOperatorNorm (A - A'))) * Book.Ch02.matrixOperatorNorm (A - A') *
            ((structureFunction M n e e' p L').toReal + Book.Ch02.vecNorm (obsGrand M hs e' y ω) ^ p)) →
      Integrable (fun ω ↦ pairCellAvg fun i y ↦ matInner (Φ i y ω (laggedFactor M hs i ω))
        (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)) M.P.toMeasure ∧
      |∫ ω, pairCellAvg (fun i y ↦ matInner (Φ i y ω (laggedFactor M hs i ω))
          (coarseSlope M hs i ω - ∫ ω', coarseSlope M hs i ω' ∂M.P.toMeasure)) ∂M.P.toMeasure| ≤
        C * p * γ * (structureFunction M n e e' p L').toReal :=
  AnomalousScaling.FirstOrder.coarse_slope_decoupling_of_indep_stmt AnomalousScaling.coarse_slope_decoupling_indep d hd cstar hcstar κ hκ

end
end AnomalousScaling.Provider
