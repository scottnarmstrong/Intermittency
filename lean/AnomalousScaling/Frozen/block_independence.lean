module

import AnomalousScaling.Provider.block_independence
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.sigmaLE
public import AnomalousScaling.Frozen.Defs.sigmaIoc
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.laggedDelta
public import AnomalousScaling.Frozen.Defs.grandCell

/-! # `block_independence` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

/-- AZ Proposition 3.13 (independence and the lagged factor). -/
theorem block_independence (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ J₁ : ℕ, ∀ J j J₀ : ℕ, J₁ ≤ J → 2 * J + 2 ≤ j → J₀ = j + J + 1 →
    (∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      haveI := neZero_of_model M
      ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
      ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
        L = residueScale n (blockLength κ M.gamma) r (b - 1) →
        L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
      ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
        Measurable[sigmaIoc M L m] (blockFresh M hs i) ∧
        Measurable[sigmaIoc M L' m] (laggedFactor M hs i) ∧
        Measurable[sigmaLE M L (cube (latticePt n i.1.1) L)]
          (fun ω (y : {y : Fin d → ℤ // y - i.1.1 ∈ cellIndex d n (L - 2)}) ↦
            cellMatrix M.nu_pos (by omega : n + 2 ≤ L) y.2 ω) ∧
        Measurable[sigmaLE M L' (cube (latticePt n i.1.2) L')]
          (fun ω (y : pairCells d n L' i.1) ↦ grandCell M hs y ω) ∧
        Indep (MeasurableSpace.comap (blockFresh M hs i) inferInstance) (sigmaLE M L Set.univ)
          M.P.toMeasure ∧
        Indep (MeasurableSpace.comap (laggedFactor M hs i) inferInstance) (sigmaLE M L' Set.univ)
          M.P.toMeasure) ∧
    ∃ c₀ γ₀ A₁ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < γ₀ ∧ γ₀ ≤ 1 ∧ 1 ≤ A₁ ∧ 1 ≤ C ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ 1 / 256 →
    ∀ p' : ℝ, 1 ≤ p' → p' ^ 2 * γ * (j + 1) * blockLength κ γ ≤ c₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (r : Fin (blockLength κ M.gamma).toNat) (b : ℕ), J₀ ≤ b →
    ∀ m L L' : ℤ, m = residueScale n (blockLength κ M.gamma) r b →
      L = residueScale n (blockLength κ M.gamma) r (b - 1) →
      L' = residueScale n (blockLength κ M.gamma) r (b - 1 - j) →
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (k : ℤ), L' < k → k ≤ m →
      ∫ ω, laggedFactor M hs i ω ∂M.P.toMeasure = 1 ∧
      AEStronglyMeasurable (laggedDelta M hs i k) M.P.toMeasure ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1)) 4
          M.P.toMeasure ^ 2 ≤ ENNReal.ofReal (C * γ * (j + 1) * blockLength κ γ) ∧
      eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (laggedDelta M hs i k ω)) 4 M.P.toMeasure ≤
        ENNReal.ofReal (C * Real.sqrt γ) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p' *
          (Book.Ch02.matrixOperatorNorm (laggedFactor M hs i ω - 1) +
            Book.Ch02.matrixOperatorNorm (blockFresh M hs i ω) +
            Book.Ch02.matrixOperatorNorm (laggedDelta M hs i k ω)))) ∂M.P.toMeasure ≤
        ENNReal.ofReal A₁ :=
  by exact AnomalousScaling.Provider.block_independence d hd cstar hcstar κ hκ

end

end AnomalousScaling
