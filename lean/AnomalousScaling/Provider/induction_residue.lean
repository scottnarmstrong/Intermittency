module

public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.growthExponent
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.tau
import AnomalousScaling.Proof.Induction.Residue

/-! Proof of the theorem `induction_residue` (Lemma 4.2), from `AnomalousScaling.Proof.induction_residue`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.Provider

noncomputable section

theorem induction_residue (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) (j J₀ : ℕ)
    (hj : 4 ≤ j) (hJ₀ : j + 2 ≤ J₀) :
    ∀ C : ℝ, 1 ≤ C → ∃ C' : ℝ,
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 / 256 →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n : ℤ) (e e' : Vec d), Book.Ch02.vecNorm e = 1 → Book.Ch02.vecNorm e' = 1 →
    ∀ p : ℝ, 2 ≤ p → ∀ r : Fin (blockLength κ M.gamma).toNat,
      γ * blockLength κ γ ^ 9 ≤ 1 → C' * p ^ 2 * γ * blockLength κ γ ≤ 1 →
      C' * (1 + molecularRatio M.nu γ cstar (n + 2)) ≤ blockLength κ γ →
      (∀ g : ℕ, (g : ℤ) ≤ J₀ * blockLength κ γ →
        0 < structureFunction M n e e' p (n + 2 + g) ∧
        structureFunction M n e e' p (n + 2 + g) < ⊤ ∧
        |Real.log ((structureFunction M n e e' p (n + 2 + g)).toReal /
            (structureFunction M n e e' p (n + 2)).toReal) -
          growthExponent d p * tau M.nu γ cstar (n + 2) g| ≤ C * p * Real.sqrt γ) →
    ∀ β μ : ℕ → ℝ, (∀ a, |β a| ≤ C * Real.sqrt γ) →
      (∀ b, J₀ ≤ b → |μ b| ≤ C * γ * blockLength κ γ ^ 4) →
      (∀ b, J₀ ≤ b → |(1 + β (b - 1 - j)) * μ b - β b + β (b - 1)| ≤ C * γ) →
      (∀ b : ℕ, J₀ ≤ b → AlmostMonotone M n e e' p κ r 2 (b - 1) →
        structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r b) < ⊤ ∧
        |(structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r b)).toReal -
            Real.exp (growthExponent d p * tau M.nu γ cstar
              (residueScale n (blockLength κ M.gamma) r (b - 1)) (blockLength κ γ).toNat) *
              (structureFunction M n e e' p
                (residueScale n (blockLength κ M.gamma) r (b - 1))).toReal -
            p * μ b * (structureFunction M n e e' p
              (residueScale n (blockLength κ M.gamma) r (b - 1 - j))).toReal| ≤
          C * p ^ 2 * γ * (structureFunction M n e e' p
            (residueScale n (blockLength κ M.gamma) r (b - 1))).toReal) →
      (∀ b : ℕ, AlmostMonotone M n e e' p κ r (3 / 2) b) ∧
      ∀ b : ℕ, J₀ ≤ b →
        |Real.log ((structureFunction M n e e' p (residueScale n (blockLength κ M.gamma) r b)).toReal /
            (structureFunction M n e e' p
              (residueScale n (blockLength κ M.gamma) r (J₀ - 1))).toReal) -
          growthExponent d p * ∑ a ∈ Finset.Icc J₀ b, tau M.nu γ cstar
            (residueScale n (blockLength κ M.gamma) r (a - 1)) (blockLength κ γ).toNat| ≤
          C' * p * Real.sqrt γ + C' * (b - J₀ + 1) * p ^ 2 * γ :=
  AnomalousScaling.Proof.induction_residue d hd cstar hcstar κ hκ j J₀ hj hJ₀

end

end AnomalousScaling.Provider
