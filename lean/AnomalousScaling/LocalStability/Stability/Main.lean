module

public import AnomalousScaling.Interfaces.TwoLevel
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.admissibleRange
public import AnomalousScaling.Frozen.Defs.AlmostMonotone
public import AnomalousScaling.Frozen.Defs.residueScale
public import AnomalousScaling.Frozen.Defs.obsGrand
public import AnomalousScaling.Frozen.Defs.condSlope
public import AnomalousScaling.Frozen.Defs.farSigma
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.LocalStability.Stability.Conditional
import AnomalousScaling.Ext.LocalStab.Main

/-! Local stability in the original range. -/

public section

open MeasureTheory ProbabilityTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal Matrix.Norms.Elementwise

namespace AnomalousScaling.LocalStability

/-- **AZ Theorem 3.17 (local stability)**, from Theorem `t.two.level`(a). -/
theorem local_stability_of_if (htwo : Interfaces.TwoLevelAStmt)
    (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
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
    ∀ (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m),
    Integrable (coarseSlope M hs i) M.P.toMeasure.completion ∧
    ∃ X : (ℤ → ShellField d) → Mat d, Measurable[farSigma M i] X ∧
      Integrable X M.P.toMeasure.completion ∧
      ∫⁻ ω, (structureFunction M n e e' p L' + ENNReal.ofReal (cellAvg (pairCells d n L' i.1)
          fun y ↦ Book.Ch02.vecNorm (obsGrand M hs e' y ω) ^ p)) *
        ENNReal.ofReal (Book.Ch02.matrixOperatorNorm (condSlope M hs i ω - X ω))
          ∂M.P.toMeasure.completion ≤
        ENNReal.ofReal (C * p * γ) * structureFunction M n e e' p L' := by
  have _ := htwo
  rcases local_stability_of_one_le d hd cstar hcstar κ hκ with ⟨J₁, hJ₁⟩
  refine ⟨J₁, ?_⟩
  intro J j J₀ hJ hj hJ₀
  rcases hJ₁ J j J₀ hJ hj hJ₀ with ⟨C, c₀, hC, hc₀, hc₀1, H⟩
  refine ⟨C, c₀, hC, hc₀, hc₀1, ?_⟩
  intro c hpos hle
  rcases H c hpos hle with ⟨γ₀, hγ₀, hγ₀1, hstab⟩
  exact ⟨γ₀, hγ₀, hγ₀1, fun γ p hr ↦ hstab γ p (admissibleRange_subset_pressureRange κ c γ₀ hr)⟩

end AnomalousScaling.LocalStability
