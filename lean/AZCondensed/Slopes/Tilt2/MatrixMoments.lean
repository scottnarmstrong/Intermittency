module

public import AZCondensed.Frozen.Defs.freshPairMatrix
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.threeScaleLadder
public import AZCondensed.Frozen.Defs.blockLength
public import AZCondensed.Frozen.Defs.cellIndex
public import Algsuperdiff.Section4.Support.Events
public import Homogenization.Book.Ch02.Theorems.MatrixOperatorNorm
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import AZCondensed.Slopes.Tilt.MatrixMoments
import AZCondensed.Slopes.Conditional.Ladder

/-! # Fresh matrix moments on the descending ladder. -/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open scoped ENNReal

namespace AZCondensed.Slopes

variable {d : ℕ}

/-- Equation (8.21). The fresh factors and their product have small operator-norm moments for every
triple. -/
theorem threeScale_fresh_pair_matrix_moments_of_inputs (J : ℕ) (hJ : 64 ≤ J) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (e_g_fresh_moments : ∀ (cstar : ℝ)
    (_hcstar : 0 < cstar ∧ cstar ≤ 3 / 2),
    ∃ C C' γ₀ : ℝ, 0 < C ∧ 0 < C' ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ (γ : ℝ), 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (m : ℤ) (g : ℕ) (U : Set (Vec d)),
      NullMeasurableSet U volume → U ⊆ cube z m → 0 < volume U →
    (∀ x ∈ U, ∀ a ∈ frontier (cube z m), (3 : ℝ) ^ m / 4 ≤ Book.Ch02.vecNorm (x - a)) →
    ∀ q : ℝ, 1 ≤ q →
    let L : ℤ := m - g
    let B := C * Real.sqrt q * (sigmaBar M L)⁻¹ *
      Real.sqrt (∑ k ∈ Finset.Ioc L m, (3 : ℝ) ^ (2 * γ * k))
    AEStronglyMeasurable (fun ω ↦ volumeAverageMat U (freshTensor M z m g ω)) M.P.toMeasure ∧
    eLpNorm (fun ω ↦ Book.Ch02.matrixOperatorNorm (volumeAverageMat U (freshTensor M z m g ω)))
        (ENNReal.ofReal q) M.P.toMeasure ≤ ENNReal.ofReal B ∧
      B ≤ C' * Real.sqrt (q * γ * g) * (3 : ℝ) ^ (γ * g)) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧
    ∀ C₀ : ℝ, max 256 (3 * (J : ℝ)) ≤ C₀ →
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ C₀⁻¹ →
    ∀ p : ℝ, 2 ≤ p → p ^ 2 * γ * (blockLength γ : ℝ) ≤ C₀⁻¹ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (n g₀ : ℤ), n + 2 ≤ g₀ → g₀ ≤ n + blockLength γ + 1 →
    ∀ k : ℕ, 3 * J ≤ k →
    let scales := threeScaleLadder n g₀ (blockLength γ) J k
    ∀ (i : ℕ) (m L c : ℤ), scales[i]? = some m → scales[i + 1]? = some L →
      scales[i + 2]? = some c →
    ∀ a ∈ cellIndex d (L - 2) (m - 2), ∀ b ∈ cellIndex d (c - 2) (L - 2),
    ∀ q : ℝ, 1 ≤ q → q ≤ 4 * p →
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let T := fun ω ↦ freshPairMatrix M z z' L c ω - 1
    let P := freshPairMatrix M 0 z m L
    let μ := M.P.toMeasure
    eLpNorm (fun ω ↦ matrixOperatorNorm (T ω)) (ENNReal.ofReal q) μ +
      eLpNorm (fun ω ↦ matrixOperatorNorm (P ω - 1)) (ENNReal.ofReal q) μ +
      eLpNorm (fun ω ↦ matrixOperatorNorm ((1 + T ω) * P ω - 1)) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (C * Real.sqrt (q * γ * (blockLength γ : ℝ))) ∧
    C * Real.sqrt (q * γ * (blockLength γ : ℝ)) ≤ C * Real.sqrt q / p := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ :=
    fresh_pair_matrix_moments_of_inputs J hJ cstar hcstar e_g_fresh_moments
  refine ⟨C, min γ₀ (1 / 4), hC, lt_min hγ₀ (by norm_num), ?_⟩
  intro C₀ hC₀ γ hγ hγmax hγC₀ p hp hr M hM hR n g₀ hg₀ hg₁ k hk scales i m L c hm hL hc
  obtain ⟨_, hgap₁, hgap₂, hgap₃⟩ := threeScaleLadder_triple_bounds hγ
    ((le_min_iff.mp hγmax).2) n g₀ hg₀ hg₁ J k hJ hk i hm hL hc
  exact H C₀ hC₀ γ hγ ((le_min_iff.mp hγmax).1) hγC₀ p hp hr M hM hR
    m L c hgap₁ hgap₂ hgap₃

end AZCondensed.Slopes
