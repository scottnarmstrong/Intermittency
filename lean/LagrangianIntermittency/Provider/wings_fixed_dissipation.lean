module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.height
public import LagrangianIntermittency.Frozen.Defs.dissipation
import LagrangianIntermittency.Similarity.WingsDissipation.Cube
import LagrangianIntermittency.Similarity.WingsGradient.Wings

/-! Proof of `LagrangianIntermittency.wings_fixed_dissipation` (Theorem 3.11(a) for
`Z = D_Q[ξ]/σ̄_m`, `sections/04:98-111`): `liwa_wings` (a) on the cube bounds `liwd_cube`,
`x(p) = 2b(2p - 1)`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency.WingsGradient
  LagrangianIntermittency.WingsDissipation
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

theorem wings_fixed_dissipation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (κ : ℝ) (hκ : 2 / 3 < κ ∧ κ < 1) :
    ∃ cflat : ℝ, 0 < cflat ∧ cflat ≤ 1 ∧ ∀ R : ℝ, ∃ γR CR : ℝ, 0 < γR ∧ 0 ≤ CR ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γR → ∀ p : ℝ, 1 ≤ p → p ≤ cflat * (γ * blockLength κ γ) ^ (-(1 / 2 : ℝ)) →
    ∀ M : ℕ → ABKModel d, (∀ N, IsShellModel (M N) γ cstar) → (∀ N, IsRotationInvariant (M N)) →
    (∀ N, (M N).P = (M 0).P) → ∀ m n : ℕ → ℤ, (∀ N, n N + 2 ≤ m N) →
    (∀ N, molecularRatio (M N).nu γ cstar (n N + 2) ≤ R) →
    Tendsto (fun N ↦ height (M N).nu γ cstar (m N) (n N)) atTop atTop →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
      let b : ℝ := 1 / (d + 2)
      let x : ℝ := 2 * b * (2 * p - 1)
      let I : ℝ := (x + 2 * b) ^ 2 / (8 * b)
      let H : ℕ → ℝ := fun N ↦ height (M N).nu γ cstar (m N) (n N)
      let Pr : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2))
        fun y ↦ if Real.exp (x * H N) ≤
          dissipation (M N) (m N) (cube (latticePt (n N) y) (n N)) ξ ω / sigmaBar (M N) (m N)
          then 1 else 0) ∂(M N).P.toMeasure
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        ENNReal.ofReal (Real.exp (H N * (-I * (1 + CR / Real.sqrt (blockLength κ γ)) - ε))) ≤
          Pr N) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
        Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I * (1 - CR / blockLength κ γ) + ε)))) := by
  exact (liwa_wings (S := fun γ ↦ 0 < γ) (Q := fun _ _ ↦ liwa_dissFrac) (w := fun p ↦ p)
    (α := -(2 * (1 / (d + 2))))
    (I := fun y ↦ (y + 2 * (1 / (d + 2))) ^ 2 / (8 * (1 / (d + 2))))
    (liwd_cube d hd cstar hcstar κ hκ) (fun _ h ↦ h) (by positivity) one_pos hκ.1 (fun _ ↦ by ring)
    (fun _ ↦ by field_simp; ring) rfl).1

end

end LagrangianIntermittency.Provider
