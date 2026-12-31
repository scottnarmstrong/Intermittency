module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.height
import LagrangianIntermittency.Similarity.WingsGradient.Cube
import LagrangianIntermittency.Similarity.WingsGradient.Wings

/-! Proof of `LagrangianIntermittency.wings_joint_gradient` (Theorem 3.11(b) for `Z = |𝔹_Q ξ|`,
`sections/04:113`): `liwa_wings` (b) on the cube bounds `liwa_cube` at `κ = 3/4`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField LagrangianIntermittency.WingsGradient
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace LagrangianIntermittency.Provider

noncomputable section

variable {d : ℕ}

theorem wings_joint_gradient (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R)
    (hH : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop atTop)
    (ξ : Vec d) (hξ : Book.Ch02.vecNorm ξ = 1) :
    haveI : NeZero d := ⟨by omega⟩
    let a : ℝ := d / (2 * (d + 2))
    let b : ℝ := 1 / (d + 2)
    let H : ℕ → ℝ := fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)
    ∀ x : ℝ, a + 2 * b ≤ x →
      let I : ℝ := (x - a) ^ 2 / (2 * b)
      let Pr : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2))
        fun y ↦ if Real.exp (x * H N) ≤ Book.Ch02.vecNorm
          (matVecMul (cubeMatrix (M N).nu_pos (m N) 0 (cube (latticePt (n N) y) (n N)) ω) ξ)
          then 1 else 0) ∂(M N).P.toMeasure
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ENNReal.ofReal (Real.exp (H N * (-I - ε))) ≤ Pr N) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I + ε)))) := by
  have : NeZero d := ⟨by omega⟩
  exact (liwa_wings (S := fun γ ↦ 0 < γ) (Q := fun _ _ ↦ cubeFrac) (w := fun p ↦ p)
    (I := fun y ↦ (y - d / (2 * (d + 2))) ^ 2 / (2 * (1 / (d + 2))))
    (y₀ := d / (2 * (d + 2)) + 2 * (1 / (d + 2)))
    (liwa_cube d hd cstar hcstar (3 / 4) ⟨by norm_num, by norm_num⟩) (fun _ h ↦ h)
    (by positivity) two_pos
    (by norm_num) (fun _ ↦ rfl) (fun _ ↦ by field_simp; ring) (by ring)).2
    R γ hγ hγ0 M hM hRot m n hn hϱ hH ξ hξ

end

end LagrangianIntermittency.Provider
