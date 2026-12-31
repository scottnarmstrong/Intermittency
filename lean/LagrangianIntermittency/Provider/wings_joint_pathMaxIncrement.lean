module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.sphereProb
public import LagrangianIntermittency.Frozen.Defs.continuousSolution
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathMaxIncrement
public import LagrangianIntermittency.Frozen.Defs.startAverage
import LagrangianIntermittency.PathWings.Joint.Assembly

/-! Proof of `LagrangianIntermittency.wings_joint_pathMaxIncrement` (Theorem 3.11(b),
`sections/01-statements.tex:260-263`, `sections/04:113`): `ljwing_paths` (b) for the observable `Z =
3^{-n}𝖬*_{τ_n}` with the tilt bounds `ljwing_hcube_max`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

noncomputable section

theorem wings_joint_pathMaxIncrement (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R)
    (hH : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop atTop)
    (π : Measure (Vec d)) [IsProbabilityMeasure π]
    (hπ : π = (sphereProb d).map (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∨
      ∃ i : Fin d, π = Measure.dirac (Pi.single i 1) ∨ π = Measure.dirac (-Pi.single i 1)) :
    let a : ℝ := d / (2 * (d + 2))
    let b : ℝ := 1 / (d + 2)
    let H : ℕ → ℝ := fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)
    ∀ x : ℝ, a + 2 * b ≤ x →
      let I : ℝ := (x - a) ^ 2 / (2 * b)
      let Z : ℕ → (ℤ → ShellField d) × Vec d → ℝ≥0∞ := fun N q ↦
        startAverage (cutoffDiffusion hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N) q.1)
          (cube 0 (m N - 2)) fun w ↦
            if ENNReal.ofReal (Real.exp (x * H N)) ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(n N))) *
                pathMaxIncrement (cube 0 (m N)) (continuousSolution (M N) (m N) q.2 q.1) (diffusiveTime (M N) (n N)).toNNReal w
            then 1 else 0
      let Pr : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ q, Z N q ∂((M N).P.toMeasure.prod π)
      (∀ N, AEMeasurable (Z N) ((M N).P.toMeasure.prod π)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ENNReal.ofReal (Real.exp (H N * (-I - ε))) ≤ Pr N) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I + ε)))) :=
  by
  have : NeZero d := ⟨by omega⟩
  intro a b H x hx
  exact (PathWings.ljwing_paths hd (PathWings.ljwing_hcube_max hd cstar hcstar (3 / 4) ⟨by norm_num, by norm_num⟩)
    (by positivity) two_pos (by norm_num)
    (Z := fun _ hγ M m n e ↦ PathWings.ljwing_Zmax hd hγ M m n e)
    (fun _ hγ M hM m n e ↦ PathWings.ljwing_measurable_Zmax hd hγ M hM hcstar.1 m n e)
    (fun _ hγ π M m n e ↦ PathWings.ljwing_Q_max hd hγ π M m n e)).2
    R γ hγ hγ0 M hM hRot m n hn hϱ hH π hπ x (by linarith)

end

end LagrangianIntermittency.Provider
