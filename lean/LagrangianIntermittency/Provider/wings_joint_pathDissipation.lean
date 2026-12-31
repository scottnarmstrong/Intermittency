module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.cube_isDomain
public import IntermittentField.Frozen.Defs.height
public import IntermittentField.Frozen.Defs.sphereProb
public import LagrangianIntermittency.Frozen.Defs.cutoffDiffusion
public import LagrangianIntermittency.Frozen.Defs.diffusiveTime
public import LagrangianIntermittency.Frozen.Defs.pathDissipation
public import LagrangianIntermittency.Frozen.Defs.startAverage
import LagrangianIntermittency.PathWings.Joint.Assembly

/-! Proof of `LagrangianIntermittency.wings_joint_pathDissipation` (Theorem 3.11(b),
`sections/01-statements.tex:260-263`, `sections/04:113`): `ljwing_paths` (b) for the observable `Z =
A_{τ_n}/(2τ_nσ̄_m)` (`x p = -2b + 4b p`, `b = 1/(d+2)`) with the tilt bounds `ljwing_hcube_diss`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

noncomputable section

theorem wings_joint_pathDissipation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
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
    haveI : NeZero d := ⟨by omega⟩
    let b : ℝ := 1 / (d + 2)
    let H : ℕ → ℝ := fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)
    ∀ x : ℝ, 2 * b ≤ x →
      let I : ℝ := (x + 2 * b) ^ 2 / (8 * b)
      let Z : ℕ → (ℤ → ShellField d) × Vec d → ℝ≥0∞ := fun N q ↦
        startAverage (cutoffDiffusion hd (hγ N) ⟨(M N).nu, (M N).nu_pos⟩ (m N) q.1)
          (cube 0 (m N - 2)) fun w ↦
            if ENNReal.ofReal (Real.exp (x * H N)) ≤
                pathDissipation (cube 0 (m N)) (M N).nu
                  (solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N)) (coeffField (M N).nu (m N) q.1)
                    (coeffField_isUniformlyElliptic (M N).nu_pos (m N) q.1 (cube_isDomain 0 (m N)).2.1)
                    q.2 0) (diffusiveTime (M N) (n N)).toNNReal w /
                  ENNReal.ofReal (2 * diffusiveTime (M N) (n N) * sigmaBar (M N) (m N))
            then 1 else 0
      let Pr : ℕ → ℝ≥0∞ := fun N ↦ ∫⁻ q, Z N q ∂((M N).P.toMeasure.prod π)
      (∀ N, AEMeasurable (Z N) ((M N).P.toMeasure.prod π)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, ENNReal.ofReal (Real.exp (H N * (-I - ε))) ≤ Pr N) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I + ε)))) :=
  by
  have : NeZero d := ⟨by omega⟩
  intro b H x hx
  have eI : (x + 2 * b) ^ 2 / (8 * b) = (x - -(2 * b)) ^ 2 / (2 * (4 * b)) := by ring
  dsimp only
  rw [eI]
  exact (PathWings.ljwing_paths hd (PathWings.ljwing_hcube_diss hd cstar hcstar (3 / 4) ⟨by norm_num, by norm_num⟩)
    (by positivity) one_pos (by norm_num)
    (Z := fun _ hγ M m n e ↦ PathWings.ljwing_Zdiss hd hγ M m n e)
    (fun _ hγ M hM m n e ↦ PathWings.ljwing_measurable_Zdiss hd hγ M hM hcstar.1 m n e)
    (fun _ hγ π M m n e ↦ PathWings.ljwing_Q_diss hd hγ π M m n e)).2
    R γ hγ hγ0 M hM hRot m n hn hϱ hH π hπ x (by simp only [b] at hx; linarith)

end

end LagrangianIntermittency.Provider
