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
public import AnomalousScaling.Frozen.Defs.blockLength
public import AnomalousScaling.Frozen.Defs.growthExponent
public import LagrangianIntermittency.Frozen.Defs.heightError
public import LagrangianIntermittency.Frozen.Defs.lagStructureFn
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFn
import LagrangianIntermittency.PathWings.Joint.Assembly
import LagrangianIntermittency.Frozen.lagStructureFn_axis_lower_v2

/-! Proof of `LagrangianIntermittency.wings_joint_pathDissipation_v2`.

Conditional on the unit-slope lower bound of Corollary 3.3(b). -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency.Provider

open PathWings

noncomputable section

theorem wings_joint_pathDissipation_v2_of_axis_lower (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2)
    (hlower :
    ∃ csharp c C : ℝ, 0 < csharp ∧ csharp ≤ 1 ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ C ∧
    ∀ R : ℝ, ∃ γR : ℝ, 0 < γR ∧ γR ≤ 1 / 32 ∧
    ∀ (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32), γ ≤ γR →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 →
    ∀ n m : ℤ, n + 2 ≤ m → molecularRatio M.nu γ cstar (n + 2) ≤ R →
    ∀ p : ℝ, 2 ≤ p → p ≤ csharp * (γ * blockLength (3 / 4) γ) ^ (-(1 / 2 : ℝ)) →
      let H := height M.nu γ cstar m n
      let Ep := C / blockLength (3 / 4) γ * growthExponent d p * heightError R H
      let s : ℝ≥0∞ := ENNReal.ofReal ((3 : ℝ) ^ (-(n : ℝ) * p))
      ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagStructureFn M hd hγ p m n ξ ∧
        ENNReal.ofReal (c ^ p * Real.exp (growthExponent d p * H - Ep)) ≤
          s * lagDissipationFn M hd hγ p m n ξ)
    (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R)
    (hH : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop atTop)
    (π : Measure (Vec d)) [IsProbabilityMeasure π]
    (hπ : π = (sphereProb d).map (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∨
      ∃ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 ∧ π = Measure.dirac ξ) :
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
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I + ε)))) := by
  have : NeZero d := ⟨by omega⟩
  intro b H x hx
  have eI : (x + 2 * b) ^ 2 / (8 * b) = (x - -(2 * b)) ^ 2 / (2 * (4 * b)) := by ring
  dsimp only
  rw [eI]
  have hcube := ljwing_hcube_on hd hcstar.1 (by norm_num)
    (fun M m n ↦ ljwing_measurable_obsDissC M m n) (by positivity) one_pos
    (ljwing_sim_dissC_of_axis_lower d hd cstar hcstar (3 / 4) ⟨by norm_num, by norm_num⟩ (fun _ hξ ↦ hξ) hlower)
  exact (ljwing_paths_on hd hcube (by positivity) one_pos (by norm_num)
    (Z := fun _ hγ ↦ ljwing_Zdiss hd hγ)
    (fun _ hγ M hM ↦ ljwing_measurable_Zdiss hd hγ M hM hcstar.1)
    (fun _ hγ ↦ ljwing_Q_diss hd hγ)).2
    R γ hγ hγ0 M hM hRot m n hn hϱ hH π hπ x (by simp only [b] at hx; linarith)

theorem wings_joint_pathDissipation_v2 (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N ∧ γ N ≤ 1 / 32) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N + 2 ≤ m N)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R)
    (hH : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop atTop)
    (π : Measure (Vec d)) [IsProbabilityMeasure π]
    (hπ : π = (sphereProb d).map (fun ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        WithLp.ofLp (ξ : EuclideanSpace ℝ (Fin d))) ∨
      ∃ ξ : Vec d, Book.Ch02.vecNorm ξ = 1 ∧ π = Measure.dirac ξ) :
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
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I + ε)))) := by exact wings_joint_pathDissipation_v2_of_axis_lower d hd cstar hcstar (LagrangianIntermittency.lagStructureFn_axis_lower_v2 d hd cstar hcstar (3 / 4) ⟨by norm_num, by norm_num⟩) R γ hγ hγ0 M hM hRot m n hn hϱ hH π hπ

end

end LagrangianIntermittency.Provider
