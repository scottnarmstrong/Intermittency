module

import LagrangianIntermittency.Provider.wings_joint_pathDissipation_v2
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

/-! # `wings_joint_pathDissipation_v2`

Source: *Lagrangian intermittency*, sections/01-statements.tex:28, sections/01-statements.tex:240-254,
sections/01-statements.tex:260-263. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity
open scoped ENNReal NNReal

namespace LagrangianIntermittency

noncomputable section

/-- Theorem 3.11(b) (`01-statements.tex:252–254, 260–263`, slope law `01-statements.tex:247`) for
`Z = A_{τ_n}/(2τ_n σ̄_m)` (dissipation along the path):
along every sequence of models (`γ → 0`) with `ϱ_{n+2} ≤ R` and `H = H_m(n) → ∞`, for a slope with law `σ` or a fixed
unit vector, `H⁻¹ log ℙ[Z ≥ e^{xH}] → −I(x)` for every `x ≥ F'(1) = 2b` (`ε`-form). -/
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
      (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, Pr N ≤ ENNReal.ofReal (Real.exp (H N * (-I + ε)))) :=
  by exact LagrangianIntermittency.Provider.wings_joint_pathDissipation_v2 d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ hH π hπ

end

end LagrangianIntermittency
