module

import IntermittentField.Provider.tendsto_dissipation_equipartition
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellAvg
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.latticePt
public import IntermittentField.Frozen.Defs.cubeMatrix
public import IntermittentField.Frozen.Defs.energyTensor
public import IntermittentField.Frozen.Defs.height

/-! # `tendsto_dissipation_equipartition`

Source: *The intermittent field*, `sections/01-statements.tex:341-359`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Corollary 3.9(a) at `ν > 0`, under the hypotheses of Corollary 3.7(a): equipartition
(`e.dissipation.equi`) and, with `D_Q = ⨍_Q ν|∇u_m[e]|²` and `τ_n = 3^{2n}/σ̄_n`,
(`e.dissipation.rs`) (stated as a limit: the source says it is equivalent to the second one). -/
theorem tendsto_dissipation_equipartition (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (R : ℝ)
    (γ : ℕ → ℝ) (hγ : ∀ N, 0 < γ N) (hγ0 : Tendsto γ atTop (𝓝 0))
    (M : ℕ → ABKModel d) (hM : ∀ N, IsShellModel (M N) (γ N) cstar)
    (hRot : ∀ N, IsRotationInvariant (M N)) (m n : ℕ → ℤ) (hn : ∀ N, n N ≤ m N - 2)
    (hϱ : ∀ N, molecularRatio (M N).nu (γ N) cstar (n N + 2) ≤ R) (lam : ℝ) (hlam : 0 ≤ lam)
    (hlim : Tendsto (fun N ↦ height (M N).nu (γ N) cstar (m N) (n N)) atTop (𝓝 lam))
    (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    haveI : NeZero d := ⟨by omega⟩
    Tendsto (fun N ↦ ∫ ω, vecDot e (matVecMul (energyTensor (M N) (m N) (cube 0 (m N - 2)) ω) e)
      ∂(M N).P.toMeasure) atTop (𝓝 1) ∧
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
        |vecDot e (matVecMul (energyTensor (M N) (m N) (cube (latticePt (n N) y) (n N)) ω) e) -
          Real.exp (-lam) * Book.Ch02.vecNorm (matVecMul (cubeMatrix (M N).nu_pos (m N) 0
            (cube (latticePt (n N) y) (n N)) ω) e) ^ 2|) ∂(M N).P.toMeasure) atTop (𝓝 0) ∧
    Tendsto (fun N ↦ ∫⁻ ω, ENNReal.ofReal (cellAvg (cellIndex d (n N) (m N - 2)) fun y ↦
        |Book.Ch02.vecNorm (matVecMul (cubeMatrix (M N).nu_pos (m N) 0
            (cube (latticePt (n N) y) (n N)) ω) e) ^ 2 -
          (3 : ℝ) ^ (-2 * n N) * ((3 : ℝ) ^ (2 * n N) / sigmaBar (M N) (n N)) *
            volumeAverage (cube (latticePt (n N) y) (n N)) fun x ↦ (M N).nu *
              vecNormSq (solutionGrad (cube 0 (m N)) (cube_isDomain 0 (m N))
                (coeffField (M N).nu (m N) ω) (coeffField_isUniformlyElliptic (M N).nu_pos (m N) ω
                  (cube_isDomain 0 (m N)).2.1) e 0 x)|) ∂(M N).P.toMeasure) atTop (𝓝 0) :=
  by exact IntermittentField.Provider.tendsto_dissipation_equipartition d hd cstar hcstar R γ hγ hγ0 M hM hRot m n hn hϱ lam hlam hlim e he

end

end IntermittentField
