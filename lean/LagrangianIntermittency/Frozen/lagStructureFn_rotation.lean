module

import LagrangianIntermittency.Provider.lagStructureFn_rotation
public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.cellIndex
public import AnomalousScaling.Frozen.Defs.haarO
public import AnomalousScaling.Frozen.Defs.latticePt
public import LagrangianIntermittency.Frozen.Defs.dissipation
public import LagrangianIntermittency.Frozen.Defs.lagDissipationFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagMaxStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.lagStructureFnAvg
public import LagrangianIntermittency.Frozen.Defs.rotContinuousSolution

/-! # `lagStructureFn_rotation`

Source: *Lagrangian intermittency*, `sections/01-statements.tex:98-100`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling IntermittentField SpontaneousStochasticity MarkovProcess
open scoped ENNReal NNReal Matrix.Norms.Elementwise

namespace LagrangianIntermittency

noncomputable section

variable {d : ℕ}

/-- Remark 2.6 (`01-statements.tex:98–100`) as a lemma. For `R ∈ O(d)` and a unit slope `e`: (i) the
expected moments of the increment of `u^R ∈ ℓ_e + H¹₀(R□_m)` along the cutoff diffusion started
uniformly in `R□_{m−2}` and stopped at `τ_n ∧ T(R□_m)`, of its maximum and of the dissipation along
the path are `S^L_p(m,n;Rᵗe)`, `S^{L,*}_p(m,n;Rᵗe)`, `D^L_p(m,n;Rᵗe)`; (ii) their Haar averages are
the `σ`-averages; (iii) the dissipations of `u^R` in the rotated cells `R Q`, `Q ∈ 𝒞_n(□_{m−2})`,
have the joint law of the `D_Q[Rᵗe]`. -/
theorem lagStructureFn_rotation (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ 1 / 32) (M : ABKModel d)
    (hM : IsShellModel M γ cstar) (hRot : IsRotationInvariant M) (m n : ℤ) (hmn : n + 2 ≤ m)
    (p : ℝ) (hp : 1 ≤ p) (e : Vec d) (he : Book.Ch02.vecNorm e = 1) :
    haveI : NeZero d := ⟨by omega⟩
    let τ : ℝ≥0 := (diffusiveTime M n).toNNReal
    let L : (ℤ → ShellField d) → Vec d → PathLaw d := fun ω ↦
      cutoffDiffusion hd hγ ⟨M.nu, M.nu_pos⟩ m ω
    let gR : Matrix.orthogonalGroup (Fin d) ℝ → (ℤ → ShellField d) → Vec d → Vec d := fun R ω ↦
      solutionGrad (rotCube R.1 0 m) (rotCube_isDomain R.2 0 m) (coeffField M.nu m ω)
        (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2.1) e 0
    (∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      ∫⁻ ω, startAverage (L ω) (rotCube R.1 0 (m - 2)) (fun w ↦ ENNReal.ofReal
          (|pathIncrement (rotCube R.1 0 m) (rotContinuousSolution M R.2 m e ω) τ w| ^ p))
          ∂M.P.toMeasure = lagStructureFn M hd hγ p m n (matVecMul R.1.transpose e) ∧
      ∫⁻ ω, startAverage (L ω) (rotCube R.1 0 (m - 2)) (fun w ↦
          pathMaxIncrement (rotCube R.1 0 m) (rotContinuousSolution M R.2 m e ω) τ w ^ p)
          ∂M.P.toMeasure = lagMaxStructureFn M hd hγ p m n (matVecMul R.1.transpose e) ∧
      ∫⁻ ω, startAverage (L ω) (rotCube R.1 0 (m - 2)) (fun w ↦
          pathDissipation (rotCube R.1 0 m) M.nu (gR R ω) τ w ^ (p / 2))
          ∂M.P.toMeasure = lagDissipationFn M hd hγ p m n (matVecMul R.1.transpose e)) ∧
    ∫⁻ R, lagStructureFn M hd hγ p m n (matVecMul R.1.transpose e) ∂haarO d =
        lagStructureFnAvg M hd hγ p m n ∧
    ∫⁻ R, lagMaxStructureFn M hd hγ p m n (matVecMul R.1.transpose e) ∂haarO d =
        lagMaxStructureFnAvg M hd hγ p m n ∧
    ∫⁻ R, lagDissipationFn M hd hγ p m n (matVecMul R.1.transpose e) ∂haarO d =
        lagDissipationFnAvg M hd hγ p m n ∧
    ∀ R : Matrix.orthogonalGroup (Fin d) ℝ,
      IdentDistrib
        (fun ω (y : cellIndex d n (m - 2)) ↦
          volumeAverage (rotCube R.1 (latticePt n y) n) fun x ↦ M.nu * vecNormSq (gR R ω x))
        (fun ω (y : cellIndex d n (m - 2)) ↦
          dissipation M m (cube (latticePt n y) n) (matVecMul R.1.transpose e) ω)
        M.P.toMeasure M.P.toMeasure :=
  by exact LagrangianIntermittency.Provider.lagStructureFn_rotation d hd cstar hcstar γ hγ M hM hRot m n hmn p hp e he

end

end LagrangianIntermittency
