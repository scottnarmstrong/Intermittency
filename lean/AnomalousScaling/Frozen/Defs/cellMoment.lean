module

public import AnomalousScaling.Frozen.Defs.solutionGrad
public import AnomalousScaling.Frozen.rotCube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.Defs.cellIndex
public import Homogenization.CoarseGraining.Definitions

/-! # `cellMoment` -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `⨍_{y ∈ 3^n ℤ^d ∩ □_{m-2}} |Re'·(∇u_m^R)_{R(y+□_n)}|^p`, with
`u_m^R = F(R□_m, e, 0; a_m)`: the integrand of `(1.4)` before the normalization. -/
def cellMoment (M : ABKModel d) (n : ℤ) (e e' : Vec d) (p : ℝ) (m : ℤ)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) : ℝ :=
  haveI : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  (∑ᶠ z ∈ cellIndex d n (m - 2), |vecDot (matVecMul R.1 e')
      (volumeAverageVec (rotCube R.1 ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n)
        (solutionGrad (rotCube R.1 0 m) (rotCube_isDomain R.2 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2.1) e 0))| ^ p) /
    (cellIndex d n (m - 2)).ncard

end

end AnomalousScaling
