module

public import AZCondensed.Frozen.Defs.solutionGrad
public import AZCondensed.Frozen.rotCube_isDomain
public import AZCondensed.Frozen.coeffField_isUniformlyElliptic
public import AZCondensed.Frozen.Defs.cellIndex
public import Homogenization.CoarseGraining.Definitions

/-! # `cellMoment` (Definition 3.1) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `T_{R□_m}(u_m^R)` of Definition 3.1, with `e'·(∇(u∘R))_{y+□_n}` written as `Re'·(∇u)_{R(y+□_n)}`. -/
def cellMoment (M : ABKModel d) (n : ℤ) (e e' : Vec d) (p : ℝ) (m : ℤ)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) (ω : ℤ → ShellField d) : ℝ :=
  haveI : NeZero d := ⟨by have := M.shellPrefix.dimension; omega⟩
  (∑ᶠ z ∈ cellIndex d n (m - 2), |vecDot (matVecMul R.1 e')
      (volumeAverageVec (rotCube R.1 ((3 : ℝ) ^ n • fun i ↦ (z i : ℝ)) n)
        (solutionGrad (rotCube R.1 0 m) (rotCube_isDomain R.2 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2) e 0))| ^ p) /
    (cellIndex d n (m - 2)).ncard

end

end AZCondensed
