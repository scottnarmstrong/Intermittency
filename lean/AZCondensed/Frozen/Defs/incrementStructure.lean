module

public import AZCondensed.Frozen.Defs.solutionFun
public import AZCondensed.Frozen.Defs.rotCube
public import AZCondensed.Frozen.Defs.haarO
public import AZCondensed.Frozen.Defs.kappa
public import AZCondensed.Frozen.Defs.coeffField
public import AZCondensed.Frozen.rotCube_isDomain
public import AZCondensed.Frozen.coeffField_isUniformlyElliptic
public import AZCondensed.Frozen.neZero_of_model

/-! # `incrementStructure` (Section 9.2) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- `𝒟_p(m, r) = (κ_{d,p} r^p)⁻¹ E ∫_{O(d)} ⨍_{R□_{m−2}} |u_m^R(x + rRe') − u_m^R(x)|^p dx dR`,
`u_m^R = F(R□_m, e, 0, a_m)`, for `p ≥ 2`, unit `e, e'` and `0 < r ≤ 3^{m−5}` ((9.10)). -/
def incrementStructure (M : ABKModel d) (e e' : Vec d) (p : ℝ) (m : ℤ) (r : ℝ)
    (_he : Book.Ch02.vecNorm e = 1) (_he' : Book.Ch02.vecNorm e' = 1) (_hp : 2 ≤ p)
    (_hr : 0 < r) (_hrm : r ≤ (3 : ℝ) ^ (m - 5)) : ℝ≥0∞ :=
  haveI := neZero_of_model M
  ENNReal.ofReal (kappa d p * r ^ p)⁻¹ *
    ∫⁻ ω, (∫⁻ R,
      (⨍⁻ x in rotCube R.1 0 (m - 2),
        ENNReal.ofReal (|solutionFun (rotCube R.1 0 m) (rotCube_isDomain R.2 0 m)
            (coeffField M.nu m ω)
            (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2) e 0
            (x + r • matVecMul R.1 e') -
          solutionFun (rotCube R.1 0 m) (rotCube_isDomain R.2 0 m)
            (coeffField M.nu m ω)
            (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2) e 0 x| ^ p)
        ∂volume) ∂haarO d) ∂M.P.toMeasure

end

end AZCondensed
