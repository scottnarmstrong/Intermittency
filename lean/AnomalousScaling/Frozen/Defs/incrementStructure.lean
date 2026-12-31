module

public import AnomalousScaling.Frozen.Defs.solutionFun
public import AnomalousScaling.Frozen.Defs.rotCube
public import AnomalousScaling.Frozen.Defs.haarO
public import AnomalousScaling.Frozen.Defs.kappa
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.rotCube_isDomain
public import AnomalousScaling.Frozen.coeffField_isUniformlyElliptic
public import AnomalousScaling.Frozen.neZero_of_model

/-!
# The moment of Theorem 1.5

AZ, `sections/01-introduction.tex:155-157`.

* `incrementStructure` is `𝒟_p(m, r)` of `(e.intro.increments)`, on the domain printed in
  Theorem 1.5: `p ≥ 2`, unit `e, e'`, `0 < r ≤ 3^{m−5}`. It is the expectation of the
  `O(d)`-integral of the average over `x ∈ R□_{m−2}` of `|u_m^R(x + rRe') − u_m^R(x)|^p`, a
  Lebesgue integral of the solution carrier `TwoLevel.solutionFun`. No point value of the solution
  is used.
* `incrementStructure_eq_of_ae` proves that the value does not depend on the representative: any
  family agreeing almost everywhere on `R□_m` with `solutionFun` (for instance the continuous
  representative used by AZ) gives the same number.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AnomalousScaling

noncomputable section

variable {d : ℕ}

/-- `𝒟_p(m, r) = (κ_{d,p} r^p)⁻¹ E ∫_{O(d)} ⨍_{R□_{m−2}} |u_m^R(x + rRe') − u_m^R(x)|^p dx dR`,
`u_m^R = F(R□_m, e, 0; a_m)`, for `p ≥ 2`, unit `e, e'` and `0 < r ≤ 3^{m−5}`
(AZ `(e.intro.increments)`). -/
def incrementStructure (M : ABKModel d) (e e' : Vec d) (p : ℝ) (m : ℤ) (r : ℝ)
    (_he : Book.Ch02.vecNorm e = 1) (_he' : Book.Ch02.vecNorm e' = 1) (_hp : 2 ≤ p)
    (_hr : 0 < r) (_hrm : r ≤ (3 : ℝ) ^ (m - 5)) : ℝ≥0∞ :=
  haveI := neZero_of_model M
  ENNReal.ofReal (kappa d p * r ^ p)⁻¹ *
    ∫⁻ ω, (∫⁻ R,
      (⨍⁻ x in rotCube R.1 0 (m - 2),
        ENNReal.ofReal (|TwoLevel.solutionFun (rotCube R.1 0 m) (rotCube_isDomain R.2 0 m)
            (coeffField M.nu m ω)
            (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2.1) e 0
            (x + r • matVecMul R.1 e') -
          TwoLevel.solutionFun (rotCube R.1 0 m) (rotCube_isDomain R.2 0 m)
            (coeffField M.nu m ω)
            (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2.1) e 0 x| ^ p)
        ∂volume) ∂haarO d) ∂M.P.toMeasure

end

end AnomalousScaling
