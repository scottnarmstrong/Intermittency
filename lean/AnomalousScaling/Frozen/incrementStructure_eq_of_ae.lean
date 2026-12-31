module

import AnomalousScaling.Provider.incrementStructure_eq_of_ae
public import AnomalousScaling.Frozen.Defs.incrementStructure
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

/-- Independence of the representative: `𝒟_p(m, r)` is unchanged when `u_m^R` is replaced, for every
environment and rotation, by any function equal to it almost everywhere on `R□_m`, in particular by
its continuous representative. -/
theorem incrementStructure_eq_of_ae (M : ABKModel d) (e e' : Vec d) (p : ℝ) (m : ℤ) (r : ℝ)
    (he : Book.Ch02.vecNorm e = 1) (he' : Book.Ch02.vecNorm e' = 1) (hp : 2 ≤ p)
    (hr : 0 < r) (hrm : r ≤ (3 : ℝ) ^ (m - 5))
    (v : (ℤ → ShellField d) → Matrix.orthogonalGroup (Fin d) ℝ → Vec d → ℝ)
    (hv : haveI := neZero_of_model M
      ∀ ω R, v ω R =ᵐ[volume.restrict (rotCube R.1 0 m)]
        TwoLevel.solutionFun (rotCube R.1 0 m) (rotCube_isDomain R.2 0 m) (coeffField M.nu m ω)
          (coeffField_isUniformlyElliptic M.nu_pos m ω (rotCube_isDomain R.2 0 m).2.1) e 0) :
    incrementStructure M e e' p m r he he' hp hr hrm =
      ENNReal.ofReal (kappa d p * r ^ p)⁻¹ *
        ∫⁻ ω, (∫⁻ R,
          (⨍⁻ x in rotCube R.1 0 (m - 2),
            ENNReal.ofReal (|v ω R (x + r • matVecMul R.1 e') - v ω R x| ^ p) ∂volume)
          ∂haarO d) ∂M.P.toMeasure :=
  by exact AnomalousScaling.Provider.incrementStructure_eq_of_ae M e e' p m r he he' hp hr hrm v hv

end

end AnomalousScaling
