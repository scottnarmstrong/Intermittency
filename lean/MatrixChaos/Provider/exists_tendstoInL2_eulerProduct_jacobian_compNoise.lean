module

public import MatrixChaos.Frozen.Defs.IsIsotropicDivFreeCov
public import MatrixChaos.Frozen.Defs.IsCompNoise
public import MatrixChaos.Frozen.Defs.TendstoInL2
public import MatrixChaos.Frozen.Defs.eulerProduct
public import MatrixChaos.Frozen.Defs.jacobian
import MatrixChaos.Composition.NvJacobian.Transfer

/-! Proof of `MatrixChaos.exists_tendstoInL2_eulerProduct_jacobian_compNoise`: the transposed
Jacobian of the noise at `x` has a continuous modification which is a Brownian motion on matrices
(`IsEulerDriver`); the dyadic Euler products are those of the modification almost surely. -/

public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal BoundedContinuousFunction

namespace MatrixChaos.Provider

variable {d : ℕ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {W : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Existence of `N_u(x)` of Theorem 3.6(i) (non-vacuity, not a statement of the paper): the dyadic
Euler products of `β (DW_·(x))ᵗ` on `[0, u]` converge in `L²(P)`. -/
theorem exists_tendstoInL2_eulerProduct_jacobian_compNoise (_hd : 2 ≤ d)
    (hQ : IsIsotropicDivFreeCov Q) (hW : IsCompNoise P W Q) (β : ℝ) (u : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∃ N : Ω → Matrix (Fin d) (Fin d) ℝ,
      TendstoInL2 P (fun n : ℕ => eulerProduct
        (fun r ω => (jacobian (fun y => (W r ω y : Fin d → ℝ)) x)ᵀ) β u (2 ^ n)) atTop N := by
  have _ : IsProbabilityMeasure P := inferInstance
  exact hW.exists_tendstoInL2_eulerProduct_nvJac hQ β u x

end MatrixChaos.Provider
