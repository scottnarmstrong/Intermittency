module

public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.cube
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.molecularRatio

/-!
# The rescaled stream and its Hölder seminorm (Lemma 5.2, `05:21-33`)

`holderSeminorm α U f` is `[f]_{C^{0,α}(U)}` for a matrix field `f` (the supremum of the difference
quotients, in `ℝ≥0∞`), and `streamTheta M l m z ω` is the random variable
`θ_z = ν⁻¹ 3^{γ l/2} [k_m]_{C^{0,γ/2}(z + □_{l+1})}` of Lemma 5.2 for an arbitrary integer scale `l`
(the paper takes `l = n_ν`, the largest scale with `ϱ_l ≥ 1`), with `k_m` read off the coefficient
field `a_m = ν I + k_m` (the constant `ν I` does not change a seminorm).
-/

public section

open Homogenization Homogenization.Book.Ch02 Algsuperdiff.Section3
open scoped ENNReal

namespace LagrangianIntermittency

variable {d : ℕ}

/-- `[f]_{C^{0,α}(U)} = sup_{x ≠ y ∈ U} |f x - f y| / |x - y|^α` (operator norm on matrices,
Euclidean norm on points), as an element of `[0, ∞]`. -/
@[expose] noncomputable def holderSeminorm (α : ℝ) (U : Set (Vec d)) (f : Vec d → Mat d) : ℝ≥0∞ :=
  ⨆ x ∈ U, ⨆ y ∈ U, ENNReal.ofReal (matrixOperatorNorm (f x - f y) / vecNorm (x - y) ^ α)

/-- `θ_z = ν⁻¹ 3^{γ l/2} [k_m]_{C^{0,γ/2}(z + □_{l+1})}` of `05:25`, a function of the sample `ω`. -/
@[expose] noncomputable def streamTheta (M : ABKModel d) (l m : ℤ) (z : Vec d)
    (ω : ℤ → Algsuperdiff.Frozen.Assumptions.ShellField d) : ℝ≥0∞ :=
  ENNReal.ofReal (M.nu⁻¹ * (3 : ℝ) ^ (M.gamma * l / 2)) *
    holderSeminorm (M.gamma / 2) (AnomalousScaling.cube z (l + 1))
      (fun x ↦ AnomalousScaling.coeffField M.nu m ω x)

end LagrangianIntermittency
