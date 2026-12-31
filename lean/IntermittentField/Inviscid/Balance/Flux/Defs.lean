module

public import IntermittentField.Inviscid.Balance.Event.Defs
public import SpontaneousStochasticity.Frozen.Defs.HasSobolevNormLE
public import IntermittentField.Frozen.Defs.inviscidSolution

/-!
# The flux `j_ξ` and the energy flux `𝓘_ξ(χ)` of Lemma 7.3: definitions

`sections/07-inviscid.tex:190-199`. With `ν_n = 2^{-n} σ₀` (`ivbalNu`) and `s₀ = 3γ/4`,
`ivbalPair σ₀ ω ξ n ψ = ∫_D (𝐤_0 ∇u^{ν_n}_0[ξ]) · ψ = ⟨𝟙_D J^{ν_n}_0 ξ, 𝐤_0ᵗ ψ⟩`. A field `ψ` is `ivbalAdmissible` if
its components are in `H^{s₀}(ℝ^d)` and it has compact support in `D`. The flux `IsBalanceFlux` is the functional `j`
on `Vec d → Vec d` whose value at an admissible `ψ` is the limit of `ivbalPair`, and `0` elsewhere (so that it is
unique); `ivbalFlux` is the chosen one (`ivbal_flux`), and `ivbalI` is `𝓘_ξ(χ) = -⟨j_ξ, u_ξ ∇χ⟩` (07:197).
-/

public section

open MeasureTheory Homogenization Filter Topology Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling SpontaneousStochasticity

namespace IntermittentField

variable {d : ℕ} [NeZero d]

/-- A representative of `∇u^ν_0[ξ]` on `D = □_0`. -/
@[expose] noncomputable def ivbalGrad (ν : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) : Vec d → Vec d :=
  solutionGrad (cube 0 0) (cube_isDomain 0 0) (coeffField ν.1 0 ω)
    (coeffField_isUniformlyElliptic ν.2 0 ω (cube_isDomain 0 0).2.1) ξ 0

/-- `⟨𝟙_D J^{ν_n}_0 ξ, 𝐤_0ᵗ ψ⟩ = ∫_D (𝐤_0 ∇u^{ν_n}_0[ξ]) · ψ`. -/
@[expose] noncomputable def ivbalPair (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) (n : ℕ)
    (ψ : Vec d → Vec d) : ℝ :=
  ∫ x in cube (0 : Vec d) 0, vecDot (matVecMul (coeffField 0 0 ω x) (ivbalGrad (ivbalNu σ₀ n) ω ξ x)) (ψ x)

/-- Admissible test fields of (e.inv.flux): components in `H^{s₀}(ℝ^d)`, `s₀ = 3γ/4`, compact support in `D`. -/
@[expose] def ivbalAdmissible (γ : ℝ) (ψ : Vec d → Vec d) : Prop :=
  (∀ i, ∃ C, HasSobolevNormLE (3 * γ / 4) (fun x ↦ ψ x i) C) ∧ HasCompactSupport ψ ∧
    tsupport ψ ⊆ cube (0 : Vec d) 0

/-- `j` is the flux `j_ξ` of (e.inv.flux) along `ν_n`: at an admissible field it is the limit of the pairings,
elsewhere it vanishes. -/
@[expose] def IsBalanceFlux (γ : ℝ) (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d)
    (j : (Vec d → Vec d) → ℝ) : Prop :=
  ∀ ψ, (ivbalAdmissible γ ψ → Tendsto (fun n ↦ ivbalPair σ₀ ω ξ n ψ) atTop (𝓝 (j ψ))) ∧
    (¬ ivbalAdmissible γ ψ → j ψ = 0)

/-- The flux `j_ξ` (07:190-194): the unique `j` with `IsBalanceFlux` when it exists (`ivbal_flux`), else `0`. -/
@[expose] noncomputable def ivbalFlux (γ : ℝ) (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d) :
    (Vec d → Vec d) → ℝ :=
  by classical exact
    if h : ∃! j, IsBalanceFlux γ σ₀ ω ξ j then Classical.choose h else 0

/-- `𝓘_ξ(χ) = -⟨j_ξ, u_ξ ∇χ⟩` (07:197), with `u_ξ = u⁰_0[ξ]` (`inviscidSolution`). -/
@[expose] noncomputable def ivbalI (γ : ℝ) (σ₀ : {v : ℝ // 0 < v}) (ω : ℤ → ShellField d) (ξ : Vec d)
    (χ : Vec d → ℝ) : ℝ :=
  -ivbalFlux γ σ₀ ω ξ fun x i ↦ inviscidSolution 0 ξ ω x * fderiv ℝ χ x (basisVec i)

end IntermittentField
