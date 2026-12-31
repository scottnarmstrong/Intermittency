module

public import SpontaneousStochasticity.Frozen.Defs.AnchoredStream
public import SpontaneousStochasticity.Frozen.Defs.OmegaReg

/-! # `IsViscousResolvent`

Source: *The multifractal structure*, `sections/14-forced.tex:9-13`.

`θ^ν` is described by its equation (`14-forced.tex:9`): the solution in `H¹(ℝ^d)` of
`λ θ^ν - ∇·(ν Id + k̂)∇θ^ν = f`. -/

public section

open MeasureTheory Filter Topology Homogenization
open SpontaneousStochasticity

namespace ScalarMultifractal

noncomputable section

variable {d : ℕ}

/-- `u` is the viscous scalar `θ^ν` and `g` its weak gradient (`14-forced.tex:9`): `u ∈ L²(ℝ^d)`,
`g ∈ L²(ℝ^d; ℝ^d)`, and `λ u - ∇·(ν Id + k̂) g = f` weakly, with tests in `C^∞_c(ℝ^d)`. Here `k̂` is the
anchored stream of the shells `j`; in use `j` is the reversed sample `-ω`. -/
@[expose] def IsViscousResolvent {γ : ℝ} (hγ : 0 < γ ∧ γ ≤ 1 / 32) (j : OmegaReg d γ) (ν lam : ℝ)
    (f u : Vec d → ℝ) (g : Vec d → Vec d) : Prop :=
  MemLp u 2 volume ∧ (∀ i, MemLp (fun x ↦ g x i) 2 volume) ∧
  ∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    (∀ i, ∫ x, u x * fderiv ℝ φ x (Pi.single i 1) = -∫ x, g x i * φ x) ∧
    lam * (∫ x, u x * φ x) +
        ∫ x, vecDot (fun i ↦ fderiv ℝ φ x (Pi.single i 1))
          (ν • g x + matVecMul (anchoredStream hγ j x) (g x)) =
      ∫ x, f x * φ x

end

end ScalarMultifractal
