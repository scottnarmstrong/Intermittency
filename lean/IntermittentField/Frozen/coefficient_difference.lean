module

import IntermittentField.Provider.coefficient_difference
public import IntermittentField.Frozen.Defs.shellResponseGrad
public import IntermittentField.Frozen.Defs.unitShell
public import IntermittentField.Frozen.Defs.compositionPotential

/-! # `coefficient_difference`

Source: *The intermittent field*, `sections/01-statements.tex:437-439, sections/10-second.tex:88-89`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology Set
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix DivergenceFormProcess.Form
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Theorem 3.15(b), (e.F.difference) (`01-statements.tex:436-439`, proof 10:88-89): for every realization of the
shells, `A₀₁e − C₀₁e = ∇G_D f`, `f = 2∑_{a,l} ∂_lψ₁^a ∂_l∂_a v_{0,e} − ψ₁·∇(b₀·e) + b₀·∇v_{1,e}` (the two `∇G_D` terms
of the source combined by linearity). `G_D f` is the unique `z ∈ H¹₀(D)` (AZ's `ZeroTraceSobolev`) with
`∫_D ∇z·∇v = ∫_D f v` for every `v ∈ H¹₀(D)`; the statement asserts `f ∈ L²(D)` and the existence of such a `z` with
`∇z = A₀₁e − C₀₁e` a.e. on `D`. `A₀₁e = shellResponseGrad (J₀V₁e + J₁V₀e)` as in (a), `C₀₁e = ∇z_c` (classical
gradient in `D`), `b_i = ∇·J_i`; all derivatives are classical (`fderiv`) in the open cube `D` (the shells are `C²`,
so `v_{i,e} ∈ C²(D)`). It holds for every `γ`, `m`, `k₀`, `k₁` and `e ∈ ℝ^d` (the source's `k₀ < k₁` is not used). -/
theorem coefficient_difference [NeZero d] (γ : ℝ) (m : ℤ) (k₀ k₁ : ℕ) (ω : ℤ → ShellField d)
    (e : Vec d) :
    let J : ℕ → Vec d → Mat d := fun k x ↦ unitShell γ m k ω ((3 : ℝ) ^ k • x)
    let v : ℕ → Vec d → ℝ := fun k ↦ shellResponseC1 fun x ↦ J k x *ᵥ e
    let ψ₁ : Vec d → Vec d := shellPotential (J k₁)
    let b : ℕ → Vec d → Vec d := fun k x a ↦ ∑ l, fderiv ℝ (fun y ↦ J k y l a) x (Pi.single l 1)
    let V : ℕ → Vec d → Vec d := fun k ↦ shellResponseGrad fun x ↦ J k x *ᵥ e
    let A : Vec d → Vec d :=
      shellResponseGrad fun x ↦ J k₀ x *ᵥ V k₁ x + J k₁ x *ᵥ V k₀ x
    let zc : Vec d → ℝ := compositionPotential (J k₀) (J k₁) e
    let f : Vec d → ℝ := fun x ↦
      2 * ∑ a, ∑ l, fderiv ℝ (fun y ↦ ψ₁ y a) x (Pi.single l 1) *
          fderiv ℝ (fun y ↦ fderiv ℝ (v k₀) y (Pi.single a 1)) x (Pi.single l 1) -
        ψ₁ x ⬝ᵥ (fun l ↦ fderiv ℝ (fun y ↦ b k₀ y ⬝ᵥ e) x (Pi.single l 1)) +
        b k₀ x ⬝ᵥ (fun a ↦ fderiv ℝ (v k₁) x (Pi.single a 1))
    MemLp f 2 (volume.restrict (cube (0 : Vec d) 0)) ∧
    ∃ z : ZeroTraceSobolev (cube (0 : Vec d) 0),
      (∀ᵐ x ∂volume.restrict (cube (0 : Vec d) 0),
        hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x =
          A x - fun l ↦ fderiv ℝ zc x (Pi.single l 1)) ∧
      ∀ u : ZeroTraceSobolev (cube (0 : Vec d) 0),
        ∫ x in cube (0 : Vec d) 0, vecDot (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient z) x)
            (hilbertVectorL2ToVectorL2 (ZeroTraceSobolev.gradient u) x) =
          ∫ x in cube (0 : Vec d) 0, f x * ZeroTraceSobolev.toL2 u x :=
  by exact IntermittentField.Provider.coefficient_difference γ m k₀ k₁ ω e

end

end IntermittentField
