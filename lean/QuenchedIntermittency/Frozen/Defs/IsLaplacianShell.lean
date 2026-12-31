module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import QuenchedIntermittency.Frozen.Defs.IsBoundedShell

/-! # `IsLaplacianShell`

Source: *Quenched intermittency*, `sections/01-statements.tex:398-402,405`. -/

public section

open MeasureTheory ProbabilityTheory Filter Topology Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open scoped ENNReal NNReal
open scoped BigOperators

namespace QuenchedIntermittency

noncomputable section

variable {d : ℕ}

/-- Definition 3.21(b) for one shell field (`01-statements.tex:402`): `𝐣` satisfies the bound with `M`, and
`𝐣 = Δ𝐦` in `𝒟′(ℝ^d)` for some `𝐦 ∈ W^{3,∞}(ℝ^d; ℝ^{d×d})` with `∑_{i=0}^3 ‖∇^i 𝐦‖_{L^∞} ≤ M`, each array
`∇^i𝐦` with the Euclidean norm of its components. Written with the `C²` representative of `𝐦 ∈ W^{3,∞}` (every
element of `W^{3,∞}(ℝ^d)` has one, with Lipschitz `∇²𝐦`): `𝐦` is `C²` entrywise, `𝐣 = Δ𝐦` pointwise (both
sides are continuous, so this is the identity in `𝒟′`), `∇²𝐦` has the weak derivative `g ∈ L^∞`
(`g x ι = ∂_{ι₀}∂_{ι₁}∂_{ι₂}𝐦`), and the four `L^∞` norms (suprema for the continuous `∇^i𝐦`, `i ≤ 2`) sum to
at most `M`, in `ℝ≥0∞`. -/
@[expose] def IsLaplacianShell (j : ShellField d) (M : ℝ) : Prop :=
  IsBoundedShell j M ∧ ∃ m : Vec d → Mat d,
    (∀ a b : Fin d, ContDiff ℝ 2 fun x ↦ m x a b) ∧
    (∀ x a b, j.val.1 x a b =
      ∑ i, iteratedFDeriv ℝ 2 (fun y ↦ m y a b) x ![(Pi.single i 1 : Vec d), Pi.single i 1]) ∧
    ∃ g : Vec d → (Fin 3 → Fin d) → Mat d, AEStronglyMeasurable g volume ∧
      (∀ φ : Vec d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∀ (ι : Fin 3 → Fin d) (a b : Fin d),
          ∫ x, iteratedFDeriv ℝ 2 (fun y ↦ m y a b) x
              ![(Pi.single (ι 1) 1 : Vec d), Pi.single (ι 2) 1] *
            fderiv ℝ φ x (Pi.single (ι 0) 1) = -∫ x, g x ι a b * φ x) ∧
      let nrm : ℕ → Vec d → ℝ := fun k x ↦ Real.sqrt (∑ ι : Fin k → Fin d, ∑ a, ∑ b,
        (iteratedFDeriv ℝ k (fun y ↦ m y a b) x fun l ↦ (Pi.single (ι l) 1 : Vec d)) ^ 2)
      (⨆ x, ENNReal.ofReal (nrm 0 x)) + (⨆ x, ENNReal.ofReal (nrm 1 x)) +
          (⨆ x, ENNReal.ofReal (nrm 2 x)) +
        eLpNorm (fun x ↦ Real.sqrt (∑ ι : Fin 3 → Fin d, ∑ a, ∑ b, g x ι a b ^ 2)) ⊤ volume ≤
          ENNReal.ofReal M

end

end QuenchedIntermittency
