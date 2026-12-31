module

public import Algsuperdiff.Section3.Disorder.Cstar
public import Algsuperdiff.StochasticProcess.Common.DivergenceForm.ZeroTraceSobolev

/-! # `IsUniformlyElliptic` (Lemma 2.3) -/

@[expose] public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open DivergenceFormProcess.Form
open scoped ENNReal Pointwise Matrix.Norms.Elementwise

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- A field `a ∈ L^∞(U; ℝ^{d×d})` with `ζ·aζ ≥ λ|ζ|²` for some `λ > 0` and all `ζ`. -/
def IsUniformlyElliptic (U : Set (Vec d)) (a : CoeffField d) : Prop :=
  (∀ i j, MemLp (fun x ↦ a x i j) ⊤ (volume.restrict U)) ∧
    ∃ lam > 0, ∀ᵐ x ∂volume.restrict U, ∀ ζ : Vec d,
      lam * vecNormSq ζ ≤ vecDot ζ (matVecMul (a x) ζ)

end

end AZCondensed
