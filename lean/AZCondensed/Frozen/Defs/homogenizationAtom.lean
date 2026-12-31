module

public import Homogenization.CoarseGraining.Definitions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # `homogenizationAtom` (Section 3.2) -/

@[expose] public section

open Homogenization

namespace AZCondensed

noncomputable section

variable {d : ℕ}

/-- The response atom `𝔍(Q,a,σ)` of (3.2), for a positive scalar comparator and a bounded elliptic
coefficient. Here `ResponseJ` is the variational response on the given domain and the unit vectors
are in the Euclidean norm. In the setting of the paper, of cubes with `sym a = νI`, `ν > 0`, and `a`
bounded near `Q`, the response values have a finite supremum. -/
def homogenizationAtom (Q : Set (Vec d)) (a : CoeffField d) (σ : ℝ) : ℝ :=
  sSup {r | ∃ b : CoeffField d, (b = a ∨ b = fun x ↦ matTranspose (a x)) ∧
    ∃ e : Vec d, vecNormSq e = 1 ∧
      r = ResponseJ Q ((Real.sqrt σ)⁻¹ • e) (Real.sqrt σ • e) b}

end

end AZCondensed
