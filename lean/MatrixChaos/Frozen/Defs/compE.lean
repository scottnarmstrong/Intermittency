module

public import MatrixChaos.Frozen.Defs.compInvFlow
public import MatrixChaos.Frozen.Defs.jacobian

/-! # `compE`

Source: *Matrix multiplicative chaos*, `sections/01-statements.tex:213-227`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `E_{s,t}(x) := (D Y_{s,t}(x))ᵗ` (Definition 3.2, `01-statements.tex:225`), so
`(E_{s,t})_ij = ∂_i (Y_{s,t})_j`; `E_t := E_{0,t}`. The composition chaos with intensity `γ` is
`(E_t)_{t ≥ 0}` for a flow with `g ≡ γ`; `M^comp_t` is the random distribution with density `E_t`, whose
pairing with a matrix test function `Φ` is `funPairing (testMatrix Φ) (compE φ 0 t ω)`. -/
noncomputable def compE
    (φ : ℝ≥0 → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (s t : ℝ≥0)
    (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (jacobian (fun y => (compInvFlow φ s t ω y : Fin d → ℝ)) x)ᵀ

end MatrixChaos
