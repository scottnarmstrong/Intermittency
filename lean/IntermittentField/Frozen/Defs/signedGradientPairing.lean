module

public import IntermittentField.Frozen.Defs.inviscidSolution

/-! # `signedGradientPairing`

Source: *The intermittent field*, `sections/01-statements.tex:186, sections/07-inviscid.tex:172`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling Matrix
open scoped ENNReal NNReal Matrix.Norms.Elementwise Pointwise

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- `⟨𝟙_D J⁰₀, Φ⟩` (`01-statements.tex:186`): the pairing of the matrix field `𝟙_D J⁰₀`, whose column `k` is
`𝟙_D J⁰₀ e_k = ∇w_{e_k} + 𝟙_D e_k` (`w_ξ` the extension by zero of `u⁰₀[ξ] − ℓ_ξ`), with a matrix field `Φ`:
`∑_{i,k} (−∫ w_{e_k} ∂_i Φ_{ik} + δ_{ik} ∫_D Φ_{ik})`. On the carrier of `inviscidSolution`, `u⁰₀[ξ] = ℓ_ξ` off `□_0`,
so `w_ξ = u⁰₀[ξ] − ℓ_ξ` on all of `ℝ^d`. -/
@[expose] def signedGradientPairing [NeZero d] (ω : ℤ → ShellField d)
    (Φ : EuclideanSpace ℝ (Fin d) → Mat d) : ℝ :=
  (∑ i, ∑ k, -∫ x, (inviscidSolution 0 (Pi.single k 1) ω (WithLp.ofLp x) -
      vecDot (Pi.single k 1) (WithLp.ofLp x)) *
        fderiv ℝ (fun y ↦ Φ y i k) x (EuclideanSpace.single i 1)) +
    ∑ k, ∫ x in WithLp.ofLp ⁻¹' cube (0 : Vec d) 0, Φ x k k

end

end IntermittentField
