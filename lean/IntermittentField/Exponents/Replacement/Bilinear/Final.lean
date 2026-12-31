module

public import IntermittentField.Exponents.Replacement.Bilinear.Main
public import IntermittentField.Exponents.Replacement.Energy

/-!
# Lemma 8.3 (e.ex.replace), unconditional

`exrepl_energy_of_bilinear` applied to `exrepl_bilinear` (`sections/08-exponents.tex:100–138`); `d ≥ 2` is
needed for the chains of cubes of `𝒯` (08:117).
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace IntermittentField

/-- Replacement in a cube (Lemma 8.3, e.ex.replace). -/
theorem exrepl_energy (d : ℕ) [NeZero d] (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (Vec d)), IsOpenBoundedConvexDomain D → ∀ (x₀ : Vec d) (i : ℤ),
      cube x₀ (i + 2) ⊆ D → ∀ (ν : ℝ), 0 < ν → ∀ (a a' : CoeffField d),
      IsUniformlyElliptic D a →
      (∀ᵐ p ∂volume.restrict D, symmPart (a p) = ν • (1 : Mat d)) →
      (∀ᵐ p ∂volume.restrict D, p ∉ cube x₀ i → a p = a' p) →
      ∀ u v : H1Function D, IsDivFormWeakSolutionOn a D u 0 → IsDivFormWeakSolutionOn a' D v 0 →
      (∃ w : H10Function D, w.toH1Function = u - v) →
      ∀ H : Mat d, matTranspose H = -H → ∀ σ Z : ℝ, 0 < σ →
      (∀ k ∈ exreplIdx d, 1 + homogErrorS (1 / 32) 1 (exreplCentre x₀ i k) (i - 2)
        (fun p ↦ a p - H) σ ≤ Z) →
      ∫ p in cube x₀ i, ν * vecNormSq (u.grad p) ≤
        C * Z ^ 4 * ∫ p in exreplAnnulus x₀ i, ν * vecNormSq (v.grad p) :=
  exrepl_energy_of_bilinear d (exrepl_bilinear d hd)

end IntermittentField
