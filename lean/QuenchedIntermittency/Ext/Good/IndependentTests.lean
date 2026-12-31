module

public import QuenchedIntermittency.Lower.Bad.Path
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import QuenchedIntermittency.Lower.Bad.PathProbability
import QuenchedIntermittency.Lower.Bad.Volume

/-! # Bad volume from independent tests on each chain

The top failures are tested on the original sample. The bottom tests use the
independent copies for the fixed base cell in `05-lower.tex:26–36`.
-/

public section

open MeasureTheory ProbabilityTheory Homogenization AnomalousScaling IntermittentField
open scoped Classical ENNReal

namespace QuenchedIntermittency

/-- Two rare top failures and independent bottom tests on each base-cell chain
give a volume event. The copies are only required to be independent within each
chain. The transfer to the original sample can depend on the cell and scale. -/
theorem qgood_volume_event_of_chain_tests {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] {d : ℕ} (P : Measure Ω) (L : ℤ) (Δ T : ℕ) {Ω₀ U : Set (Vec d)}
    (hfin : {z : Fin d → ℤ | latticePt L z ∈ Ω₀}.Finite)
    (hU : ∀ z, latticePt L z ∈ Ω₀ → cube (latticePt L z) L ⊆ U)
    (hU₀ : volume U ≠ 0) (hUtop : volume U ≠ ⊤)
    (good : ℤ → (Fin d → ℤ) → Set Ω)
    (A B E : (Fin d → ℤ) → Fin T → Set Ω)
    (μ : (Fin d → ℤ) → Measure (Ω × (Fin T → Ω)))
    (hμ : ∀ z, IsProbabilityMeasure (μ z))
    (hfst : ∀ z, (μ z).fst = P)
    (hind : ∀ z, iIndepFun (fun t q ↦ q.2 t) (μ z))
    (hsnd : ∀ z t, (μ z).map (fun q ↦ q.2 t) = P)
    (hA : ∀ z, P {ω | T < 20 * (Finset.univ.filter fun t ↦ ω ∈ A z t).card} ≤ (1 / 9) ^ T)
    (hB : ∀ z, P {ω | T < 20 * (Finset.univ.filter fun t ↦ ω ∈ B z t).card} ≤ (1 / 9) ^ T)
    (hE : ∀ z t, P (E z t) ≤ 1 / 100)
    (htransfer : ∀ z, ∀ᵐ q ∂μ z, ∀ t, q.1 ∉ A z t → q.1 ∉ B z t → q.2 t ∉ E z t →
      let l := lowScale L 0 Δ (t.val + 1)
      q.1 ∈ good l (cellOf l (latticePt L z))) :
    let G := {ω | volume (lowBadRegion L Ω₀ (lowBadCellEvent L Δ T good) ω) ≤ (1 / 3) ^ T * volume U}
    P Gᶜ ≤ 3 * (1 / 3) ^ T := by
  intro G
  have hchain (z : Fin d → ℤ) : P (lowBadCellEvent L Δ T good z) ≤ 3 * (1 / 9) ^ T := by
    let := hμ z
    exact qilowB_bad_marginal_of_tests P (μ z) (hfst z) (hind z) (hsnd z) (A z) (B z) (E z)
      (fun t ↦ let l := lowScale L 0 Δ (t.val + 1); good l (cellOf l (latticePt L z)))
      (hA z) (hB z) (hE z) (htransfer z)
  simpa only [G, Set.compl_ofPred, not_le] using
    qilowB_bad_cell_volume_outer P volume L Δ T hfin hU hU₀ hUtop (fun z _ ↦ hchain z)

end QuenchedIntermittency
