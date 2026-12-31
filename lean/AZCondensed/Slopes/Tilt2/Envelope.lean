module

public import AZCondensed.Slopes.Tilt.Envelope
public import AZCondensed.Frozen.Defs.cellIndex
public import Algsuperdiff.Section4.Support.Events
import AZCondensed.Model.Meas.Observation
import AZCondensed.TwoLevel.StartupB.Identities

/-! # Pointwise estimates for the lower pairs and the top triple. -/

public section

open Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support

namespace AZCondensed.Slopes

variable {d : ℕ}

private theorem tilt_pair_decomposition (M : ABKModel d) (n m L c : ℤ)
    (hn : n + 2 ≤ c) (hc : c ≤ L) (hL : L ≤ m)
    (a b j : Fin d → ℤ) (ha : a ∈ cellIndex d (L - 2) (m - 2))
    (hb : b ∈ cellIndex d (c - 2) (L - 2)) (hj : j ∈ cellIndex d n (c - 2))
    (e' : Vec d) (he' : vecNorm e' = 1) (obs : Observation d n) (ω : ℤ → ShellField d) :
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let y := z' + triadicLatticePoint n j
    pairObservationRemainder M n e' obs 0 z m L y ω =
      matVecMul (matTranspose (twoLevelSigma M m L c z z' ω))
        (observationVector M n e' obs z' c y ω) +
      defectObservation M n e' obs m L c z z' y ω := by
  apply TwoLevel.observation_pair_decomposition_of_inputs _ M n m L c hn hc hL
    a b j ha hb hj e' he' obs ω
  intro d' N u U x y v ξ hU hx hy hxy ob hv w
  exact Model.observationVector_dot N u U hU x y v hx hy hxy ob
    (fun hs ↦ by rw [← vecNorm_sq_eq_vecNormSq, hv hs, one_pow]) w ξ

/-- Proposition 8.3 (pair recursion). The pointwise pair envelope contracts with factor two. -/
theorem pair_envelope_recursion (M : ABKModel d) (n : ℤ)
    (e' : Vec d) (obs : Observation d n) {p γ : ℝ}
    (hp : 2 ≤ p) (hγ : 0 < γ) (hsmall : p * Real.sqrt γ ≤ 1 / 2)
    (m L c : ℤ) (hn : n + 2 ≤ c) (hc : c ≤ L) (hL : L ≤ m)
    (a b j : Fin d → ℤ) (ha : a ∈ cellIndex d (L - 2) (m - 2))
    (hb : b ∈ cellIndex d (c - 2) (L - 2)) (hj : j ∈ cellIndex d n (c - 2))
    (he' : vecNorm e' = 1) (ω : ℤ → ShellField d) :
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let y := z' + triadicLatticePoint n j
    2 * (vecNorm (observationVector M n e' obs z L y ω) +
      vecNorm (pairObservationRemainder M n e' obs 0 z m L y ω) / (p * Real.sqrt γ)) ≤
      tiltEnvelopeB M n e' obs p γ m L c z z' y ω +
      vecNorm (observationVector M n e' obs z' c y ω) +
      vecNorm (pairObservationRemainder M n e' obs z z' L c y ω) / (p * Real.sqrt γ) := by
  intro z z' y
  exact pair_envelope_recursion_of_inputs M n e' obs hp hγ hsmall m L c z z' y ω
    (tilt_pair_decomposition M n m L c hn hc hL a b j ha hb hj e' he' obs ω)

/-- Proposition 8.3 (top envelope). The top triple envelope controls the inflated observation
magnitude. -/
theorem top_envelope (M : ABKModel d) (n : ℤ)
    (e' : Vec d) (obs : Observation d n) {p γ : ℝ}
    (hp : 2 ≤ p) (hγ : 0 < γ)
    (m L c : ℤ) (hn : n + 2 ≤ c) (hc : c ≤ L) (hL : L ≤ m)
    (a b j : Fin d → ℤ) (ha : a ∈ cellIndex d (L - 2) (m - 2))
    (hb : b ∈ cellIndex d (c - 2) (L - 2)) (hj : j ∈ cellIndex d n (c - 2))
    (he' : vecNorm e' = 1) (ω : ℤ → ShellField d) :
    let z := triadicLatticePoint (L - 2) a
    let z' := z + triadicLatticePoint (c - 2) b
    let y := z' + triadicLatticePoint n j
    2 * vecNorm (topObservationA M n e' obs m L c z z' y ω) +
      topRemainderY M n e' obs m L c z z' y ω / (p * Real.sqrt γ) ≤
      tiltEnvelopeB M n e' obs p γ m L c z z' y ω +
      (1 + matrixOperatorNorm (freshPairMatrix M 0 z m L ω - 1)) *
        (vecNorm (observationVector M n e' obs z' c y ω) +
          vecNorm (pairObservationRemainder M n e' obs z z' L c y ω) / (p * Real.sqrt γ)) := by
  intro z z' y
  exact top_envelope_of_inputs M n e' obs hp hγ m L c z z' y ω
    (tilt_pair_decomposition M n m L c hn hc hL a b j ha hb hj e' he' obs ω)

end AZCondensed.Slopes
