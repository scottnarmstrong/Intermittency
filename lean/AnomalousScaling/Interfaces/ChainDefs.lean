module

public import AnomalousScaling.TwoLevel.Defs.Admissible

/-!
# Objects of the statements on chains

AZ `sections/09-two-levels.tex:233`: a variable is *admissible at the scale `c''`* if it has
admissible expansions of rate zero at every root of scale `c''` with the identity rotation,
whatever its cutoff and its marked scales. As in `AnomalousScaling.TwoLevel.IsAdmissibleAtRoot`, the bounds
`B q` on the norms `𝔫_q` are asserted for each of these expansions (`B q = ⊤` asserts nothing).
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Interfaces

variable {d : ℕ}

/-- `Y` is admissible at the scale `c''` (`09:233`): admissible, with rate zero and the norm
bounds `B`, at every root `(V, c_V)` of a window `V` of scale `c''` with the identity rotation. -/
@[expose] def IsAdmissibleAtScale [NeZero d] (M : ABKModel d) (CX δcnt ε₀ : ℝ) (h Nstar : ℕ)
    (s₀ rs Ct p : ℝ) (D : ℕ) (c'' : ℤ) (Y : (ℤ → ShellField d) → ℝ≥0∞)
    (B : ℝ≥0∞ → ℝ≥0∞) : Prop :=
  ∀ (V : AnomalousScaling.Root.Window d), V.scale = c'' → (V.rot : Mat d) = 1 →
    ∀ (cV : ℤ) (T : Finset ℤ), AnomalousScaling.Root.IsRoot h Nstar V cV T →
      AnomalousScaling.TwoLevel.IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D 0 Y B

/-- The norm bound `b` at the orders `q ∈ [1, Q p]`, and nothing at the other orders. -/
@[expose] noncomputable def orderBound (Q p b : ℝ) (q : ℝ≥0∞) : ℝ≥0∞ :=
  if q ∈ Set.Icc 1 (ENNReal.ofReal (Q * p)) then ENNReal.ofReal b else ⊤

end AnomalousScaling.Interfaces
