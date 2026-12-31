module

public import AnomalousScaling.TwoLevel.Defs.Admissible

/-!
# Admissibility of a dominated majorant

The same expansion can be used after decreasing the variable. In particular,
the minimum of the two chain majorants can use the expansion appropriate to
each of the two root scales (AZ 09:432 and 09:238).
-/

public section

open MeasureTheory
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ} [NeZero d]

/-- A rate-zero expansion of degree at most (k) supplies admissibility
under both caps once (16k ≤ D). A deterministic multiplier scales the
norm bound, and a pointwise decrease preserves the expansion. -/
theorem parentChain_admissible_of_expansion
    (M : ABKModel d) (CX δcnt ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (V : Window d) (cV : ℤ)
    (s₀ rs Ct p : ℝ) {k D a : ℕ} (hD : 16 * k ≤ D)
    {Y Z : (ℤ → ShellField d) → ℝ≥0∞} (hY : AEMeasurable Y M.P.toMeasure)
    {ι : Type} [Countable ι]
    (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Z)
    (hE : ∀ i, (E.index i).Admissible k 0) (c : ℝ≥0∞)
    (hdom : ∀ ω, Y ω ≤ c * Z ω) {B : ℝ≥0∞ → ℝ≥0∞}
    (hB : ∀ q, c * E.norm CX (radiusProfile Ct p M.gamma rs) q ≤ B q) :
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B := by
  let G := E.mulOutside (Z := fun _ ↦ c) measurable_const
  let F : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι Y :=
    ⟨G.coeff, G.measurable_coeff, G.index, G.dominates.mono fun ω hω ↦ (hdom ω).trans hω⟩
  have hF (i : ι) : (F.index i).Admissible k 0 := hE i
  have hk : k ≤ D := by omega
  refine ⟨hY, ι, inferInstance, F, fun i ↦ ?_, fun i ↦ ?_, fun q ↦ ?_⟩
  · have hi := hF i
    exact ⟨hi.1.trans hk, hi.2.1.trans (Nat.zero_le _), hi.2.2⟩
  · have hi := F.admissible_power hF 15 i
    exact ⟨hi.1.trans hD, hi.2.1.trans (Nat.zero_le _), hi.2.2⟩
  · change G.norm CX _ q ≤ B q
    exact (E.norm_mulOutside_const_le (outsideSigma_le_completedSigma M V) c CX _ q).trans (hB q)

end AnomalousScaling.TwoLevel
