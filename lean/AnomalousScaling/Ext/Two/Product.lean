module

public import AnomalousScaling.TwoLevel.Defs.Admissible

/-!
# Products of an admissible variable with a variable measurable above the root

AZ Theorem 9.2(c), last sentence (`09-two-levels.tex:78-79`), and Lemma 7.3(b) (`07-root.tex:128`):
if `Y` is admissible at a root `(V, c)` with `𝔫_{2q}(Y) ≤ b`, and `X ≥ 0` is measurable with respect
to the shells above the scale of `V`, then `X Y` is admissible at the same root, with
`𝔫_q(X Y) ≤ b ‖X‖_{L^{2q}}`, by Hölder's inequality coefficientwise.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.Root.Algebra
open scoped ENNReal

namespace AnomalousScaling.TwoLevel

variable {d : ℕ}

/-- Product with a variable measurable above the root. -/
theorem IsAdmissibleAtRoot.mul_outside [NeZero d] {M : ABKModel d} {CX δcnt ε₀ : ℝ} {h : ℕ}
    {T : Finset ℤ} {V : Window d} {cV : ℤ} {s₀ rs Ct p : ℝ} {D a : ℕ}
    {Y : (ℤ → ShellField d) → ℝ≥0∞} {B : ℝ≥0∞ → ℝ≥0∞}
    (H : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B)
    {X : (ℤ → ShellField d) → ℝ≥0∞} (hX : Measurable[sigmaGT M V.scale] X) {q b : ℝ≥0∞}
    (hq : 1 ≤ q) (hqt : q ≠ ⊤) (hb : B (2 * q) ≤ b) :
    IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a (fun ω ↦ X ω * Y ω)
      fun r ↦ if r = q then b * eLpNorm X (2 * q) (completedLaw M) else ⊤ := by
  obtain ⟨hY, ι, hι, E, hE, hE15, hn⟩ := H
  have hXo : Measurable[outsideSigma M V] X := hX.mono le_sup_left le_rfl
  have hXm : AEMeasurable X M.P.toMeasure :=
    NullMeasurable.aemeasurable (μ := M.P.toMeasure)
      (hXo.mono (outsideSigma_le_completedSigma M V) le_rfl)
  refine ⟨hXm.mul hY, ι, hι, E.mulOutside hXo, hE, hE15, fun r ↦ ?_⟩
  dsimp only
  split_ifs with h1
  swap
  · exact le_top
  have h2q : 2 * q ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hqt
  have : ENNReal.HolderTriple (2 * q) (2 * q) q := ⟨by
    rw [ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← add_mul,
      ENNReal.inv_two_add_inv_two, one_mul]⟩
  rw [h1, mul_comm]
  exact (E.norm_mulOutside_le hXo (outsideSigma_le_completedSigma M V) _ _
    (p := 2 * q) (q := 2 * q) (zero_lt_one.trans_le hq) h2q h2q).trans
    (mul_le_mul' le_rfl ((hn _).trans hb))

end AnomalousScaling.TwoLevel
