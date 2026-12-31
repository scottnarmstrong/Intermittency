module

public import AnomalousScaling.TwoLevel.Defs.Admissible
import AnomalousScaling.Ext.Roots.Power

/-! # The squared envelope in *The multifractal structure*, §6.1

The two-level envelope's expansion at the child yields the weighted bound
of order `2p` by applying AZ's weighted estimate to its square.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.TwoLevel
open scoped ENNReal

namespace AnomalousScaling.Step

/-- Apply the weighted root estimate at order `p` to the admissible square.
The only envelope norm used is the one at twice the root moment order. -/
theorem step_root_square_moment {d : ℕ} [NeZero d] {M : ABKModel d} {CX δcnt ε₀ : ℝ}
    {h : ℕ} {T : Finset ℤ} {V : Window d} {cV : ℤ} {s₀ rs Ct p : ℝ} {D a : ℕ}
    {Y W : (ℤ → ShellField d) → ℝ≥0∞} {B : ℝ≥0∞ → ℝ≥0∞}
    (hY : IsAdmissibleAtRoot M CX δcnt ε₀ h T V cV s₀ rs Ct p D a Y B)
    {q C : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤)
    (hweighted : ∀ (ι : Type) [Countable ι] (F : (ℤ → ShellField d) → ℝ≥0∞)
      (E : RootExpansion M M.nu M.gamma (sigmaBar M) CX δcnt ε₀ h T V cV s₀ rs ι F),
      (∀ α, (E.index α).Admissible D a) →
      ∫⁻ ω, F ω ^ p * W ω ∂completedLaw M ≤
        (C * E.norm CX (radiusProfile Ct p M.gamma rs) q) ^ p *
          ∫⁻ ω, W ω ∂M.P.toMeasure)
    (hp : 0 ≤ p) :
    ∫⁻ ω, Y ω ^ (2 * p) * W ω ∂completedLaw M ≤
      (C * B (2 * q) ^ (2 : ℕ)) ^ p * ∫⁻ ω, W ω ∂M.P.toMeasure := by
  obtain ⟨ι, _, E, hE, hnorm⟩ := hY.exists_pow (n := 1) (by decide)
  have h := hweighted ι _ E hE
  simp only [Nat.reduceAdd, Nat.cast_ofNat, ← ENNReal.rpow_natCast_mul] at h
  refine h.trans (mul_le_mul_left (ENNReal.rpow_le_rpow (mul_le_mul_right ?_ _) hp) _)
  simpa only [Nat.reduceAdd, Nat.cast_one, one_add_one_eq_two] using hnorm q hq hqt

end AnomalousScaling.Step
