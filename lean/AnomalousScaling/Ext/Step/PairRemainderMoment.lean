module

public import AnomalousScaling.Ext.Step.ResidueEnvelope
public import AnomalousScaling.Ext.Step.Relative

/-! # Conditional Hölder on the cells of one pair

Take conditional moments after summing the remainder over the cells of the
grandchild. Its maximal observable is the lower-shell weight.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling.Root AnomalousScaling.FirstOrder
open scoped ENNReal

namespace AnomalousScaling.Step

/-- The order-`k` multiplier is constant across the fine cells of the pair.
Use the relative-moment inequality on their mean order-`p` remainder. -/
theorem step_pair_remainder_moment {d : ℕ} (M : ABKModel d) {n L' L m : ℤ}
    (hs : n + 2 ≤ L' ∧ L' ≤ L ∧ L ≤ m) (i : pairIndex d n L' L m) (e' : Vec d)
    {p k : ℝ} (hp : 0 < p) (hk : 0 ≤ k) (hkp : k ≤ p)
    {W Z σ T Y : (ℤ → ShellField d) → ℝ≥0∞}
    (hW : Measurable[sigmaLE M L' Set.univ] W)
    (hσ : AEMeasurable[completedSigma M] σ (completedLaw M))
    (hT : AEMeasurable[completedSigma M] T (completedLaw M))
    (hY : AEMeasurable[completedSigma M] Y (completedLaw M))
    (hZ : AEMeasurable[completedSigma M] Z (completedLaw M))
    (hZ₁ : ∀ᵐ ω ∂completedLaw M, 1 ≤ Z ω)
    (hr : ∀ᵐ ω ∂completedLaw M,
      ENNReal.ofReal (cellAvg (pairCells d n L' i.1) fun y ↦
        Book.Ch02.vecNorm (obsRemV M hs e' y ω) ^ p) ≤ W ω * (T ω ^ p * Y ω ^ p))
    {A B D₁ D₂ : ℝ≥0∞}
    (hσC : @foCondNorm _ (completedSigma M) (sigmaLE M L' Set.univ) (completedLaw M) (4 * p) σ
      ≤ᵐ[completedLaw M] fun ω ↦ A * Z ω)
    (hTC : @foCondNorm _ (completedSigma M) (sigmaLE M L' Set.univ) (completedLaw M) (4 * p) T
      ≤ᵐ[completedLaw M] fun _ ↦ B)
    (hZD : ∫⁻ ω, W ω * Z ω ^ (2 * p) ∂completedLaw M ≤ D₁)
    (hYD : ∫⁻ ω, W ω * Y ω ^ (2 * p) ∂completedLaw M ≤ D₂) :
    (∫⁻ ω, ENNReal.ofReal (cellAvg (pairCells d n L' i.1) fun y ↦
      Book.Ch02.vecNorm (obsRemV M hs e' y ω) ^ p) * σ ω ^ k ∂completedLaw M) ≤
      (A ^ k * B ^ p) * (D₁ ^ (1 / 2 : ℝ) * D₂ ^ (1 / 2 : ℝ)) := by
  let R (ω : ℤ → ShellField d) := ENNReal.ofReal (cellAvg (pairCells d n L' i.1) fun y ↦
    Book.Ch02.vecNorm (obsRemV M hs e' y ω) ^ p)
  let r (ω : ℤ → ShellField d) := R ω ^ (1 / p)
  have he (ω : ℤ → ShellField d) : r ω ^ p = R ω := by
    dsimp only [r]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  simpa only [he, R] using step_relative_remainder_moment_of_conditional_bounds
    (r := r) (sigmaLE_le_completedSigma M L' Set.univ) hp hk hkp hW hσ hT hY hZ hZ₁
    (hr.mono fun ω hω ↦ (he ω).trans_le hω) hσC hTC hZD hYD

end AnomalousScaling.Step
