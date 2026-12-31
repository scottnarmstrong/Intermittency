module

public import AnomalousScaling.Weighted.Leaf.DriftMoment
public import AnomalousScaling.Weighted.Defs.Bad
public import AnomalousScaling.Frozen.Defs.sigmaBar
import AnomalousScaling.Root.Defs.Measurability

/-!
# Measurability for the leaf weight

The count and bad event enter the same shell law as the root estimate.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open scoped ENNReal

namespace AnomalousScaling.Weighted

open AnomalousScaling.Root AnomalousScaling.Root.Algebra

/-- A measurable variable has the same expectation under the shell law and its completion. -/
theorem leaf_lintegral_completedLaw {d : ℕ} (M : ABKModel d)
    {f : (ℤ → ShellField d) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, f ω ∂completedLaw M) = ∫⁻ ω, f ω ∂M.P.toMeasure := by
  have he : (completedLaw M).trim (pi_le_completedSigma M) = M.P.toMeasure :=
    Measure.ext fun s hs ↦ by
      rw [trim_measurableSet_eq _ hs]
      rfl
  rw [← lintegral_trim (pi_le_completedSigma M) hf, he]

/-- The window count exponential is measurable under the completed law. -/
theorem measurable_leaf_countExp {d : ℕ} [NeZero d] (M : ABKModel d)
    (CX δcnt ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (v : Window d) (L : ℤ) (hL : v.scale ≤ L) :
    Measurable[completedSigma M] (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T v L) := by
  have hm := (measurable_windowCount M M.nu_pos (fun i ↦ (Annealed.sigmaBar M i).2)
    δcnt ε₀ h T v hL).mono (sigmaLE_le_completedSigma M _ _) le_rfl
  exact
    measurable_const.ite (measurableSet_eq_fun hm measurable_const)
      (ENNReal.measurable_ofReal.comp (((ENNReal.measurable_toReal.comp hm).const_mul CX).exp))

/-- The window count is finite almost surely once its count exponential has
finite first moment. -/
theorem leaf_windowCount_ne_top {d : ℕ} [NeZero d] (M : ABKModel d)
    (CX δcnt ε₀ : ℝ) (h : ℕ) (T : Finset ℤ) (v : Window d) (L : ℤ) (hL : v.scale ≤ L)
    (hcount : eLpNorm (rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T v L)
      1 (completedLaw M) < ⊤) :
    ∀ᵐ ω ∂completedLaw M, windowCount M.nu (sigmaBar M) δcnt ε₀ h T v L ω ≠ ⊤ := by
  let X := rootCountExp M.nu (sigmaBar M) CX δcnt ε₀ h T v L
  have hc : Measurable[completedSigma M] X := measurable_leaf_countExp M CX δcnt ε₀ h T v L hL
  have hin : (∫⁻ ω, X ω ∂completedLaw M) < ⊤ := by
    have H := eLpNorm_one_eq_lintegral_enorm (μ := completedLaw M) hc.aestronglyMeasurable
    simp only [enorm_eq_self] at H
    exact H ▸ hcount
  filter_upwards [ae_lt_top hc hin.ne] with ω hω
  intro ht
  apply hω.ne
  change (if windowCount M.nu (sigmaBar M) δcnt ε₀ h T v L ω = ⊤ then ⊤ else _) = _
  rw [ite_eq_left ht]

end AnomalousScaling.Weighted
