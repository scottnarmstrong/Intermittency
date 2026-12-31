module

public import AnomalousScaling.Root.Defs.Measurability
public import AnomalousScaling.Weighted.Defs.ShellSums
public import AnomalousScaling.Weighted.Weights.Bounds
import AnomalousScaling.Prelim.Shared.ShellSigma

/-!
# Measurability of the weight at the window

The weight in Step 3 of Proposition 5.4(b), uses only the shells above the window.
-/

public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling AnomalousScaling.Root AnomalousScaling.Weighted
open scoped ENNReal

namespace QuenchedIntermittency.Moments

/-- The discounted shell sum above a window is measurable for the upper shells. -/
theorem qiwin_measurable_windowShellSum {d : ℕ} (M : ABKModel d) (w : Window d) (γ : ℝ) (top : ℤ) :
    Measurable[sigmaGT M w.scale] (windowShellSum γ top w) := by
  let : MeasurableSpace (ℤ → ShellField d) := sigmaGT M w.scale
  refine measurable_windowShellSum γ (ω := id) fun k hk ↦ ?_
  have hproj : Measurable fun ω : ℤ → ShellField d ↦ ω k :=
    Measurable.of_comap_le
      ((comap_le_shellsSigma (Set.mem_Ioi.2 (Finset.mem_Ioc.1 hk).1)).trans
        (show shellsSigma d (Set.Ioi w.scale) ≤ sigmaGT M w.scale from le_sup_left))
  exact (measurable_windowShellSize γ k w).comp hproj

/-- Both weights in Step 3 are measurable for the upper shells, hence also for the
resampling σ-algebra that contains them. The rate `a` of the exponential is arbitrary. -/
theorem qiwin_measurable_weights_of_rate {d : ℕ} (M : ABKModel d) (w : Window d)
    (a γ csg θ CΦ p : ℝ) (top : ℤ) :
    let ψ := windowShellSum γ top w
    Measurable[sigmaGT M w.scale] (fun ω ↦ ENNReal.ofReal (phiWeight csg θ CΦ p (ψ ω))) ∧
    Measurable[sigmaGT M w.scale] (fun ω ↦ ENNReal.ofReal
      (Real.exp (a * ψ ω ^ 2) * phiWeight csg θ CΦ p (ψ ω))) := by
  let ψ := windowShellSum γ top w
  have hψ : Measurable[sigmaGT M w.scale] ψ := qiwin_measurable_windowShellSum M w γ top
  have hΦ := (measurable_phiWeight csg θ CΦ p).comp hψ
  exact ⟨hΦ.ennreal_ofReal, ((((hψ.pow_const 2).const_mul a).exp).mul hΦ).ennreal_ofReal⟩

/-- Both weights in Step 3 are measurable for the upper shells, hence also for the
resampling σ-algebra that contains them. -/
theorem qiwinB4_measurable_weights {d : ℕ} (M : ABKModel d) (w : Window d)
    (γ csg θ CΦ p : ℝ) (top : ℤ) :
    let ψ := windowShellSum γ top w
    Measurable[sigmaGT M w.scale] (fun ω ↦ ENNReal.ofReal (phiWeight csg θ CΦ p (ψ ω))) ∧
    Measurable[sigmaGT M w.scale] (fun ω ↦ ENNReal.ofReal
      (Real.exp (csg / 1024 * ψ ω ^ 2) * phiWeight csg θ CΦ p (ψ ω))) :=
  qiwin_measurable_weights_of_rate M w (csg / 1024) γ csg θ CΦ p top

end QuenchedIntermittency.Moments
