module

import AZCondensed.Provider.localized_regularity
public import AZCondensed.Frozen.Defs.IsShellModel
public import AZCondensed.Frozen.Defs.IsRotationInvariant
public import AZCondensed.Frozen.Defs.IsNormalizedPair
public import AZCondensed.Frozen.Defs.cube
public import AZCondensed.Frozen.Defs.coeffField
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Algsuperdiff.StochasticProcess.Common.Regularity.Ported.LocalRepresentativeGlue

/-! # `localized_regularity` (Proposition 5.1)

Proposition 5.1. Standing assumptions are in Section 2.1, Assumption 2.1, Assumption 2.2 and Section
4. The paper's convention for point values (Section 3.5) is expressed by ABK’s canonical
shrinking-average limit. The moment is a nonnegative extended integral on the completed probability
space.
-/

@[expose] public section

open MeasureTheory Homogenization
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open Algsuperdiff.Section4.Provider.ExcessDecay
open Algsuperdiff.StochasticProcess.Common.Regularity.Ported
open scoped ENNReal

namespace AZCondensed

noncomputable section

/-- Proposition 5.1. The constant and smallness threshold are uniform in the model, the molecular
diffusivity and the window; they depend only on `d` and `cstar`. One random variable works
simultaneously for every cutoff `L ≥ K` and every normalized pair, almost surely. -/
theorem localized_regularity (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar ∧ cstar ≤ 3 / 2) :
    ∃ C γ₀ : ℝ, 0 < C ∧ 0 < γ₀ ∧ γ₀ ≤ 1 / 4 ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
    ∀ (z : Vec d) (K : ℤ),
    let W := cube z (K + 1)
    ∃ D : NullMeasurableSpace (ℤ → ShellField d) M.P.toMeasure → ℝ,
      Measurable D ∧
      (∫⁻ ω, (ENNReal.ofReal (D ω)) ^ (1 / (C * Real.sqrt γ)) ∂M.P.toMeasure.completion) ≤ 2 ∧
      ∀ᵐ ω ∂M.P.toMeasure.completion,
        1 ≤ D ω ∧
        ∀ L : ℤ, K ≤ L →
        ∀ (u : H1Function W) (g : VectorL2 W),
          IsNormalizedPair M (K + 1) W (coeffField M.nu L ω) u g →
          let uCont := shrinkingAverageLimit u.toFun
          ContinuousOn uCont W ∧ uCont =ᵐ[volume.restrict W] u.toFun ∧
          ∀ x ∈ cube z K, ∀ y ∈ cube z K, ∀ i : ℤ, i ≤ K →
            oscillationScaled i (cube x i) u.toFun ≤
              C * (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω ∧
            (‖x - y‖ ≤ (3 : ℝ) ^ i →
              (3 : ℝ) ^ (-(i : ℝ) / 2) * |uCont x - uCont y| ≤
                C * ‖x - y‖ ^ (1 / 2 : ℝ) *
                  (3 : ℝ) ^ (C * Real.sqrt γ * ((K : ℝ) - i)) * D ω) :=
  by exact AZCondensed.Provider.localized_regularity d hd cstar hcstar

end

end AZCondensed
