module

import IntermittentField.Provider.localComparison_caccioppoli
public import AnomalousScaling.Prelim.Defs.Error
public import AnomalousScaling.Prelim.Defs.Seminorms

/-! # `localComparison_caccioppoli`

Source: *The intermittent field*, `sections/05-dissipation.tex:11-19`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Lemma 8.1(1): Caccioppoli. -/
theorem localComparison_caccioppoli (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (x : Vec d) (k : ℤ) (a : CoeffField d), IsUniformlyElliptic (cube x k) a →
    ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube x k), symmPart (a p) = ν • (1 : Mat d)) →
    ∀ σ : ℝ, 0 < σ →
    ∀ w : H1Function (cube x k), IsDivFormWeakSolutionOn a (cube x k) w 0 →
      haveI : NeZero d := ⟨by omega⟩
      (Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt (volumeAverage (cube x (k - 2))
          fun p ↦ vecNormSq (w.grad p))) ≤
        C * (1 + homogErrorS (1 / 8) 1 x k a σ) ^ 2 * cubeOscillation (cube x k) k w.toFun :=
  by exact IntermittentField.Provider.localComparison_caccioppoli d hd

end

end IntermittentField
