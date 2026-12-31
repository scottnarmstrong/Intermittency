module

import IntermittentField.Provider.localComparison_mean_gradient
public import AnomalousScaling.Prelim.Defs.Error

/-! # `localComparison_mean_gradient`

Source: *The intermittent field*, `sections/05-dissipation.tex:11-19`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Lemma 8.1(4): the mean gradient. -/
theorem localComparison_mean_gradient (d : ℕ) (hd : 2 ≤ d) (x : Vec d) (k : ℤ)
    (a : CoeffField d) (ha : IsUniformlyElliptic (cube x k) a) (ν : ℝ) (hν : 0 < ν)
    (hsym : ∀ᵐ p ∂volume.restrict (cube x k), symmPart (a p) = ν • (1 : Mat d))
    (σ : ℝ) (hσ : 0 < σ) (w : H1Function (cube x k))
    (hw : IsDivFormWeakSolutionOn a (cube x k) w 0) (t : ℝ) (ht : 0 < t) :
    haveI : NeZero d := ⟨by omega⟩
    Book.Ch02.vecNorm (volumeAverageVec (cube x k) w.grad) ^ 2 ≤
      (1 + Real.sqrt 2 * homogErrorS t 1 x k a σ + 2 * homogErrorS t 1 x k a σ ^ 2) *
        ((Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt (volumeAverage (cube x k)
          fun p ↦ vecNormSq (w.grad p)))) ^ 2 :=
  by exact IntermittentField.Provider.localComparison_mean_gradient d hd x k a ha ν hν hsym σ hσ w hw t ht

end

end IntermittentField
