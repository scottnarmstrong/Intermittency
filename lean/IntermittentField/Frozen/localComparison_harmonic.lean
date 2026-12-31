module

import IntermittentField.Provider.localComparison_harmonic
public import AnomalousScaling.Prelim.Defs.Error

/-! # `localComparison_harmonic`

Source: *The intermittent field*, `sections/05-dissipation.tex:11-19`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Lemma 8.1(3): harmonic approximation. -/
theorem localComparison_harmonic (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ (x : Vec d) (k : ℤ) (a : CoeffField d), IsUniformlyElliptic (cube x k) a →
    ∀ ν : ℝ, 0 < ν → (∀ᵐ p ∂volume.restrict (cube x k), symmPart (a p) = ν • (1 : Mat d)) →
    ∀ σ : ℝ, 0 < σ →
    ∀ w : H1Function (cube x k), IsDivFormWeakSolutionOn a (cube x k) w 0 →
    ∀ v : H1Function (cube x k), IsDivFormWeakSolutionOn (fun _ ↦ (1 : Mat d)) (cube x k) v 0 →
      (∃ w₀ : H10Function (cube x k), w₀.toH1Function.toFun =ᵐ[volume.restrict (cube x k)]
        fun p ↦ v.toFun p - w.toFun p) →
    ∀ x' : Vec d, cube x' (k - 3) ⊆ cube x k →
      haveI : NeZero d := ⟨by omega⟩
      (3 : ℝ) ^ (-k) * normalizedL2On (cube x k) (fun p ↦ w.toFun p - v.toFun p) +
          Book.Ch02.vecNorm (volumeAverageVec (cube x' (k - 3)) w.grad -
            volumeAverageVec (cube x' (k - 3)) v.grad) ≤
        C * homogErrorS (1 / 16) 1 x k a σ *
          ((Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt (volumeAverage (cube x k)
            fun p ↦ vecNormSq (w.grad p)))) :=
  by exact IntermittentField.Provider.localComparison_harmonic d hd

end

end IntermittentField
