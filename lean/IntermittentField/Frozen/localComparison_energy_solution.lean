module

import IntermittentField.Provider.localComparison_energy_solution
public import AnomalousScaling.Prelim.Defs.Error

/-! # `localComparison_energy_solution`

Source: *The intermittent field*, `sections/05-dissipation.tex:11-19`. -/

public section

open MeasureTheory ProbabilityTheory Homogenization Filter
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Algsuperdiff.Section4.Support
open AnomalousScaling
open scoped ENNReal Matrix.Norms.Elementwise BoundedContinuousFunction

namespace IntermittentField

noncomputable section

variable {d : ℕ}

/-- Lemma 8.1(2): the energy of `F(V, ξ, 0; a)`. -/
theorem localComparison_energy_solution (d : ℕ) (hd : 2 ≤ d) (x : Vec d) (k : ℤ)
    (a : CoeffField d) (ha : IsUniformlyElliptic (cube x k) a) (ν : ℝ) (hν : 0 < ν)
    (hsym : ∀ᵐ p ∂volume.restrict (cube x k), symmPart (a p) = ν • (1 : Mat d))
    (σ : ℝ) (hσ : 0 < σ) (ξ : Vec d) (t : ℝ) (ht : 0 < t) :
    haveI : NeZero d := ⟨by omega⟩
    (Real.sqrt σ)⁻¹ * (Real.sqrt ν * Real.sqrt (volumeAverage (cube x k) fun p ↦
        vecNormSq (solutionGrad (cube x k) (cube_isDomain x k) a ha ξ 0 p))) ≤
      (1 + 2 * homogErrorS t 1 x k a σ) * Book.Ch02.vecNorm ξ :=
  by exact IntermittentField.Provider.localComparison_energy_solution d hd x k a ha ν hν hsym σ hσ ξ t ht

end

end IntermittentField
