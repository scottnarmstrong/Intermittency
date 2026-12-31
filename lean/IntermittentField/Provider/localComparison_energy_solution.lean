module

public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.Compare.Ellipticity
import AnomalousScaling.Prelim.Compare.FaceGeometry
import AnomalousScaling.Prelim.Compare.OffGrid
import AnomalousScaling.TwoLevel.A2.ParentReadout

/-! Proof of the theorem `IntermittentField.localComparison_energy_solution`. -/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support
open scoped ENNReal

namespace IntermittentField.Provider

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
by
  let : NeZero d := ⟨by omega⟩
  obtain ⟨u, -, hgrad, hu, hbc⟩ :=
    TwoLevel.exists_twoLevel_affine_h1 (compare_cube_domain x k).1 (cube_isDomain x k) a ha ξ
  have henergy := @compare_energy_affine_le d _ 1 (one_mem _) x k
  rw [compare_rotCube_one] at henergy
  have h := henergy ha hσ ξ u hu hbc ht
  rw [compare_sqrt_energy hν.le hsym] at h
  have havg : volumeAverage (cube x k) (fun p ↦ vecNormSq (u.grad p)) =
      volumeAverage (cube x k) (fun p ↦
        vecNormSq (solutionGrad (cube x k) (cube_isDomain x k) a ha ξ 0 p)) := by
    unfold volumeAverage
    rw [integral_congr_ae (hgrad.mono fun p hp ↦ congrArg vecNormSq hp)]
  rw [havg] at h
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hσ)]
  simpa only [mul_left_comm (Real.sqrt σ), mul_comm (Real.sqrt σ)] using h

end

end IntermittentField.Provider
