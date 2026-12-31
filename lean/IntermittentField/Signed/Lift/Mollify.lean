module

public import IntermittentField.Signed.Lift.FourierMul
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Mollifiers and mollified test functions

`sglift_rho ε` is the standard even bump of integral one supported in the ball of radius `ε`;
`sglift_moll ε φ = ρ_ε * φ` is again a test function, with `𝓕(ρ_ε * φ) = 𝓕ρ_ε 𝓕φ`, `|𝓕ρ_ε| ≤ 1`
and `𝓕ρ_ε(ξ) → 1` as `ε → 0`.
-/

public section

namespace IntermittentField

open MeasureTheory FourierTransform Convolution
open scoped ENNReal

local notation "TF" d => TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤

section Rho

variable (d : ℕ) (ε : ℝ) (hε : 0 < ε)

/-- The standard mollifier of radius `ε > 0`: a smooth even bump of integral one. -/
@[expose] noncomputable def sglift_rho : EuclideanSpace ℝ (Fin d) → ℝ :=
  (⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d))).normed
    volume

/-- The mollifier is smooth. -/
theorem sglift_rho_contDiff : ContDiff ℝ (⊤ : ℕ∞) (sglift_rho d ε hε) :=
  ContDiffBump.contDiff_normed _

/-- The mollifier is nonnegative. -/
theorem sglift_rho_nonneg (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ sglift_rho d ε hε x :=
  ContDiffBump.nonneg_normed _ x

/-- The mollifier has integral `1`. -/
theorem sglift_rho_integral : ∫ x, sglift_rho d ε hε x = 1 :=
  ContDiffBump.integral_normed _

/-- The mollifier is integrable. -/
theorem sglift_rho_integrable : Integrable (sglift_rho d ε hε) :=
  ContDiffBump.integrable_normed _

/-- The mollifier has compact support. -/
theorem sglift_rho_compact : HasCompactSupport (sglift_rho d ε hε) :=
  ContDiffBump.hasCompactSupport_normed _

/-- The mollifier is even. -/
theorem sglift_rho_neg (x : EuclideanSpace ℝ (Fin d)) : sglift_rho d ε hε (-x) = sglift_rho d ε hε x :=
  ContDiffBump.normed_neg _ _

/-- The mollifier vanishes outside the ball of radius `ε`. -/
theorem sglift_rho_zero_of_le {x : EuclideanSpace ℝ (Fin d)} (hx : ε < ‖x‖) :
    sglift_rho d ε hε x = 0 := by
  by_contra h
  have hx' : x ∈ Function.support (sglift_rho d ε hε) := h
  unfold sglift_rho at hx'
  rw [ContDiffBump.support_normed_eq] at hx'
  simp at hx'
  linarith

end Rho

/-- Lebesgue measure on `ℝ^d` is invariant under negation. -/
theorem sglift_negInv (d : ℕ) : (volume : Measure (EuclideanSpace ℝ (Fin d))).IsNegInvariant :=
  ⟨Measure.map_neg_eq_self _⟩

/-- The mollified test function `ρ_ε * φ`. -/
@[expose] noncomputable def sglift_moll {d : ℕ} (ε : ℝ) (hε : 0 < ε) (φ : TF d) : TF d :=
  haveI := sglift_negInv d
  ⟨sglift_rho d ε hε ⋆[ContinuousLinearMap.mul ℝ ℝ] φ,
    HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ) (sglift_rho_compact d ε hε)
      (sglift_rho_contDiff d ε hε) (φ.continuous.locallyIntegrable),
    HasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ) (sglift_rho_compact d ε hε) φ.hasCompactSupport, by simp⟩

end IntermittentField
