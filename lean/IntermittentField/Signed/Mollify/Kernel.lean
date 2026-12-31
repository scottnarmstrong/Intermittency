module

public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The scaled mollifier `ρ_ε` and `S_ε f = ρ_ε * f`

`sections/01-statements.tex:199-202`: `S_ε` is the convolution with `ε^{-d} ρ(·/ε)` for a smooth, even,
nonnegative `ρ` of integral one supported in the unit ball. This file fixes the two definitions and the
elementary properties of the scaled kernel used by every other file of `Signed/Mollify/`.
-/

public section

namespace IntermittentField

open MeasureTheory Metric

variable {d : ℕ}

/-- The scaled mollifier `ρ_ε z = ε^{-d} ρ(ε^{-1} z)`. -/
@[expose] noncomputable def sgmolRho (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ε⁻¹ ^ d * ρ (ε⁻¹ • z)

/-- The mollification `S_ε f (x) = ∫ ρ_ε(x - y) f(y) dy`. -/
@[expose] noncomputable def sgmolS (ρ : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, sgmolRho ρ ε (x - y) * f y

/-- The kernel `ρ_ε` is smooth. -/
theorem sgmolRho_contDiff {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hρ : ContDiff ℝ (⊤ : ℕ∞) ρ) (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (sgmolRho ρ ε) :=
  ContDiff.mul contDiff_const (hρ.comp (contDiff_const_smul ε⁻¹))

/-- The kernel `ρ_ε` is nonnegative. -/
theorem sgmolRho_nonneg {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hnn : ∀ x, 0 ≤ ρ x) {ε : ℝ} (hε : 0 < ε)
    (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ sgmolRho ρ ε z :=
  mul_nonneg (pow_nonneg (inv_nonneg.2 hε.le) _) (hnn _)

/-- The kernel `ρ_ε` is supported in the ball `B(0, ε)`. -/
theorem tsupport_sgmolRho_subset {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hsupp : tsupport ρ ⊆ ball 0 1)
    {ε : ℝ} (hε : 0 < ε) : tsupport (sgmolRho ρ ε) ⊆ ball 0 ε := by
  have h1 : tsupport (sgmolRho ρ ε) ⊆ (ε⁻¹ • ·) ⁻¹' tsupport ρ := by
    refine closure_minimal (fun z hz ↦ ?_) ?_
    · refine subset_closure ?_
      by_contra h
      exact hz (by simp [sgmolRho, Function.notMem_support.1 h])
    · exact (isClosed_tsupport ρ).preimage (continuous_const_smul _)
  intro z hz
  have := hsupp (h1 hz)
  rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_lt_iff₀ hε, mul_one] at this
  exact mem_ball_zero_iff.2 this

/-- The kernel `ρ_ε` has compact support. -/
theorem sgmolRho_hasCompactSupport {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : tsupport ρ ⊆ ball 0 1) {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (sgmolRho ρ ε) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) ε).of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_sgmolRho_subset hsupp hε).trans ball_subset_closedBall)

/-- The kernel `ρ_ε` has integral one. -/
theorem integral_sgmolRho {ρ : EuclideanSpace ℝ (Fin d) → ℝ} (hint : ∫ x, ρ x = 1) {ε : ℝ}
    (hε : 0 < ε) : ∫ z, sgmolRho ρ ε z = 1 := by
  have h := Measure.integral_comp_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) ρ ε⁻¹
  simp only [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hε d)] at h
  simp only [sgmolRho, integral_const_mul, h, hint, smul_eq_mul, mul_one]
  rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hε.ne')]

end IntermittentField
