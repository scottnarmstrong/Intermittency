module

public import MatrixChaos.Composition.Signed.Cond.Smoothing
public import MatrixChaos.Frozen.Defs.funPairing
public import MatrixChaos.Frozen.Defs.testMatrix
import MatrixChaos.Common.Euler.MomentsQ.Increment
import MatrixChaos.Composition.Signed.Cond.Ibp
import MatrixChaos.Composition.Signed.Ibp.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! # The deterministic identity `∫ (𝖯_σ Φ) : DYᵀ = -∫ Y · (𝖯_σ div Φ)`

`sections/07-pf-composition.tex:28` (last sentence): for a `C¹` field `Y` for which the double integrals
converge absolutely, Fubini's theorem and the integration by parts for the translates `Φ(· + σz)` give the
identity.
-/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- The identity for a fixed `C¹` field `Y`, given the absolute convergence of the double integrals. -/
theorem funPairing_gaussSmooth_eq {Y : EuclideanSpace ℝ (Fin d) → Fin d → ℝ}
    (hY : ContDiff ℝ 1 Y) {Φ : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΦ : ∀ i j, ContDiff ℝ 1 (Φ i j)) (hc : ∀ i j, HasCompactSupport (Φ i j)) {σ : ℝ}
    (hJ1 : ∀ j, Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      (jacobian (fun z i => Φ i j z) (p.1 + σ • p.2)).trace * Y p.1 j)
      (volume.prod (stdGaussian (EuclideanSpace ℝ (Fin d)))))
    (hJ2 : ∀ i j, Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
      Φ i j (p.1 + σ • p.2) * (jacobian Y p.1)ᵀ i j)
      (volume.prod (stdGaussian (EuclideanSpace ℝ (Fin d))))) :
    ∫ y, frob (Matrix.of fun i j => gaussSmooth (Φ i j) σ y) (jacobian Y y)ᵀ =
      -∑ j, ∫ y, Y y j *
        gaussSmooth (fun x => (jacobian (fun z i => Φ i j z) x).trace) σ y := by
  set γ₀ := stdGaussian (EuclideanSpace ℝ (Fin d))
  set K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ := fun y z =>
    ∑ i, ∑ j, Φ i j (y + σ • z) * (jacobian Y y)ᵀ i j with hK
  have hKi : Integrable (Function.uncurry K) (volume.prod γ₀) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hJ2 i j
  have hstep1 : ∀ y, frob (Matrix.of fun i j => gaussSmooth (Φ i j) σ y) (jacobian Y y)ᵀ =
      ∫ z, K y z ∂γ₀ := by
    intro y
    have hint : ∀ i j, Integrable (fun z => Φ i j (y + σ • z) * (jacobian Y y)ᵀ i j) γ₀ := by
      intro i j
      obtain ⟨B, hB⟩ := (hΦ i j).continuous.bounded_above_of_compact_support (hc i j)
      refine Integrable.mul_const (Integrable.of_bound (C := B) ?_ (ae_of_all _ fun z => hB _)) _
      exact ((hΦ i j).continuous.comp
        (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) => y + σ • z)).aestronglyMeasurable
    simp only [frob_eq_sum_entries, Matrix.of_apply, gaussSmooth, hK]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
    exact Finset.sum_congr rfl fun j _ => (integral_mul_const _ _).symm
  have hstep3 : ∀ z : EuclideanSpace ℝ (Fin d), ∫ y, K y z = -∫ y, ∑ j,
      (jacobian (fun w i => Φ i j w) (y + σ • z)).trace * Y y j := by
    intro z
    have h := integral_frob_jacobian_transpose hY (Φ := fun i j y => Φ i j (y + σ • z))
      (fun i j => (hΦ i j).comp (contDiff_id.add contDiff_const))
      (fun i j => (hc i j).comp_homeomorph (Homeomorph.addRight (σ • z)))
    calc ∫ y, K y z
        = ∫ y, frob (Matrix.of fun i j => Φ i j (y + σ • z)) (jacobian Y y)ᵀ :=
          integral_congr_ae (ae_of_all _ fun y => (frob_eq_sum_entries _ _).symm)
      _ = _ := h
      _ = _ := by
          congr 1
          refine integral_congr_ae (ae_of_all _ fun x => Finset.sum_congr rfl fun j _ => ?_)
          exact congrArg (fun m => m.trace * Y x j)
            (jacobian_comp_add_right (fun w i => Φ i j w) (σ • z) x)
  have hsum : ∫ z, ∫ y, ∑ j, (jacobian (fun w i => Φ i j w) (y + σ • z)).trace * Y y j ∂volume ∂γ₀ =
      ∑ j, ∫ y, Y y j * gaussSmooth (fun x => (jacobian (fun z i => Φ i j z) x).trace) σ y := by
    have ha : ∀ᵐ z ∂γ₀, ∫ y, ∑ j, (jacobian (fun w i => Φ i j w) (y + σ • z)).trace * Y y j =
        ∑ j, ∫ y, (jacobian (fun w i => Φ i j w) (y + σ • z)).trace * Y y j := by
      filter_upwards [ae_all_iff.2 fun j => (hJ1 j).prod_left_ae] with z hz
      exact integral_finsetSum _ fun j _ => hz j
    rw [integral_congr_ae ha, integral_finsetSum _ fun j _ => (hJ1 j).integral_prod_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (integral_integral_swap
      (f := fun y z => (jacobian (fun w i => Φ i j w) (y + σ • z)).trace * Y y j) (hJ1 j)).symm.trans ?_
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [gaussSmooth]
    rw [integral_mul_const, mul_comm]
  calc ∫ y, frob (Matrix.of fun i j => gaussSmooth (Φ i j) σ y) (jacobian Y y)ᵀ
      = ∫ y, ∫ z, K y z ∂γ₀ := integral_congr_ae (ae_of_all _ hstep1)
    _ = ∫ z, ∫ y, K y z ∂volume ∂γ₀ := integral_integral_swap hKi
    _ = ∫ z, -∫ y, ∑ j, (jacobian (fun w i => Φ i j w) (y + σ • z)).trace * Y y j ∂volume ∂γ₀ :=
        integral_congr_ae (ae_of_all _ hstep3)
    _ = _ := by rw [integral_neg, hsum]

end MatrixChaos
