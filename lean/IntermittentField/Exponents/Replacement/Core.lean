module

public import IntermittentField.Exponents.Replacement.Setup
import AnomalousScaling.LocalStability.Meas.Solution

/-!
# Weak solutions of differences and of a.e.-equal fields

Two small facts used by `Multi.lean` in the proof of Lemma 8.3 (`sections/08-exponents.tex:133–138`):
the difference of two weak solutions is a weak solution, and weak solutions only depend on the
coefficient field almost everywhere.
-/

public section

open MeasureTheory Homogenization AnomalousScaling
open Algsuperdiff.Section4.Support (IsDivFormWeakSolutionOn)

namespace IntermittentField

/-- The difference of two weak solutions is a weak solution. -/
theorem exrepl_solution_sub {d : ℕ} {U : Set (Vec d)} {a : CoeffField d} (ha : IsUniformlyElliptic U a)
    {u v : H1Function U} (hu : IsDivFormWeakSolutionOn a U u 0)
    (hv : IsDivFormWeakSolutionOn a U v 0) : IsDivFormWeakSolutionOn a U (u - v) 0 := by
  intro φ
  have h1 := hu φ
  have h2 := hv φ
  simp only [Pi.zero_apply, vecDot_zero_left, integral_zero, neg_zero] at h1 h2 ⊢
  have hint := AnomalousScaling.LocalStability.locMeas_integrable_vecDot (exrepl_memLp_flux ha u) φ.grad_memVectorL2
  have hint2 := AnomalousScaling.LocalStability.locMeas_integrable_vecDot (exrepl_memLp_flux ha v) φ.grad_memVectorL2
  have : (fun x ↦ vecDot (matVecMul (a x) ((u - v).grad x)) (φ.grad x)) =
      fun x ↦ vecDot (matVecMul (a x) (u.grad x)) (φ.grad x) -
        vecDot (matVecMul (a x) (v.grad x)) (φ.grad x) := by
    funext x
    rw [H1Function.sub_grad]
    change vecDot (matVecMul (a x) (u.grad x - v.grad x)) (φ.grad x) = _
    rw [show matVecMul (a x) (u.grad x - v.grad x) =
      matVecMul (a x) (u.grad x) - matVecMul (a x) (v.grad x) from
        Matrix.mulVec_sub (a x) (u.grad x) (v.grad x)]
    simp only [vecDot, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [this, integral_sub hint hint2, h1, h2]
  ring

/-- A weak solution for a field is one for any field agreeing with it almost everywhere. -/
theorem exrepl_solution_congr {d : ℕ} {U : Set (Vec d)} {a a' : CoeffField d} {v : H1Function U}
    (h : ∀ᵐ x ∂volume.restrict U, a x = a' x) (hv : IsDivFormWeakSolutionOn a' U v 0) :
    IsDivFormWeakSolutionOn a U v 0 := by
  intro φ
  exact (integral_congr_ae (h.mono fun x hx ↦ by rw [hx])).trans (hv φ)

end IntermittentField
