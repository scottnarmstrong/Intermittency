module

public import SpontaneousStochasticity.Reinsert.Commutator
public import Homogenization.Ambient.HilbertFinite
import Mathlib.Tactic.Ring

/-! # The normalized oscillation bound for the mollified gradient -/

public section

namespace SpontaneousStochasticity.Reinsert

open Homogenization Radial MeasureTheory Algsuperdiff.Section4.Support
open scoped Convolution

/-- The Euclidean mollified gradient estimate in sections/05-contraction.tex:329.
The estimate uses the actual derivative of the convolution at the cube center. -/
theorem exists_reinsertion_mollified_gradient_bound {d : ℕ} (ζ : Vec d → ℝ)
    (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ {x | euclideanNorm x < (1 / 2 : ℝ)}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : ℤ) (z : Vec d),
    let Q := openCube z ((3 : ℝ) ^ m)
    ∀ u : H1Function Q,
    let M := radialMollifier ζ m ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] Q.indicator u.toFun
    ‖HilbertVec.ofVec (fun i => (fderiv ℝ M z) (basisVec i))‖ ≤
      C * (3 : ℝ) ^ (-m) * normalizedL2On Q (fun x => u x - volumeAverage Q u.toFun) := by
  obtain ⟨C, hC, hbound⟩ := exists_reinsertion_mollified_gradient_entry_bound ζ hζ hζc hζs
  refine ⟨d * C, by positivity, ?_⟩
  intro m z Q u M
  let a (i : Fin d) := (fderiv ℝ M z) (basisVec i)
  let A := C * (3 : ℝ) ^ (-m) * normalizedL2On Q (fun x => u x - volumeAverage Q u.toFun)
  have hA : 0 ≤ A := mul_nonneg (by positivity) (normalizedL2On_nonneg _ _)
  have ha : ‖a‖ ≤ A := by
    refine (pi_norm_le_iff_of_nonneg hA).2 fun i => ?_
    have he : a i = ∫ x in Q, radialMollifier ζ m (z - x) * u.grad x i :=
      reinsertion_radial_fderiv_eq_gradient_pairing ζ hζ hζc hζs m z i u
    rw [he, Real.norm_eq_abs]
    exact hbound m z i u
  calc
    ‖HilbertVec.ofVec a‖ ≤ (d : ℝ) * ‖a‖ := HilbertVec.norm_ofVec_le_mul_norm _
    _ ≤ (d : ℝ) * A := mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg d)
    _ = _ := by dsimp only [A]; ring

end SpontaneousStochasticity.Reinsert
