module

public import MatrixChaos.Spectra.Flow
public import MatrixChaos.Frozen.Defs.SatisfiesK1
import MatrixChaos.Spectra.Brownian.Restart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.Units
import MatrixChaos.Spectra.FlowSpace

/-! # Bands of the smooth version near a point

The modulus `Υ_i(x)` bounds the band and its increments near `x` (`12-spectra.tex:121`), and the
flow of a smooth version starts at the identity at all points on one event of full probability. -/

public section

open MeasureTheory Matrix
open scoped ENNReal NNReal

namespace MatrixChaos

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem differentiable_toCLM_detOneFlow (hE' : IsSmoothContVersion hX β E') (t : ℝ≥0)
    (ω : Ω) : Differentiable ℝ fun x =>
      Matrix.toEuclideanCLM (𝕜 := ℝ) (detOneFlow σS2 σΩ2 β E' t ω x) := by
  let L : (Fin d → Fin d → ℝ) →L[ℝ] (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    LinearMap.toContinuousLinearMap
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toAlgEquiv.toLinearEquiv.toLinearMap
  have h : Differentiable ℝ fun x => (fun i j => detOneFlow σS2 σΩ2 β E' t ω x i j) :=
    differentiable_pi.mpr fun i => differentiable_pi.mpr fun j =>
      (contDiff_detOneFlow_apply hE' t ω i j).differentiable (by simp)
  exact L.differentiable.comp h

private theorem differentiable_toCLM_bandFlow (hE' : IsSmoothContVersion hX β E') {s t : ℝ≥0}
    (hst : s ≤ t) (ω : Ω) : Differentiable ℝ fun x => Matrix.toEuclideanCLM (𝕜 := ℝ)
      (bandFlow σS2 σΩ2 β E' s t ω x hst (detOneFlow_det_ne_zero hE' s ω x)) := by
  intro x
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
  have hu (y : EuclideanSpace ℝ (Fin d)) : IsUnit (detOneFlow σS2 σΩ2 β E' s ω y) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (detOneFlow_det_ne_zero hE' s ω y))
  have he (y : EuclideanSpace ℝ (Fin d)) : T (detOneFlow σS2 σΩ2 β E' s ω y)⁻¹ =
      Ring.inverse (T (detOneFlow σS2 σΩ2 β E' s ω y)) := by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    obtain ⟨u, hu⟩ := hu y
    rw [← hu, Ring.inverse_unit]
    exact (Ring.inverse_unit (Units.map (T.toAlgEquiv.toRingEquiv.toMonoidHom) u)).symm
  have hinv : DifferentiableAt ℝ (fun y => T (detOneFlow σS2 σΩ2 β E' s ω y)⁻¹) x := by
    simp only [he]
    obtain ⟨u, hu'⟩ := (hu x).map T
    have h := differentiableAt_inverse (𝕜 := ℝ)
      (R := EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) u.isUnit
    rw [hu'] at h
    exact h.comp x (differentiable_toCLM_detOneFlow hE' s ω x)
  have h := (differentiable_toCLM_detOneFlow hE' t ω x).mul hinv
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  exact map_mul T _ _

/-- A bound on `Υ_i(x)` bounds the band at `x` and its increments on the ball of radius
`3√d e^{-i}`. -/
theorem bandFlow_bounds_of_bandModulus_le (hE' : IsSmoothContVersion hX β E') (i : ℕ) (ω : Ω)
    (x : EuclideanSpace ℝ (Fin d)) {U : ℝ} (hU : 0 ≤ U)
    (h : bandModulus hE' i ω x ≤ ENNReal.ofReal U) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ Metric.closedBall x (3 * Real.sqrt d * Real.exp (-(i : ℝ)))) :
    let B := fun y => bandFlow σS2 σΩ2 β E' i (i + 1) ω y (le_add_of_nonneg_right zero_le_one)
      (detOneFlow_det_ne_zero hE' i ω y)
    matrixOpNorm (B x) ≤ U ∧ matrixOpNorm (B y - B x) ≤ Real.exp i * U * dist y x := by
  intro B
  have hb (y : EuclideanSpace ℝ (Fin d))
      (hy : y ∈ Metric.closedBall x (3 * Real.sqrt d * Real.exp (-(i : ℝ)))) :
      matrixOpNorm (B y) + matrixOpNorm (B y)⁻¹ + Real.exp (-(i : ℝ)) *
        ‖fderiv ℝ (fun y' => Matrix.toEuclideanCLM (𝕜 := ℝ) (B y')) y‖ ≤ U :=
    (ENNReal.ofReal_le_ofReal_iff hU).mp ((le_iSup₂ (f := fun y (_ : y ∈ Metric.closedBall x
      (3 * Real.sqrt d * Real.exp (-(i : ℝ)))) => ENNReal.ofReal (matrixOpNorm (B y) +
        matrixOpNorm (B y)⁻¹ + Real.exp (-(i : ℝ)) *
          ‖fderiv ℝ (fun y' => Matrix.toEuclideanCLM (𝕜 := ℝ) (B y')) y‖)) y hy).trans h)
  have hx : x ∈ Metric.closedBall x (3 * Real.sqrt d * Real.exp (-(i : ℝ))) :=
    Metric.mem_closedBall_self (by positivity)
  have hn (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ matrixOpNorm A := norm_nonneg _
  constructor
  · have := hb x hx
    have : 0 ≤ Real.exp (-(i : ℝ)) *
      ‖fderiv ℝ (fun y' => Matrix.toEuclideanCLM (𝕜 := ℝ) (B y')) x‖ := by positivity
    linarith [hn (B x)⁻¹]
  · have hd (y : EuclideanSpace ℝ (Fin d))
        (hy : y ∈ Metric.closedBall x (3 * Real.sqrt d * Real.exp (-(i : ℝ)))) :
        ‖fderiv ℝ (fun y' => Matrix.toEuclideanCLM (𝕜 := ℝ) (B y')) y‖ ≤ Real.exp i * U := by
      have h₁ : Real.exp (-(i : ℝ)) *
          ‖fderiv ℝ (fun y' => Matrix.toEuclideanCLM (𝕜 := ℝ) (B y')) y‖ ≤ U := by
        linarith [hb y hy, hn (B y), hn (B y)⁻¹]
      rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h₁
    have h₂ := (convex_closedBall x _).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => differentiable_toCLM_bandFlow hE' _ ω y) hd hx hy
    rw [← map_sub, ← dist_eq_norm] at h₂
    exact h₂

/-- The flow of a smooth version starts at the identity at all points, on a common event. -/
theorem ae_forall_detOneFlow_zero (hd : 2 ≤ d) (hk₀ : SatisfiesK1 k₀) (hk₀1 : k₀ 0 = 1)
    (hE' : IsSmoothContVersion hX β E') :
    ∀ᵐ ω ∂P, ∀ x, detOneFlow σS2 σΩ2 β E' 0 ω x = 1 := by
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin d))
  filter_upwards [(ae_ball_iff hSc).mpr fun x _ => detOneFlow_initial_ae hd hk₀ hk₀1 hE' x]
    with ω hω
  exact fun x => congrFun ((Spectra.continuous_detOneFlow hE' 0 ω).ext_on hSd continuous_const hω) x

end MatrixChaos
