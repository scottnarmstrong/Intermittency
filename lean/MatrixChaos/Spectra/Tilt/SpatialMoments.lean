module

public import MatrixChaos.Spectra.Flow
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import MatrixChaos.Spectra.Tilt.Weight
import Mathlib.MeasureTheory.Integral.Prod

/-! Moments of the tilt on a finite spatial measure. -/

public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {θ : Fin d → ℝ} {hθ : θ ∈ sumZero d}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hΞm : Measurable Ξ} {hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ}

/-- Weighting by a bounded test on a finite spatial measure preserves the tilt moments. -/
theorem memLp_weighted_tiltWeight (hE' : IsSmoothContVersion hX β E')
    (hL : ∀ x : EuclideanSpace ℝ (Fin d),
      let v := energyExponent d σS2 β
      IsDriftedBrownian
        (fun t ω => qrLog (detOneFlow σS2 σΩ2 β E' t ω x * Ξ x)
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x))
        (qrDrift d hd v) (Matrix.of fun i j => spectraK d hd v * projSumZero d (Pi.single j 1) i) P)
    (t : ℝ≥0) {q : ℝ} (hq : 0 < q)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfm : Measurable f) {b : ℝ} (hfb : ∀ x, |f x| ≤ b) :
    let w := fun ω x => tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
    MemLp (fun p => f p.2 * w p.1 p.2) (ENNReal.ofReal q) (P.prod μ) := by
  intro w
  let G (p : Ω × EuclideanSpace ℝ (Fin d)) := f p.2 * w p.1 p.2
  have hm : Measurable G := (hfm.comp measurable_snd).mul (measurable_tiltWeight hE' t)
  have hQm : Measurable (fun p => ‖G p‖ ^ q) :=
    ((Real.continuous_rpow_const hq.le).measurable.comp hm.norm)
  have hf (x : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun ω => w ω x ^ q) P ∧
        (∫ ω, w ω x ^ q ∂P) = Real.exp ((q ^ 2 - q) *
          qrRate d hd (energyExponent d σS2 β) hv0
            (tiltPoint d hd (energyExponent d σS2 β) θ hθ) * t) := by
    simpa only [w, tiltWeight] using integral_rpow_tilt_exponential hv0 (hθ := hθ) (hL x) t q
  have hw (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ w ω x := Real.exp_nonneg _
  have hnorm (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
      ‖G (ω, x)‖ ^ q = |f x| ^ q * w ω x ^ q := by
    rw [Real.norm_eq_abs, show G (ω, x) = f x * w ω x from rfl, abs_mul,
      abs_of_nonneg (hw ω x), Real.mul_rpow (abs_nonneg _) (hw ω x)]
  refine (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (by simp [hq] : ENNReal.ofReal q ≠ 0) ENNReal.ofReal_ne_top).1 ?_
  simp only [ENNReal.toReal_ofReal hq.le]
  refine (integrable_prod_iff' hQm.aestronglyMeasurable).2 ⟨.of_forall fun x => ?_, ?_⟩
  · simp_rw [hnorm]
    exact (hf x).1.const_mul _
  · let C := b ^ q * Real.exp ((q ^ 2 - q) * qrRate d hd (energyExponent d σS2 β) hv0
          (tiltPoint d hd (energyExponent d σS2 β) θ hθ) * t)
    refine (integrable_const C).mono'
      (hQm.norm.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable ?_
    exact .of_forall fun x => by
      simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), hnorm]
      rw [Real.norm_of_nonneg (integral_nonneg fun ω => mul_nonneg
        (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (hw ω x) _)),
        integral_const_mul, (hf x).2]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hfb x) hq.le)
        (Real.exp_nonneg _)

end MatrixChaos.Spectra
