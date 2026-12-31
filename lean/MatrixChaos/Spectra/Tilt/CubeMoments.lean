module

public import MatrixChaos.Spectra.Flow
import MatrixChaos.Spectra.Moments.Cube
import MatrixChaos.Spectra.Tilt.GeometricMoment
import MatrixChaos.Spectra.Tilt.Weight
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-! The cube moments of the tilt measures, Lemma 12.5(iii) (`12-spectra.tex:88`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hd : 2 ≤ d} {hv0 : 0 < energyExponent d σS2 β}
  {θ : Fin d → ℝ} {hθ : θ ∈ sumZero d}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {hΞm : Measurable Ξ} {hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ}

private theorem lintegral_rpow_le_measure_rpow {V : Type*} [MeasurableSpace V] {μ : Measure V}
    {f : V → ℝ≥0∞} (hf : AEMeasurable f μ) {s : ℝ} (hs : 1 < s) :
    (∫⁻ x, f x ∂μ) ^ s ≤ μ univ ^ (s - 1) * ∫⁻ x, f x ^ s ∂μ := by
  have hs0 : 0 < s := one_pos.trans hs
  have hpq := Real.HolderConjugate.conjExponent hs
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf (g := 1) aemeasurable_const
  simp only [Pi.mul_apply, Pi.one_apply, mul_one, ENNReal.one_rpow, lintegral_one] at h
  refine (ENNReal.rpow_le_rpow h hs0.le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hs0.ne', ENNReal.rpow_one, mul_comm]
  congr 2
  rw [Real.conjExponent]
  field_simp

/-- The moment of a finite-depth tilt mass, by Jensen's inequality in space. -/
theorem lintegral_tiltWeight_setLIntegral_rpow_le (hE' : IsSmoothContVersion hX β E')
    (hL : ∀ x : EuclideanSpace ℝ (Fin d),
      let v := energyExponent d σS2 β
      IsDriftedBrownian
        (fun t ω => qrLog (detOneFlow σS2 σΩ2 β E' t ω x * Ξ x)
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x))
        (qrDrift d hd v) (Matrix.of fun i j => spectraK d hd v * projSumZero d (Pi.single j 1) i) P)
    (t : ℝ≥0) {s : ℝ} (hs : 1 < s) (Q : Set (EuclideanSpace ℝ (Fin d))) :
    ∫⁻ ω, (∫⁻ x in Q, ENNReal.ofReal (tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
        (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x))) ^ s ∂P ≤
      volume Q ^ s * ENNReal.ofReal (Real.exp ((s ^ 2 - s) *
        qrRate d hd (energyExponent d σS2 β) hv0
          (tiltPoint d hd (energyExponent d σS2 β) θ hθ) * t)) := by
  let w ω x := tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
    (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
  have hs0 : 0 < s := one_pos.trans hs
  have hm : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (w p.1 p.2) :=
    (measurable_tiltWeight hE' t).ennreal_ofReal
  have hw (x : EuclideanSpace ℝ (Fin d)) : ∫⁻ ω, ENNReal.ofReal (w ω x) ^ s ∂P =
      ENNReal.ofReal (Real.exp ((s ^ 2 - s) * qrRate d hd (energyExponent d σS2 β) hv0
        (tiltPoint d hd (energyExponent d σS2 β) θ hθ) * t)) := by
    have h := integral_rpow_tilt_exponential hv0 (hθ := hθ) (hL x) t s
    rw [← h.2, ofReal_integral_eq_lintegral_ofReal h.1
      (.of_forall fun _ => Real.rpow_nonneg (Real.exp_nonneg _) _)]
    exact lintegral_congr fun ω => ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hs0.le
  calc
    _ ≤ ∫⁻ ω, volume Q ^ (s - 1) * (∫⁻ x in Q, ENNReal.ofReal (w ω x) ^ s) ∂P := by
      refine lintegral_mono fun ω => ?_
      have h := lintegral_rpow_le_measure_rpow (μ := volume.restrict Q)
        (f := fun x => ENNReal.ofReal (w ω x)) (hm.comp measurable_prodMk_left).aemeasurable hs
      rwa [Measure.restrict_apply_univ] at h
    _ = volume Q ^ (s - 1) * ∫⁻ x in Q, (∫⁻ ω, ENNReal.ofReal (w ω x) ^ s ∂P) := by
      have hms := hm.pow_const s
      rw [lintegral_const_mul _ hms.lintegral_prod_right', lintegral_lintegral_swap hms.aemeasurable]
    _ = _ := by
      simp_rw [hw]
      rw [setLIntegral_const, mul_comm (ENNReal.ofReal _), ← mul_assoc]
      congr 1
      nth_rw 2 [← ENNReal.rpow_one (volume Q)]
      rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_pos.2 hs).le zero_le_one, sub_add_cancel]

/-- The constant in the cube moments. -/
@[expose] noncomputable def cubeMomentConst (d : ℕ) (s δ C : ℝ) : ℝ :=
  (1 + C ^ s⁻¹ * Real.exp d * (1 - Real.exp (-((s - 1) * δ / s)))⁻¹) ^ s

theorem cubeMomentConst_pos {s δ C : ℝ} (hs : 1 < s) (hδ : 0 < δ) (hC : 0 ≤ C) :
    0 < cubeMomentConst d s δ C := by
  have h : Real.exp (-((s - 1) * δ / s)) < 1 := Real.exp_lt_one_iff.2
    (neg_lt_zero.2 (div_pos (mul_pos (sub_pos.2 hs) hδ) (one_pos.trans hs)))
  have h' := inv_pos.2 (sub_pos.2 h)
  unfold cubeMomentConst
  positivity

/-- Cube moments of a tilt measure, from the bound of the increments and the test on the cube. -/
theorem lintegral_tiltLimit_cube_rpow_le (hE' : IsSmoothContVersion hX β E')
    (hL : ∀ x : EuclideanSpace ℝ (Fin d),
      let v := energyExponent d σS2 β
      IsDriftedBrownian
        (fun t ω => qrLog (detOneFlow σS2 σΩ2 β E' t ω x * Ξ x)
          (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x))
        (qrDrift d hd v) (Matrix.of fun i j => spectraK d hd v * projSumZero d (Pi.single j 1) i) P)
    {σ : Ω → Measure (EuclideanSpace ℝ (Fin d))} (hσf : ∀ ω, IsLocallyFiniteMeasure (σ ω))
    {s δ C : ℝ} (hs : 1 < s) (hC : 0 ≤ C) (hδ : 0 < δ)
    (a : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    let I := qrRate d hd (energyExponent d σS2 β) hv0
      (tiltPoint d hd (energyExponent d σS2 β) θ hθ)
    let f : EuclideanSpace ℝ (Fin d) → ℝ := (closedCube a r hr).indicator 1
    let w := fun (t : ℝ≥0) ω x => tiltWeight σS2 σΩ2 β E' hd hv0 θ hθ Ξ hΞm hΞ t ω x
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
    ∀ (_ : δ ≤ d - s * I)
      (_ : ∀ j : ℕ, AEStronglyMeasurable (fun ω => ∫ x, f x * w j ω x) P)
      (_ : ∀ᵐ ω ∂P, Tendsto (fun j : ℕ => ∫ x, f x * w j ω x) atTop (𝓝 (∫ x, f x ∂σ ω)))
      (_ : ∀ j : ℕ, ∀ᵐ ω ∂P, LocallyIntegrable (w j ω) volume)
      (_ : ∀ j : ℕ, ∫⁻ ω, ENNReal.ofReal (|∫ x, f x * (w (j + 1 : ℕ) ω x - w j ω x)| ^ s) ∂P ≤
        ENNReal.ofReal (C * (volume (closedCube a r hr)).toReal *
          Real.exp (-(s - 1) * (d - s * I) * j))),
    ∫⁻ ω, σ ω (closedCube a r hr) ^ s ∂P ≤
      ENNReal.ofReal (cubeMomentConst d s δ C * (r ^ d) ^ s * r ^ (-(s ^ 2 - s) * I)) := by
  intro I f w hgap hU hlim hwi hinc
  let Q := closedCube a r hr
  have hs0 : 0 < s := one_pos.trans hs
  have hQm : MeasurableSet Q :=
    (Metric.isClosed_closedBall.preimage (PiLp.continuous_ofLp 2 _)).measurableSet
  have hQc : IsCompact Q :=
    (PiLp.homeomorph 2 _).isCompact_preimage.2 (isCompact_closedBall _ _)
  have hvol : volume Q = ENNReal.ofReal (r ^ d) := energyLimit_closedCube_volume a hr
  have hw0 (t : ℝ≥0) ω x : 0 ≤ w t ω x := Real.exp_nonneg _
  have hfw (u : EuclideanSpace ℝ (Fin d) → ℝ) : (∫ x, f x * u x) = ∫ x in Q, u x := by
    rw [← integral_indicator hQm]
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ Q <;> simp [f, Q, hx]
  have hI : 0 ≤ I := tiltRate_nonneg hv0 hd θ hθ
  have hσQ (ω : Ω) : ENNReal.ofReal (|∫ x, f x ∂σ ω| ^ s) = σ ω Q ^ s := by
    have := hσf ω
    have hfin : σ ω Q ≠ ⊤ := hQc.measure_lt_top.ne
    have h : ∫ x, f x ∂σ ω = (σ ω Q).toReal := by
      simpa [Measure.real] using integral_indicator_one (μ := σ ω) hQm
    rw [h, abs_of_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hs0.le, ENNReal.ofReal_toReal hfin]
  have h := lintegral_limit_rpow_le_of_increments (d := d) hs hI hC hδ hgap hr hr1 hU hlim
    (fun n => ?_) fun j => ?_
  · exact (lintegral_congr hσQ).symm.trans_le h
  · refine le_trans (lintegral_mono fun ω => ?_)
      ((lintegral_tiltWeight_setLIntegral_rpow_le (hθ := hθ) (hv0 := hv0) (hΞm := hΞm) (hΞ := hΞ) hE' hL n hs
        Q).trans_eq ?_)
    · rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs0.le, hfw]
      refine ENNReal.rpow_le_rpow ?_ hs0.le
      rw [← Real.enorm_eq_ofReal_abs]
      refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun x => ?_)
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hw0 _ _ _)]
    · rw [hvol, ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le,
        ← ENNReal.ofReal_mul (by positivity)]
      rfl
  · have h := hinc j
    rw [hvol, ENNReal.toReal_ofReal (by positivity)] at h
    refine le_trans (lintegral_mono_ae ?_) h
    filter_upwards [hwi j, hwi (j + 1)] with ω h₁ h₂
    have hsub : ∫ x, f x * (w (j + 1 : ℕ) ω x - w j ω x) =
        (∫ x, f x * w (j + 1 : ℕ) ω x) - ∫ x, f x * w j ω x := by
      rw [hfw, hfw, hfw]
      exact integral_sub (h₂.integrableOn_isCompact hQc) (h₁.integrableOn_isCompact hQc)
    rw [hsub]

end MatrixChaos.Spectra
