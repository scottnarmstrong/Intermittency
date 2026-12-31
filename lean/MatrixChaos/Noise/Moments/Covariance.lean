module

public import Mathlib.MeasureTheory.Integral.Prod
public import MatrixChaos.Noise.Moments.Schur
import Mathlib.MeasureTheory.Integral.Bochner.Set
import MatrixChaos.Noise.Kernel.Profile
import MatrixChaos.Separable.KernelEst.Log
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

/-! # Covariance of a spatial pairing

The covariance of a spatial integral is the integral of the covariance kernel.
Square integrability on the finite spatial measure suffices for Fubini.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MatrixChaos.Noise

private theorem noiseSpatialProduct_integrable {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure S} [IsFiniteMeasure μ] {D : Ω → S → ℝ}
    (hD : MemLp (Function.uncurry D) 2 (P.prod μ)) :
    Integrable (fun z : Ω × S × S => D z.1 z.2.1 * D z.1 z.2.2) (P.prod (μ.prod μ)) := by
  let e : (Ω × S) × S ≃ᵐ Ω × S × S := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e ((P.prod μ).prod μ) (P.prod (μ.prod μ)) :=
    measurePreserving_prodAssoc P μ μ
  have hx : MemLp (fun z : Ω × S × S => D z.1 z.2.1) 2 (P.prod (μ.prod μ)) :=
    (hD.comp_fst μ).comp_measurePreserving (he.symm e)
  have hs : MeasurePreserving (fun z : Ω × S × S => (z.1, z.2.2, z.2.1))
      (P.prod (μ.prod μ)) (P.prod (μ.prod μ)) :=
    he.comp (((Measure.measurePreserving_swap (μ := μ) (ν := P)).prod
      (MeasurePreserving.id μ)).comp (((measurePreserving_prodAssoc μ P μ).symm
      MeasurableEquiv.prodAssoc).comp (Measure.measurePreserving_swap.comp (he.symm e))))
  have hy : MemLp (fun z : Ω × S × S => D z.1 z.2.2) 2 (P.prod (μ.prod μ)) :=
    hx.comp_measurePreserving hs
  exact (hx.fun_mul (r := 1) hy).integrable le_rfl

/-- Fubini expresses the second moment of a spatial integral through the covariance integral. -/
theorem integral_sq_noiseSpatialIntegral {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure S} [IsFiniteMeasure μ] {D : Ω → S → ℝ}
    (hD : MemLp (Function.uncurry D) 2 (P.prod μ)) :
    (∫ ω, (∫ x, D ω x ∂μ) ^ 2 ∂P) =
      ∫ z : S × S, (∫ ω, D ω z.1 * D ω z.2 ∂P) ∂μ.prod μ := by
  have hi := noiseSpatialProduct_integrable hD
  have hpart := (hD.integrable one_le_two).prod_right_ae
  calc
    _ = ∫ ω, ∫ z : S × S, D ω z.1 * D ω z.2 ∂μ.prod μ ∂P := by
      apply integral_congr_ae
      filter_upwards [hpart] with ω hω
      rw [integral_prod_mul, pow_two]
    _ = _ := integral_integral_swap hi

/-- A spatial Gaussian increment with a deterministic weight has its variance bounded
by the Schur constant times the squared spatial norm of the weight. -/
theorem integral_sq_noiseSpatialIntegral_le {d : ℕ} (hd : 1 ≤ d)
    {k₀ φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ) {s t : ℝ≥0}
    (hst : s ≤ t) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    [IsFiniteMeasure (volume.restrict A)] {D : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hD : MemLp (Function.uncurry D) 2 (P.prod (volume.restrict A)))
    {a : EuclideanSpace ℝ (Fin d) → ℝ≥0} (ha : Measurable a)
    (ha2 : IntegrableOn (fun x => (a x : ℝ) ^ 2) A)
    {c : ℝ} (hc : 0 ≤ c)
    (hcov : ∀ x ∈ A, ∀ y ∈ A,
      |∫ ω, D ω x * D ω y ∂P| ≤
        c * (kernelK k₀ t x y - kernelK k₀ s x y) * (a x : ℝ) * a y) :
    (∫ ω, (∫ x in A, D ω x) ^ 2 ∂P) ≤
      c * ((t : ℝ) - s) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
        Real.exp (-(d : ℝ) * s) * ∫ x in A, (a x : ℝ) ^ 2 := by
  let μ := volume.restrict A
  let V (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    ∫ ω, D ω z.1 * D ω z.2 ∂P
  let b := A.indicator a
  have hb : Measurable b := ha.indicator hA
  have hb2 : Integrable (fun x => (b x : ℝ) ^ 2) := by
    have H (x) : (b x : ℝ) ^ 2 = A.indicator (fun y => (a y : ℝ) ^ 2) x := by
      by_cases hx : x ∈ A <;> simp [b, hx]
    simpa only [H] using ha2.integrable_indicator hA
  have hbI : (∫ x, (b x : ℝ) ^ 2) = ∫ x in A, (a x : ℝ) ^ 2 := by
    rw [← integral_indicator hA]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    by_cases hx : x ∈ A <;> simp [b, hx]
  have hV : Integrable V (μ.prod μ) := (noiseSpatialProduct_integrable hD).integral_prod_right
  have hVle : (∫ z, V z ∂μ.prod μ) ≤ ∫ z, |V z| ∂μ.prod μ :=
    integral_mono hV hV.abs (fun _ => le_abs_self _)
  rw [integral_sq_noiseSpatialIntegral hD]
  refine hVle.trans ?_
  have ht0 : 0 ≤ (t : ℝ) - s := sub_nonneg.mpr (NNReal.coe_le_coe.2 hst)
  have hvol : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hI0 : 0 ≤ ∫ x in A, (a x : ℝ) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hV.abs (.of_forall fun _ => abs_nonneg _)]
  let K (z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    ENNReal.ofReal (kernelK k₀ t z.1 z.2 - kernelK k₀ s z.1 z.2) *
      ((b z.1 : ℝ≥0∞) * b z.2)
  have hB : ∀ᵐ z ∂μ.prod μ, ENNReal.ofReal (|V z|) ≤ ENNReal.ofReal c * K z := by
    have hm : ∀ᵐ z ∂μ.prod μ, z ∈ A ×ˢ A := by
      rw [show μ.prod μ = (volume.prod volume).restrict (A ×ˢ A) from
        Measure.prod_restrict A A]
      exact ae_restrict_mem (hA.prod hA)
    filter_upwards [hm] with z hz
    obtain ⟨hx, hy⟩ := hz
    refine (ENNReal.ofReal_le_ofReal (hcov z.1 hx z.2 hy)).trans_eq ?_
    have he : c * (kernelK k₀ t z.1 z.2 - kernelK k₀ s z.1 z.2) * (a z.1 : ℝ) * a z.2 =
        c * ((a z.1 : ℝ) * ((a z.2 : ℝ) * (kernelK k₀ t z.1 z.2 - kernelK k₀ s z.1 z.2))) := by
      ring
    rw [he, ENNReal.ofReal_mul hc, ENNReal.ofReal_mul (NNReal.coe_nonneg _),
      ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    simp only [K, b, Set.indicator_of_mem hx, Set.indicator_of_mem hy, ENNReal.ofReal_coe_nnreal]
    ac_rfl
  have hKm : Measurable K := by
    have hcont := continuous_kernelK_zero hk
    have hker (r : ℝ≥0) : Measurable fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        kernelK k₀ r z.1 z.2 := by
      have hh := hcont.comp (continuous_const.prodMk (continuous_fst.sub continuous_snd) :
        Continuous (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => (r, z.1 - z.2)))
      convert hh.measurable using 1
      exact funext fun z => Separable.kernelK_eq_sub_zero r z.1 z.2
    exact ((hker t).sub (hker s)).ennreal_ofReal.mul
      ((measurable_coe_nnreal_ennreal.comp (hb.comp measurable_fst)).mul
        (measurable_coe_nnreal_ennreal.comp (hb.comp measurable_snd)))
  have hbL : (∫⁻ x, (b x : ℝ≥0∞) ^ 2) = ENNReal.ofReal (∫ x in A, (a x : ℝ) ^ 2) := by
    rw [← hbI, ofReal_integral_eq_lintegral_ofReal hb2 (.of_forall fun _ => sq_nonneg _)]
    exact lintegral_congr fun x => by
      rw [ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal c * K z ∂μ.prod μ := lintegral_mono_ae hB
    _ ≤ ∫⁻ z, ENNReal.ofReal c * K z ∂volume.prod volume :=
      lintegral_mono' (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self) le_rfl
    _ ≤ _ := by
      rw [lintegral_const_mul _ hKm]
      refine (mul_le_mul_of_nonneg_left (lintegral_kernelK_increment_mul_le hd hk hst hb) bot_le).trans_eq ?_
      rw [hbL, ENNReal.ofReal_mul (show 0 ≤ c * ((t : ℝ) - s) *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal *
          Real.exp (-(d : ℝ) * s) by positivity),
        ENNReal.ofReal_mul (show 0 ≤ c * ((t : ℝ) - s) *
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal by positivity),
        ENNReal.ofReal_mul (mul_nonneg hc ht0), ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hvol]
      ac_rfl

end MatrixChaos.Noise
