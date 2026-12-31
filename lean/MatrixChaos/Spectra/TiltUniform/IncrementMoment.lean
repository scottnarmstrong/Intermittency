module

public import MatrixChaos.Spectra.TiltUniform.ComplexWeight
public import MatrixChaos.Energy.Sub.SeparatedSum
import MatrixChaos.Spectra.TiltUniform.Parity
import MatrixChaos.Spectra.Tilt.Weight
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! The exponentially decaying complex increment moment on the strict tube (`12-spectra.tex:157`). -/

public section

open MeasureTheory ProbabilityTheory Matrix Set Function
open scoped ENNReal NNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ}
  {hX : IsSepNoise P X σS2 σΩ2 k₀}

private theorem memLp_tilt_complex_of_moments {S : Type*} [MeasurableSpace S]
    {μ : Measure S} [IsFiniteMeasure μ] {w : Ω → S → ℂ}
    (hm : Measurable (uncurry w)) {q C : ℝ} (hq : 0 < q)
    (hC : ∀ x, Integrable (fun ω => ‖w ω x‖ ^ q) P ∧
      (∫ ω, ‖w ω x‖ ^ q ∂P) = C) :
    MemLp (uncurry w) (ENNReal.ofReal q) (P.prod μ) := by
  refine (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (by simp [hq]) ENNReal.ofReal_ne_top).1 ?_
  simp only [ENNReal.toReal_ofReal hq.le]
  have hw : Measurable (fun p => ‖uncurry w p‖ ^ q) := hm.norm.pow_const _
  refine (integrable_prod_iff' hw.aestronglyMeasurable).2 ⟨.of_forall fun x => (hC x).1, ?_⟩
  have he (x : S) : (∫ ω, ‖(‖uncurry w (ω,x)‖ ^ q : ℝ)‖ ∂P) = C := by
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), uncurry_apply_pair]
      using (hC x).2
  simp_rw [he]
  exact integrable_const _

omit [IsProbabilityMeasure P] in
private theorem tiltIncrement_pointwise_bound {u w : Ω → ℂ} {q a : ℝ} (hq : 1 < q)
    {j : ℕ} (hA : a ≤ (q - 1) * d)
    (hm : AEMeasurable u P) (hm' : AEMeasurable w P)
    (hu : Integrable (fun ω => ‖u ω‖ ^ q) P)
    (hw : Integrable (fun ω => ‖w ω‖ ^ q) P)
    (hu' : (∫ ω, ‖u ω‖ ^ q ∂P) = Real.exp (a * ((j : ℝ) + 1)))
    (hw' : (∫ ω, ‖w ω‖ ^ q ∂P) = Real.exp (a * j)) :
    Integrable (fun ω => ‖u ω - w ω‖ ^ q) P ∧
      (∫ ω, ‖u ω - w ω‖ ^ q ∂P) ≤
        (2 : ℝ) ^ (q - 1) * (Real.exp ((q - 1) * d) + 1) * Real.exp (a * j) := by
  let C := (2 : ℝ) ^ (q - 1)
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hdom (ω : Ω) : ‖u ω - w ω‖ ^ q ≤ C * (‖u ω‖ ^ q + ‖w ω‖ ^ q) := by
    refine (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hq0.le).trans ?_
    have h := NNReal.rpow_add_le_mul_rpow_add_rpow (‖u ω‖).toNNReal (‖w ω‖).toNNReal hq.le
    simpa only [C, NNReal.coe_rpow, NNReal.coe_add, NNReal.coe_mul,
      NNReal.coe_ofNat, Real.coe_toNNReal _ (norm_nonneg _)] using NNReal.coe_le_coe.mpr h
  have hd := (hu.add hw).const_mul C
  have hS : AEStronglyMeasurable (fun ω => ‖u ω - w ω‖ ^ q) P :=
    ((hm.sub hm').norm.pow_const q).aestronglyMeasurable
  have hi : Integrable (fun ω => ‖u ω - w ω‖ ^ q) P :=
    hd.mono' hS (.of_forall fun ω => by rw [Real.norm_of_nonneg (by positivity)]; exact hdom ω)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ ω, C * (‖u ω‖ ^ q + ‖w ω‖ ^ q) ∂P := integral_mono hi hd hdom
    _ = C * (Real.exp a + 1) * Real.exp (a * j) := by
      rw [integral_const_mul, integral_add hu hw, hu', hw',
        show a * ((j : ℝ) + 1) = a + a * j by ring, Real.exp_add]
      ring
    _ ≤ _ := by gcongr

/-- With the two discrete band properties supplied, the Brownian marginals and the strict
complex margin imply (C|A| e^{-cj}). The constant depends only on dimension and moment order. -/
theorem lintegral_complexTiltIncrement_le_of_band
    (hd : 2 ≤ d) {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk : SatisfiesK2 k₀ 1 φ)
    {v : ℝ} (hv : 0 < v) {q : ℝ} (hq : 1 < q) (hq' : q ≤ 2) :
    ∃ C > (0 : ℝ), ∀ {L : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Fin d → ℝ},
      (∀ t, Measurable (uncurry (L t))) →
      (∀ x, IsDriftedBrownian (fun t ω => L t ω x) (qrDrift d hd v)
        (Matrix.of fun i j => spectraK d hd v * projSumZero d (Pi.single j 1) i) P) →
      ∀ (ζ : Fin d → ℂ) (_hζ : (fun i => (ζ i).re) ∈ sumZero d) (c : ℝ), 0 < c →
      let k := spectraK d hd v
      let a := (q ^ 2 - q) * (k * (∑ i, (ζ i).re ^ 2) / 2) +
        q * k * (∑ i, (ζ i).im ^ 2) / 2
      a ≤ (q - 1) * d - c →
      ∀ (j : ℕ) {A : Set (EuclideanSpace ℝ (Fin d))}, MeasurableSet A → Bornology.IsBounded A →
      let D := fun ω x => complexTiltWeight k ((j : ℝ) + 1)
          (L (j + 1 : ℕ) ω x - ((j : ℝ) + 1) • qrDrift d hd v) ζ -
        complexTiltWeight k j (L j ω x - (j : ℝ) • qrDrift d hd v) ζ
      let past := augmentedFiltration P X (fun t => Measurable.of_eval (hX.measurable t)) j
      letI : MeasurableSpace Ω := mΩ
      let B (x : EuclideanSpace ℝ (Fin d)) : Ω → Matrix (Fin d) (Fin d) ℝ :=
        sepChaos (Separable.isSepNoise_restart hX j (SatisfiesK2.satisfiesK1 hd hk).1)
          β 1 (Real.exp (j : ℝ) • x)
      (∀ x (m : MeasurableSpace Ω), m ≤ mΩ → past ≤ m → Measurable[m] (B x) →
        Measurable[m] (fun ω => D ω x)) →
      (∀ x (m : MeasurableSpace Ω), m ≤ mΩ → past ≤ m →
        Indep (MeasurableSpace.comap (B x) inferInstance) m P →
        P[(fun ω => (D ω x).re) | m] =ᵐ[P] 0 ∧ P[(fun ω => (D ω x).im) | m] =ᵐ[P] 0) →
      (∀ᵐ ω ∂P, IntegrableOn (D ω) A) ∧
        (∫⁻ ω, ‖∫ x in A, D ω x‖ₑ ^ q ∂P) ≤
          ENNReal.ofReal C * volume A * ENNReal.ofReal (Real.exp (-c * j)) := by
  let K := (2 : ℝ) ^ (q - 1) * (Real.exp ((q - 1) * d) + 1)
  let N := (2 : ℝ) ^ q * (((2 : ℝ) ^ d) ^ (q - 1) * 2)
  refine ⟨N * K, by positivity, ?_⟩
  intro L hLm hL ζ hζ c hc k a ha j A hA hAb D past B hmeas hcenter
  let _ : MeasurableSpace Ω := mΩ
  let : IsFiniteMeasure (volume.restrict A) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hAb.measure_lt_top (μ := volume)⟩
  let w (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :=
    complexTiltWeight k t (L t ω x - (t : ℝ) • qrDrift d hd v) ζ
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hwm (t : ℝ≥0) : Measurable (uncurry (w t)) := by
    unfold w complexTiltWeight
    have h (i : Fin d) : Measurable fun p : Ω × EuclideanSpace ℝ (Fin d) =>
        L t p.1 p.2 i := (hLm t).eval
    fun_prop
  have hwJ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) : Integrable (fun ω => ‖w t ω x‖ ^ q) P ∧
      (∫ ω, ‖w t ω x‖ ^ q ∂P) = Real.exp (a * t) := by
    have H := integral_norm_rpow_complexTiltWeight hv (hL x) ζ hζ t q
    simpa only [w, k, a, tiltRate_eq hv hd _ hζ, dotProduct, pow_two] using H
  have hD' : D = fun ω x => w (j + 1 : ℕ) ω x - w j ω x := by
    funext ω x
    simp only [D, w, NNReal.coe_natCast, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  rw [hD'] at hmeas hcenter ⊢
  have hwx (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)) :
      AEMeasurable (fun ω => w t ω x) P :=
    ((hwm t).comp (measurable_id.prodMk measurable_const)).aemeasurable
  let M := K * Real.exp (a * j)
  have hMm (x : EuclideanSpace ℝ (Fin d)) :
      Integrable (fun ω => ‖w (j + 1 : ℕ) ω x - w j ω x‖ ^ q) P ∧
        (∫ ω, ‖w (j + 1 : ℕ) ω x - w j ω x‖ ^ q ∂P) ≤ M :=
    tiltIncrement_pointwise_bound hq (by linarith only [ha, hc]) (hwx _ x) (hwx _ x)
      (hwJ _ x).1 (hwJ _ x).1
      (by simpa only [NNReal.coe_natCast, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one] using (hwJ (j + 1 : ℕ) x).2)
      (hwJ j x).2
  have hLp (t : ℝ≥0) := memLp_tilt_complex_of_moments (μ := volume.restrict A) (hwm t) hq0 (hwJ t)
  have H := integral_norm_rpow_tiltIncrement_of_band (hX := hX) (β := β) hd hk j hA hAb
    (D := fun ω x => w (j + 1 : ℕ) ω x - w j ω x) ((hwm (j + 1 : ℕ)).sub (hwm j)) hq hq' ((hLp (j + 1 : ℕ)).sub (hLp j))
    (M := M) (fun x _ => hMm x) hmeas hcenter
  refine ⟨H.1, ?_⟩
  simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le]
  rw [← ofReal_integral_eq_lintegral_ofReal H.2.1
    (.of_forall fun _ => Real.rpow_nonneg (norm_nonneg _) _)]
  refine (ENNReal.ofReal_le_ofReal H.2.2).trans ?_
  have hpow : (Real.exp (-(j : ℝ)) ^ d) ^ (q - 1) =
      Real.exp (-(j : ℝ) * d * (q - 1)) := by
    rw [← Real.rpow_natCast, ← Real.exp_mul, ← Real.exp_mul]
  have he : Real.exp (-(j : ℝ) * d * (q - 1)) * Real.exp (a * j) ≤ Real.exp (-c * j) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith only [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) j)]
  calc
    _ = ENNReal.ofReal (N * K * (volume A).toReal *
        (Real.exp (-(j : ℝ) * d * (q - 1)) * Real.exp (a * j))) := by
      rw [hpow]
      dsimp only [N, M]
      congr 1
      ring
    _ ≤ ENNReal.ofReal (N * K * (volume A).toReal * Real.exp (-c * j)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left he (by positivity))
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_toReal hAb.measure_lt_top.ne]

end MatrixChaos.Spectra
