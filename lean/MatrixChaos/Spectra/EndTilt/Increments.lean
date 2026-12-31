module

public import MatrixChaos.Spectra.EndTilt.Weight
import MatrixChaos.Frozen.SatisfiesK2_apply_zero
import MatrixChaos.Frozen.SatisfiesK2_satisfiesK1
import MatrixChaos.Spectra.Brownian.Lengths
import MatrixChaos.Spectra.Tilt.Centering
import MatrixChaos.Spectra.Tilt.Weight
import MatrixChaos.Spectra.TiltUniform.Parity
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Prod

/-! # The increments of a varying tilt (`12-spectra.tex:173`)

The proof of Lemma 12.5(i) for the weight of a varying tilt, with an explicit constant: the order
`q` may then depend on the band. -/

public section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped NNReal ENNReal

namespace MatrixChaos.Spectra

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {σS2 σΩ2 β : ℝ} {k₀ : EuclideanSpace ℝ (Fin d) → ℝ} {hX : IsSepNoise P X σS2 σΩ2 k₀}
  {E' : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {Ξ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}

private theorem abs_sub_rpow_le {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 1 ≤ q) (hq2 : q ≤ 2) :
    |a - b| ^ q ≤ 2 * (a ^ q + b ^ q) := by
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow a.toNNReal b.toNNReal hq
  have h' : (a + b) ^ q ≤ (2 : ℝ) ^ (q - 1) * (a ^ q + b ^ q) := by
    simpa only [NNReal.coe_rpow, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat,
      Real.coe_toNNReal _ ha, Real.coe_toNNReal _ hb] using NNReal.coe_le_coe.mpr h
  have h2 : (2 : ℝ) ^ (q - 1) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le one_le_two (show q - 1 ≤ 1 by linarith)
  refine (Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)).trans (h'.trans ?_)
  · exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  · gcongr

/-- **The increment bound for a varying tilt** (`12-spectra.tex:173`, as in Lemma 12.5(i)). -/
theorem eLpNorm_rootWeight_increment_le (hd : 2 ≤ d) (hS : 0 < σS2) (hΩ : 0 ≤ σΩ2)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hk₀ : SatisfiesK2 k₀ 1 φ) (hβ : β ≠ 0)
    (hv : energyExponent d σS2 β < 2 * d) (hE' : IsSmoothContVersion hX β E')
    (hΞm : Measurable Ξ) (hΞ : ∀ x, Ξ x ∈ Matrix.orthogonalGroup (Fin d) ℝ) {θ : ℕ → Fin d → ℝ}
    (hθ : ∀ i, θ i ∈ sumZero d) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A)
    (hAb : Bornology.IsBounded A) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (hf1 : ∀ x, |f x| ≤ 1) (j : ℕ) {q : ℝ} (hq : 1 < q) (hq2 : q ≤ 2) :
    eLpNorm (fun ω => ∫ x in A, f x * (rootWeight hd hE' hΞ θ (j + 1) ω x -
        rootWeight hd hE' hΞ θ j ω x)) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal ((2 ^ (d + 3) * (volume A).toReal * Real.exp (-((q - 1) * (d * j -
        q * tiltCost d hd (energyExponent d σS2 β) θ (j + 1))))) ^ (1 / q)) := by
  have hv0 : 0 < energyExponent d σS2 β := by unfold energyExponent tensorB; positivity
  have hk1 := hk₀.satisfiesK1 hd
  have hk0 := hk₀.apply_zero hd
  have hq0 : 0 < q := by linarith
  let v := energyExponent d σS2 β
  let w (n : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := rootWeight hd hE' hΞ θ n ω x
  let S := tiltCost d hd v θ (j + 1)
  let : IsFiniteMeasure (volume.restrict A) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hAb.measure_lt_top (μ := volume)⟩
  let D (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) := f x * (w (j + 1) ω x - w j ω x)
  have hw (n : ℕ) := measurable_rootWeight hk0 hd hE' hΞm hΞ θ n
  have hw0 (n : ℕ) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) : 0 < w n ω x :=
    variableTilt_pos hd v θ _ n
  have hDm : Measurable (Function.uncurry D) :=
    (hf.comp measurable_snd).mul ((hw (j + 1)).sub (hw j))
  have hLp (n : ℕ) : MemLp (Function.uncurry (w n)) (ENNReal.ofReal q)
      (P.prod (volume.restrict A)) :=
    memLp_rootWeight hd hS hΩ hk₀ hβ hv hE' hΞm hΞ hθ n hq0
  have hD : MemLp (Function.uncurry D) (ENNReal.ofReal q) (P.prod (volume.restrict A)) := by
    refine ((hLp (j + 1)).sub (hLp j)).mono hDm.aestronglyMeasurable (.of_forall fun p => ?_)
    change ‖f p.2 * _‖ ≤ ‖_‖
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hf1 _)
  -- the moments at a point
  have hmom (n : ℕ) (x : EuclideanSpace ℝ (Fin d)) : Integrable (fun ω => w n ω x ^ q) P ∧
      ∫ ω, w n ω x ^ q ∂P = Real.exp ((q ^ 2 - q) * tiltCost d hd v θ n) := by
    have h := lintegral_rootWeight_rpow hd hS hΩ hk₀ hβ hv hE' hΞ hθ x n q
    have hm : Measurable fun ω => w n ω x ^ q :=
      ((hw n).comp (measurable_id.prodMk measurable_const)).pow_const q
    have h0 : ∀ ω, 0 ≤ w n ω x ^ q := fun ω => Real.rpow_nonneg (hw0 n ω x).le _
    refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall h0)).2
      (h.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h0) hm.aestronglyMeasurable, h,
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hM (x : EuclideanSpace ℝ (Fin d)) (_ : x ∈ A) :
      ∫ ω, |D ω x| ^ q ∂P ≤ 4 * Real.exp ((q ^ 2 - q) * S) := by
    have hle : tiltCost d hd v θ j ≤ S := tiltCost_mono hd hv0 θ j.le_succ
    have hqq : 0 ≤ q ^ 2 - q := by nlinarith
    calc ∫ ω, |D ω x| ^ q ∂P ≤ ∫ ω, 2 * (w (j + 1) ω x ^ q + w j ω x ^ q) ∂P := by
          refine integral_mono_of_nonneg (.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
            (((hmom _ x).1.add (hmom _ x).1).const_mul _) (.of_forall fun ω => ?_)
          refine le_trans (Real.rpow_le_rpow (abs_nonneg _) ?_ hq0.le)
            (abs_sub_rpow_le (hw0 _ ω x).le (hw0 _ ω x).le hq.le hq2)
          rw [abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (hf1 x)
      _ = 2 * (Real.exp ((q ^ 2 - q) * S) + Real.exp ((q ^ 2 - q) * tiltCost d hd v θ j)) := by
          rw [integral_const_mul, integral_add (hmom _ x).1 (hmom _ x).1, (hmom _ x).2,
            (hmom _ x).2]
      _ ≤ _ := by
          have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hqq)
          linarith
  let W (t : ℝ≥0) (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :=
    tiltWeight σS2 σΩ2 β E' hd hv0 (θ j) (hθ j) Ξ hΞm hΞ t ω x
      (detOneFlow_mul_frame_det_ne_zero hE' hΞ t ω x)
  have hDW (ω : Ω) (x : EuclideanSpace ℝ (Fin d)) :
      D ω x = f x * (w j ω x * (W j ω x)⁻¹) * (W (j + 1 : ℕ) ω x - W j ω x) := by
    simp only [D, w, W, rootWeight_succ_sub hd hE' hv0 hΞm hΞ hθ, mul_assoc]
  have hH (x : EuclideanSpace ℝ (Fin d)) :
      Measurable[bandPast hX j] fun ω => f x * (w j ω x * (W j ω x)⁻¹) := by
    have hL := measurable_bandLengths hk0 hE' hΞ x
    have h₁ := measurable_variableTilt (hd := hd) (v := v) (θ := θ) hL j
    have h₂ : Measurable[bandPast hX j] fun ω => W j ω x := by
      have h := hL j
      let _ : MeasurableSpace Ω := bandPast hX j
      refine Real.measurable_exp.comp (Measurable.sub_const ?_ _)
      exact Finset.measurable_fun_sum _ fun a _ =>
        (((measurable_pi_apply a).comp h).sub_const _).const_mul _
    let _ : MeasurableSpace Ω := bandPast hX j
    exact (h₁.mul h₂.inv).const_mul _
  obtain ⟨hi, hb⟩ := tiltParity_real_bound (hX := hX) (β := β) hd hk₀ j hA hAb hDm hq hq2 hD hM
    (fun x m hm hpast hB => by
      let _ : MeasurableSpace Ω := mΩ
      have h := measurable_tiltWeight_sub_of_band (hd := hd) (hv0 := hv0) (hθ := hθ j)
        (hΞm := hΞm) (hΞ := hΞ) hE' hk1 hk0 x j hm hpast hB
      simp only [hDW]
      exact ((hH x).mono hpast le_rfl).mul h)
    (fun x m hm hpast hB => by
      let _ : MeasurableSpace Ω := mΩ
      have h := condExp_tiltWeight_sub_eq_zero (hv0 := hv0) (hθ := hθ j) (hΞm := hΞm) (hΞ := hΞ)
        hE' hk1 hk0 x j (fun y O hO => (qrLog_brownian hd hS hΩ hk₀ hX hβ hv hE' y hO).1)
          hm hpast hB
      have hw1 (n : ℕ) : Integrable (fun ω => w n ω x) P := by
        have h := lintegral_rootWeight hd hS hΩ hk₀ hβ hv hE' hΞ hθ x n
        exact ⟨((hw n).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (.of_forall fun ω => (hw0 n ω x).le)).2
            (h.trans_lt ENNReal.one_lt_top)⟩
      have hW1 (t : ℝ≥0) : Integrable (fun ω => W t ω x) P := by
        simpa only [W, tiltWeight, Real.rpow_one] using (integral_rpow_tilt_exponential hv0
          (hθ := hθ j) (qrLog_brownian hd hS hΩ hk₀ hX hβ hv hE' x (hΞ x)).1 t 1).1
      have hDi : Integrable (fun ω => D ω x) P := ((hw1 _).sub (hw1 _)).const_mul _
      have he : (fun ω => D ω x) = fun ω =>
          f x * (w j ω x * (W j ω x)⁻¹) * (W (j + 1 : ℕ) ω x - W j ω x) := funext fun ω => hDW ω x
      rw [he] at hDi ⊢
      refine (condExp_mul_of_stronglyMeasurable_left
        ((hH x).mono hpast le_rfl).stronglyMeasurable hDi ((hW1 _).sub (hW1 _))).trans ?_
      filter_upwards [h] with ω hω
      change _ * _ = (0 : ℝ)
      rw [show (P[fun ω => W (j + 1 : ℕ) ω x - W j ω x | m]) ω = 0 from hω, mul_zero])
  have hYm : AEStronglyMeasurable (fun ω => ∫ x in A, D ω x) P :=
    hDm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hq0) ENNReal.ofReal_ne_top hYm,
    ENNReal.toReal_ofReal hq0.le]
  have he : ∫⁻ ω, ‖∫ x in A, D ω x‖ₑ ^ q ∂P = ENNReal.ofReal (∫ ω, |∫ x in A, D ω x| ^ q ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun _ =>
      Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr fun ω => ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, Real.norm_eq_abs]
  rw [he, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ =>
    Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun _ =>
    Real.rpow_nonneg (abs_nonneg _) _) (hb.trans ?_) (by positivity))
  have h2 : ((2 : ℝ) ^ d) ^ (q - 1) ≤ 2 ^ d := by
    simpa using Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two : (1 : ℝ) ≤ 2 ^ d)
      (show q - 1 ≤ 1 by linarith)
  have hr : (Real.exp (-(j : ℝ)) ^ d) ^ (q - 1) = Real.exp (-((q - 1) * (d * j))) := by
    rw [← Real.rpow_natCast, ← Real.exp_mul, ← Real.exp_mul]
    congr 1
    ring
  rw [hr, show -((q - 1) * (d * j - q * tiltCost d hd (energyExponent d σS2 β) θ (j + 1))) =
    -((q - 1) * (d * j)) + (q ^ 2 - q) * S by simp only [S, v]; ring, Real.exp_add]
  calc _ ≤ 2 ^ d * (2 * (Real.exp (-((q - 1) * (d * j))) * ((volume A).toReal *
        (4 * Real.exp ((q ^ 2 - q) * S))))) := by gcongr
    _ = _ := by ring

end MatrixChaos.Spectra
