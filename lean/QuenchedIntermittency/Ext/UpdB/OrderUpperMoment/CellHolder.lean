module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Hölder's inequality for the upper bound of one cell

The Hölder step (e.ord5.holder) of Step 5f, Section 11 (`sections/12-order.tex:228–234`): the
exponents are `1 + η` for the product of the independent active factors, and `2(1 + η)/η` for the
cell factor and for the exponential of the rates.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace QuenchedIntermittency.OrderMoment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private theorem lintegral_three_le {f g h : Ω → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + (b + b) = 1) :
    ∫⁻ ω, f ω ^ a * (g ω ^ b * h ω ^ b) ∂μ ≤
      (∫⁻ ω, f ω ∂μ) ^ a * ((∫⁻ ω, g ω ∂μ) ^ b * (∫⁻ ω, h ω ∂μ) ^ b) := by
  rcases hb.eq_or_lt with rfl | hb'
  · simp only [ENNReal.rpow_zero, mul_one]
    obtain rfl : a = 1 := by linarith only [hab]
    simp only [ENNReal.rpow_one, le_refl]
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have e (x y : ℝ≥0∞) : x ^ b * y ^ b = (x ^ (1 / 2 : ℝ) * y ^ (1 / 2 : ℝ)) ^ (b + b) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (add_nonneg hb hb), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show 1 / 2 * (b + b) = b by ring]
  simp only [e]
  refine (ENNReal.lintegral_mul_norm_pow_le hf.aemeasurable
    ((hg.pow_const _).mul (hh.pow_const _)).aemeasurable ha (add_nonneg hb hb) hab).trans ?_
  gcongr
  exact ENNReal.lintegral_mul_norm_pow_le hg.aemeasurable hh.aemeasurable h2 h2 (by norm_num)

/-- **The Hölder step** (e.ord5.holder): if `v ≤ D Z ∏_j F_j e^X` with independent `F_j`, then the
`p`-th moment of `v` is at most the product of the inflated moments of the `F_j` and of the moments
of `Z` and `e^X` at the order `2(1 + η)p/η`. -/
theorem lintegral_rpow_le_of_le_mul_prod {S : ℕ} {F : ℕ → Ω → ℝ} {v Z X : Ω → ℝ}
    (hF : ∀ j, Measurable (F j)) (hF₀ : ∀ j ω, 0 ≤ F j ω) (hind : iIndepFun F μ)
    (hZ : Measurable Z) (hZ₀ : ∀ ω, 0 ≤ Z ω) (hX : Measurable X) (hv₀ : ∀ ω, 0 ≤ v ω)
    {D : ℝ} (hD : 0 ≤ D)
    (hv : ∀ᵐ ω ∂μ, v ω ≤ D * Z ω * (∏ j ∈ Finset.Icc 1 S, F j ω) * Real.exp (X ω))
    {η p N C B : ℝ} (hη : 0 < η) (hp : 0 < p) (hN : 0 ≤ N) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hFm : ∀ j, (∫⁻ ω, ENNReal.ofReal (F j ω ^ ((1 + η) * p)) ∂μ) ^ (1 / (1 + η)) ≤
      ENNReal.ofReal N)
    (hZm : ∫⁻ ω, ENNReal.ofReal (Z ω ^ (2 * ((1 + η) * p / η))) ∂μ ≤
      ENNReal.ofReal (C ^ (2 * ((1 + η) * p / η))))
    (hXm : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * ((1 + η) * p / η) * X ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp B)) :
    ∫⁻ ω, ENNReal.ofReal (v ω ^ p) ∂μ ≤
      ENNReal.ofReal ((D * C) ^ p * N ^ S * Real.exp B) := by
  have hη1 : 0 < 1 + η := by linarith only [hη]
  let a : ℝ := 1 / (1 + η)
  let b : ℝ := η / (2 * (1 + η))
  let Q : ℝ := 2 * ((1 + η) * p / η)
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hab : a + (b + b) = 1 := by simp only [a, b]; field_simp; ring
  have hb1 : b ≤ 1 := by linarith only [ha, hb, hab]
  have hQb : Q * b = p := by simp only [Q, b]; field_simp
  have hpa : (1 + η) * p * a = p := by simp only [a]; field_simp
  let f (ω : Ω) : ℝ≥0∞ := ∏ j ∈ Finset.Icc 1 S, ENNReal.ofReal (F j ω ^ ((1 + η) * p))
  have hpow (j : ℕ) : Measurable fun ω ↦ ENNReal.ofReal (F j ω ^ ((1 + η) * p)) :=
    ((hF j).pow_const _).ennreal_ofReal
  have hf : Measurable f := Finset.measurable_fun_prod _ fun j _ ↦ hpow j
  have hfi : (∫⁻ ω, f ω ∂μ) ^ a ≤ ENNReal.ofReal N ^ S := by
    have h₁ : iIndepFun (fun j ω ↦ ENNReal.ofReal (F j ω ^ ((1 + η) * p))) μ :=
      hind.comp (fun _ x ↦ ENNReal.ofReal (x ^ ((1 + η) * p)))
        fun _ ↦ (measurable_id.pow_const _).ennreal_ofReal
    have h₂ : ∫⁻ ω, f ω ∂μ =
        ∏ j ∈ Finset.Icc 1 S, ∫⁻ ω, ENNReal.ofReal (F j ω ^ ((1 + η) * p)) ∂μ :=
      lintegral_prod_eq_prod_lintegral_of_indepFun _ _ h₁ hpow
    rw [h₂, ← ENNReal.prod_rpow_of_nonneg ha]
    refine (Finset.prod_le_prod fun j _ ↦ hFm j).trans_eq ?_
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]
  calc ∫⁻ ω, ENNReal.ofReal (v ω ^ p) ∂μ
      ≤ ∫⁻ ω, ENNReal.ofReal (D ^ p) * (f ω ^ a * (ENNReal.ofReal (Z ω ^ Q) ^ b *
          ENNReal.ofReal (Real.exp (Q * X ω)) ^ b)) ∂μ := by
        refine lintegral_mono_ae (hv.mono fun ω hω ↦ ?_)
        have hP : 0 ≤ ∏ j ∈ Finset.Icc 1 S, F j ω := Finset.prod_nonneg fun j _ ↦ hF₀ j ω
        have h₁ : f ω ^ a = ENNReal.ofReal ((∏ j ∈ Finset.Icc 1 S, F j ω) ^ p) := by
          simp only [f]
          rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Real.rpow_nonneg (hF₀ j ω) _,
            Real.finsetProd_rpow _ _ fun j _ ↦ hF₀ j ω,
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hP _) ha, ← Real.rpow_mul hP, hpa]
        rw [h₁, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hZ₀ ω) _) hb,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb, ← Real.rpow_mul (hZ₀ ω), hQb,
          ← Real.exp_mul, show Q * X ω * b = X ω * p by rw [← hQb]; ring, Real.exp_mul,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (hZ₀ ω) _),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hP _), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (hv₀ ω) hω hp.le).trans_eq ?_)
        rw [Real.mul_rpow (mul_nonneg (mul_nonneg hD (hZ₀ ω)) hP) (Real.exp_pos _).le,
          Real.mul_rpow (mul_nonneg hD (hZ₀ ω)) hP, Real.mul_rpow hD (hZ₀ ω)]
        ring
    _ = ENNReal.ofReal (D ^ p) * ∫⁻ ω, f ω ^ a * (ENNReal.ofReal (Z ω ^ Q) ^ b *
          ENNReal.ofReal (Real.exp (Q * X ω)) ^ b) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (D ^ p) * (ENNReal.ofReal N ^ S *
          (ENNReal.ofReal (C ^ Q) ^ b * ENNReal.ofReal (Real.exp B) ^ b)) := by
        refine mul_le_mul_right ((lintegral_three_le hf (hZ.pow_const _).ennreal_ofReal
          (hX.const_mul _).exp.ennreal_ofReal ha hb hab).trans ?_) _
        exact mul_le_mul' hfi (mul_le_mul' (ENNReal.rpow_le_rpow hZm hb)
          (ENNReal.rpow_le_rpow hXm hb))
    _ ≤ _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC _) hb, ← Real.rpow_mul hC, hQb,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hb, ← Real.exp_mul,
          ← ENNReal.ofReal_pow hN, ← ENNReal.ofReal_mul (Real.rpow_nonneg hC _),
          ← ENNReal.ofReal_mul (pow_nonneg hN _), ← ENNReal.ofReal_mul (Real.rpow_nonneg hD _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h₁ : Real.exp (B * b) ≤ Real.exp B :=
          Real.exp_le_exp.2 (mul_le_of_le_one_right hB hb1)
        have h₂ : 0 ≤ (D * C) ^ p * N ^ S := by positivity
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁ h₂)
        rw [Real.mul_rpow hD hC]
        ring

end QuenchedIntermittency.OrderMoment
