module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalLExpectation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Probability.Independence.Basic
import AnomalousScaling.Common.Range.Arithmetic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp

/-!
# Scalar tree weights

The weights of AZ, Section 8, and the four bounds of Lemma (Weights,
`l.wt.weights`). The inputs to the moment bounds are the exponential-square
estimate, contraction and independence in the shell-sums lemma.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AnomalousScaling.Weighted

/-- The coefficient of the exceptional branch of the weight, before raising it to `p`. -/
@[expose] def phiCoefficient (Csl Cχ Ch : ℝ) : ℝ := 4 * (1 + Csl * Cχ + 2 * Ch)

/-- The exponential weight `Ψ` from AZ, Section 8. -/
@[expose] noncomputable def psiWeight (csg θ₁ x : ℝ) : ℝ :=
  Real.exp ((csg / 128) * max (x ^ 2 - θ₁ ^ 2) 0)

/-- The weight `Φ` from AZ, Section 8. -/
@[expose] noncomputable def phiWeight (csg θ₁ CΦ p x : ℝ) : ℝ :=
  psiWeight csg θ₁ x + if θ₁ < x then CΦ ^ p else 0

/-- The conditional weight bound `Φ̄` from AZ, Section 8. -/
@[expose] noncomputable def phiBarWeight (csg θ₀ θ₁ CΦ p x : ℝ) : ℝ :=
  if x ≤ θ₀ then 3 else 4 * CΦ ^ p * (psiWeight csg θ₁ x) ^ (1 / 2 : ℝ)

private theorem one_le_psiWeight {csg : ℝ} (hcsg : 0 ≤ csg) (θ₁ x : ℝ) :
    1 ≤ psiWeight csg θ₁ x :=
  Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (le_max_right _ _))

private theorem psiWeight_le_phiWeight {csg θ₁ CΦ p x : ℝ} (hC : 0 ≤ CΦ) :
    psiWeight csg θ₁ x ≤ phiWeight csg θ₁ CΦ p x := by
  unfold phiWeight
  exact le_add_of_nonneg_right (by split_ifs <;> positivity)

private theorem psiWeight_half (csg θ₁ x : ℝ) :
    psiWeight csg θ₁ x ^ (1 / 2 : ℝ) =
      Real.exp ((csg / 128) * max (x ^ 2 - θ₁ ^ 2) 0 / 2) := by
  rw [psiWeight, ← Real.exp_mul]
  congr 1
  ring

private theorem threshold_le {θ₀ θ₁ qh : ℝ} (hq : 0 < qh) (hqSmall : qh ≤ 1 / 4)
    (hθ₁ : 0 < θ₁) (hθ₀ : θ₀ = θ₁ / (2 * qh)) : 2 * θ₁ ≤ θ₀ := by
  rw [hθ₀, le_div_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hqSmall hθ₁.le]

/-- Lemma `l.wt.weights`(c), using the threshold bound in its proof. -/
theorem phiBarWeight_le {csg θ₀ θ₁ CΦ p qh : ℝ}
    (hcsg : 0 ≤ csg) (hθ₁ : 0 < θ₁) (hC : 1 ≤ CΦ)
    (hq : 0 < qh) (hqSmall : qh ≤ 1 / 4) (hθ₀ : θ₀ = θ₁ / (2 * qh))
    (hLarge : 4 * CΦ ^ (3 * p) ≤ Real.exp ((csg / 128) * θ₁ ^ 2 / 2))
    {x : ℝ} (hx : θ₀ < x) :
    phiBarWeight csg θ₀ θ₁ CΦ p x ≤ CΦ ^ (-2 * p) * psiWeight csg θ₁ x := by
  have hx' := (threshold_le hq hqSmall hθ₁ hθ₀).trans hx.le
  have hx2 := (sq_le_sq₀ (by positivity) (by linarith only [hx', hθ₁])).mpr hx'
  have hψ : 4 * CΦ ^ (3 * p) ≤ psiWeight csg θ₁ x ^ (1 / 2 : ℝ) := by
    rw [psiWeight_half]
    apply hLarge.trans (Real.exp_le_exp.mpr ?_)
    have hdiff : θ₁ ^ 2 ≤ max (x ^ 2 - θ₁ ^ 2) 0 :=
      (by nlinarith only [hx2, sq_nonneg θ₁] : θ₁ ^ 2 ≤ x ^ 2 - θ₁ ^ 2).trans
        (le_max_left _ _)
    gcongr
  have hCpos := zero_lt_one.trans_le hC
  have hCancel : CΦ ^ (-2 * p) * CΦ ^ (3 * p) = CΦ ^ p := by
    rw [← Real.rpow_add hCpos]
    congr 1
    ring
  have hSq : (psiWeight csg θ₁ x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = psiWeight csg θ₁ x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by unfold psiWeight; positivity)]
    norm_num
  rw [phiBarWeight, ite_eq_right (not_le.mpr hx)]
  calc
    _ = CΦ ^ (-2 * p) * ((4 * CΦ ^ (3 * p)) * psiWeight csg θ₁ x ^ (1 / 2 : ℝ)) := by rw [← hCancel]; ring
    _ ≤ CΦ ^ (-2 * p) * ((psiWeight csg θ₁ x ^ (1 / 2 : ℝ)) ^ (2 : ℕ)) := by
      rw [pow_two]
      gcongr
      exact zero_le_one.trans (Real.one_le_rpow (one_le_psiWeight hcsg θ₁ x) (by norm_num))
    _ = _ := by rw [hSq]

/-- Lemma `l.wt.weights`(d), using the threshold bound in its proof. -/
theorem polynomial_le_phiWeight {csg θ₁ CΦ Cbw p : ℝ}
    (hcsg : 0 ≤ csg) (hθ₁ : 0 < θ₁) (hC : 1 ≤ CΦ) (hCbw : 1 ≤ Cbw)
    (hp : 0 ≤ p) (hLarge : Cbw * p ≤ (3 / 2) * (csg / 128) * θ₁ ^ 2)
    {x : ℝ} (hx : 0 ≤ x) :
    (1 + x / θ₁) ^ (Cbw * p) ≤ 3 ^ (Cbw * p) * phiWeight csg θ₁ CΦ p x := by
  have he : 0 ≤ Cbw * p := mul_nonneg (zero_le_one.trans hCbw) hp
  have hxRatio : 0 ≤ x / θ₁ := div_nonneg hx hθ₁.le
  have hφ := psiWeight_le_phiWeight (csg := csg) (θ₁ := θ₁) (x := x)
    (p := p) (zero_le_one.trans hC)
  by_cases hxSmall : x ≤ 2 * θ₁
  · have hbase : 1 + x / θ₁ ≤ 3 := by
      linarith only [(div_le_iff₀ hθ₁).mpr hxSmall]
    exact (Real.rpow_le_rpow (by positivity) hbase he).trans
      (le_mul_of_one_le_right (by positivity) ((one_le_psiWeight hcsg θ₁ x).trans hφ))
  · have hxLarge := (not_le.mp hxSmall).le
    have hratio : x / θ₁ ≤ x ^ 2 / (2 * θ₁ ^ 2) := by
      apply (le_div_iff₀ (by positivity)).mpr
      rw [show x / θ₁ * (2 * θ₁ ^ 2) = 2 * θ₁ * x by field_simp]
      nlinarith only [mul_le_mul_of_nonneg_right hxLarge hx]
    have hsq := (sq_le_sq₀ (by positivity) hx).mpr hxLarge
    have hdom : Cbw * p * Real.log (1 + x / θ₁) ≤ (csg / 128) * max (x ^ 2 - θ₁ ^ 2) 0 := by
      calc
        _ ≤ Cbw * p * (x / θ₁) := by
          apply mul_le_mul_of_nonneg_left _ he
          linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + x / θ₁ by positivity)]
        _ ≤ ((3 / 2) * (csg / 128) * θ₁ ^ 2) * (x ^ 2 / (2 * θ₁ ^ 2)) := by
          gcongr
        _ = (csg / 128) * (3 / 4 * x ^ 2) := by field_simp; ring
        _ ≤ _ := by
          gcongr
          exact (by nlinarith only [hsq] : 3 / 4 * x ^ 2 ≤ x ^ 2 - θ₁ ^ 2).trans
            (le_max_left _ _)
    have hψ : (1 + x / θ₁) ^ (Cbw * p) ≤ psiWeight csg θ₁ x := by
      rw [Real.rpow_def_of_pos (by positivity), psiWeight, mul_comm (Real.log _)]
      exact Real.exp_le_exp.mpr hdom
    exact hψ.trans (hφ.trans (le_mul_of_one_le_left
      (zero_le_one.trans ((one_le_psiWeight hcsg θ₁ x).trans hφ))
      (Real.one_le_rpow (by norm_num) he)))

theorem phiWeight_nonneg {csg θ₁ CΦ p x : ℝ} (hC : 0 ≤ CΦ) :
    0 ≤ phiWeight csg θ₁ CΦ p x :=
  (Real.exp_nonneg _).trans (psiWeight_le_phiWeight hC)

theorem measurable_phiWeight (csg θ₁ CΦ p : ℝ) :
    Measurable (phiWeight csg θ₁ CΦ p) := by
  apply Measurable.add (by unfold psiWeight; fun_prop)
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const

theorem measurable_phiBarWeight (csg θ₀ θ₁ CΦ p : ℝ) :
    Measurable (phiBarWeight csg θ₀ θ₁ CΦ p) := by
  unfold phiBarWeight
  apply Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
  simp only [psiWeight_half]
  fun_prop

private theorem phiWeight_le_exp_of_le_add_half {csg θ₁ CΦ p y z : ℝ}
    (hcsg : 0 ≤ csg) (hθ₁ : 0 ≤ θ₁) (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hyz : y ≤ z + θ₁ / 2)
    (hRare : CΦ ^ p * 2 * Real.exp (-(csg * θ₁ ^ 2 / 32)) ≤ 1) :
    phiWeight csg θ₁ CΦ p y ≤ 2 * Real.exp (csg * z ^ 2 / 8) := by
  unfold phiWeight
  rw [two_mul]
  have hψ : psiWeight csg θ₁ y ≤ Real.exp (csg * z ^ 2 / 8) := by
    unfold psiWeight
    apply Real.exp_le_exp.mpr
    have hsq : y ^ 2 ≤ (z + θ₁ / 2) ^ 2 := (sq_le_sq₀ hy (by positivity)).mpr hyz
    have hmax : max (y ^ 2 - θ₁ ^ 2) 0 ≤ 4 * z ^ 2 := by
      exact max_le (by nlinarith only [hsq, sq_nonneg (z - θ₁ / 2)]) (by positivity)
    have hm := mul_le_mul_of_nonneg_left hmax (div_nonneg hcsg (by norm_num : (0 : ℝ) ≤ 128))
    nlinarith only [hm, mul_nonneg hcsg (sq_nonneg z)]
  apply add_le_add hψ
  split_ifs with h
  · have hzt : θ₁ / 2 ≤ z := by linarith only [h, hyz]
    have hsq := (sq_le_sq₀ (by positivity) hz).mpr hzt
    have hC : CΦ ^ p ≤ Real.exp (csg * θ₁ ^ 2 / 32) := by
      have hh := (le_div_iff₀ (Real.exp_pos _)).mpr hRare
      rw [one_div, ← Real.exp_neg, neg_neg] at hh
      linarith only [hh, Real.exp_nonneg (csg * θ₁ ^ 2 / 32)]
    apply hC.trans (Real.exp_le_exp.mpr ?_)
    nlinarith only [mul_le_mul_of_nonneg_left hsq hcsg]
  · positivity

private theorem phiWeight_le_scaled_phiBarWeight {csg θ₀ θ₁ CΦ p qh x y z : ℝ}
    (hcsg : 0 ≤ csg) (hθ₁ : 0 < θ₁) (hC : 1 ≤ CΦ) (hp : 0 ≤ p)
    (hq : 0 < qh) (hqSmall : qh ≤ 1 / 4) (hθ₀ : θ₀ = θ₁ / (2 * qh))
    (hRare : CΦ ^ p * 2 * Real.exp (-(csg * θ₁ ^ 2 / 32)) ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hChild : y ≤ z + qh * x) :
    phiWeight csg θ₁ CΦ p y ≤ (2 / 3 * phiBarWeight csg θ₀ θ₁ CΦ p x) *
      Real.exp (csg * z ^ 2 / 8) := by
  unfold phiBarWeight
  split_ifs with h
  · have hqx : qh * x ≤ θ₁ / 2 := by
      rw [hθ₀, le_div_iff₀ (by positivity)] at h
      nlinarith only [h]
    norm_num
    exact phiWeight_le_exp_of_le_add_half hcsg hθ₁.le hz hy
      (hChild.trans (add_le_add_right hqx z)) hRare
  · have hx' := (threshold_le hq hqSmall hθ₁ hθ₀).trans (le_of_not_ge h)
    have hx2 := (sq_le_sq₀ (by positivity) hx).mpr hx'
    have hqprod := mul_le_mul_of_nonneg_right hqSmall hx
    have hq2 := (sq_le_sq₀ (mul_nonneg hq.le hx) (by positivity)).mpr hqprod
    have hy2 := (sq_le_sq₀ hy (by positivity)).mpr hChild
    have hmax : max (y ^ 2 - θ₁ ^ 2) 0 ≤ max (x ^ 2 - θ₁ ^ 2) 0 / 2 + 2 * z ^ 2 := by
      have hxMax := le_max_left (x ^ 2 - θ₁ ^ 2) 0
      exact max_le (by nlinarith only [hx2, hq2, hy2, add_sq_le (a := z) (b := qh * x),
        hxMax, sq_nonneg θ₁]) (by positivity)
    have hψ : psiWeight csg θ₁ y ≤ psiWeight csg θ₁ x ^ (1 / 2 : ℝ) *
        Real.exp (csg * z ^ 2 / 8) := by
      rw [psiWeight_half, ← Real.exp_add, psiWeight]
      apply Real.exp_le_exp.mpr
      have hm := mul_le_mul_of_nonneg_left hmax (div_nonneg hcsg (by norm_num : (0 : ℝ) ≤ 128))
      nlinarith only [hm, mul_nonneg hcsg (sq_nonneg z)]
    have hCp : 1 ≤ CΦ ^ p := Real.one_le_rpow hC hp
    have hR : 1 ≤ psiWeight csg θ₁ x ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (one_le_psiWeight hcsg θ₁ x) (by norm_num)
    have hE : 1 ≤ Real.exp (csg * z ^ 2 / 8) := Real.one_le_exp_iff.mpr (by positivity)
    have hRE : 1 ≤ psiWeight csg θ₁ x ^ (1 / 2 : ℝ) * Real.exp (csg * z ^ 2 / 8) :=
      one_le_mul_of_one_le_of_one_le hR hE
    let B := psiWeight csg θ₁ x ^ (1 / 2 : ℝ) * Real.exp (csg * z ^ 2 / 8)
    have hB : 0 ≤ B := zero_le_one.trans hRE
    calc
      _ ≤ B + CΦ ^ p := by
        unfold phiWeight
        exact add_le_add hψ (by split_ifs <;> linarith only [hCp])
      _ ≤ CΦ ^ p * B + CΦ ^ p * B := add_le_add
        (le_mul_of_one_le_left hB hCp) (le_mul_of_one_le_right (zero_le_one.trans hCp) hRE)
      _ ≤ _ := by
        rw [show (2 / 3 * (4 * CΦ ^ p * psiWeight csg θ₁ x ^ (1 / 2 : ℝ))) *
            Real.exp (csg * z ^ 2 / 8) = (8 / 3 : ℝ) * (CΦ ^ p * B) by dsimp only [B]; ring]
        nlinarith only [mul_nonneg (zero_le_one.trans hCp) hB]

private theorem eighth_scaled_exp_moment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z : Ω → ℝ} {csg K : ℝ} (hK : 0 ≤ K)
    (hMoment : (∫⁻ ω, ENNReal.ofReal (Real.exp (csg * Z ω ^ 2)) ∂μ) ≤ 2) :
    (∫⁻ ω, ENNReal.ofReal ((K * Real.exp (csg * Z ω ^ 2 / 8)) ^ (8 : ℕ)) ∂μ) ≤
      ENNReal.ofReal (K ^ (8 : ℕ)) * 2 := by
  simp_rw [mul_pow, ← Real.exp_nat_mul, show ∀ a : ℝ, (↑(8 : ℕ) : ℝ) * (a / 8) = a by
    intro a; push_cast; ring, ENNReal.ofReal_mul (pow_nonneg hK _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mul_le_mul' le_rfl hMoment

private theorem eighth_root_le {a : ℝ≥0∞} {b : ℝ} (hb : 0 ≤ b)
    (h : a ≤ ENNReal.ofReal (b ^ (8 : ℕ))) : a ^ (1 / 8 : ℝ) ≤ ENNReal.ofReal b := by
  rw [ENNReal.ofReal_pow hb] at h
  have hh := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 8)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul] at hh
  norm_num at hh
  exact hh

/-- Lemma `l.wt.weights`(a) for the shell-sum exponential moment. -/
theorem eLpNorm_phiWeight_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {csg θ₁ CΦ p : ℝ} (hcsg : 0 ≤ csg) (hθ₁ : 0 ≤ θ₁) (hC : 1 ≤ CΦ)
    (hRare : CΦ ^ p * 2 * Real.exp (-(csg * θ₁ ^ 2 / 32)) ≤ 1)
    {X : Ω → ℝ} (hX : Measurable X) (hX₀ : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hMoment : (∫⁻ ω, ENNReal.ofReal (Real.exp (csg * X ω ^ 2)) ∂μ) ≤ 2) :
    eLpNorm (fun ω => phiWeight csg θ₁ CΦ p (X ω)) 8 μ ≤ 3 := by
  have hmeas : Measurable (fun ω => phiWeight csg θ₁ CΦ p (X ω)) :=
    (measurable_phiWeight csg θ₁ CΦ p).comp hX
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num : (8 : ℝ≥0∞) ≠ 0)
    (by norm_num) hmeas.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  simp_rw [Real.enorm_eq_ofReal (phiWeight_nonneg (zero_le_one.trans hC)),
    ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (phiWeight_nonneg (zero_le_one.trans hC))]
  rw [← ENNReal.ofReal_ofNat]
  apply eighth_root_le (by norm_num)
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal ((2 * Real.exp (csg * X ω ^ 2 / 8)) ^ (8 : ℕ)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hX₀] with ω hω
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (phiWeight_nonneg (zero_le_one.trans hC))
        (phiWeight_le_exp_of_le_add_half hcsg hθ₁ hω hω (by linarith only [hθ₁]) hRare) _)
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (8 : ℕ)) * 2 :=
      eighth_scaled_exp_moment (by norm_num) hMoment
    _ ≤ _ := by norm_num

/-- Conditioning a function of an independent variable and a known variable integrates
the independent coordinate against its law. -/
private theorem condLExp_indep_pair {Ω E₁ E₂ : Type*} [mΩ : MeasurableSpace Ω] {m : MeasurableSpace Ω}
    [m₁ : MeasurableSpace E₁] [MeasurableSpace E₂] {μ : Measure[mΩ] Ω}
    [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {Z : Ω → E₁} (hZ : Measurable[mΩ] Z) {X : Ω → E₂} (hX : Measurable[m] X)
    (hindep : Indep (MeasurableSpace.comap Z m₁) m μ)
    {f : E₁ × E₂ → ℝ≥0∞} (hf : Measurable f) :
    μ⁻[fun ω => f (Z ω, X ω) | m] =ᵐ[μ] fun ω => ∫⁻ z, f (z, X ω) ∂(@Measure.map Ω E₁ mΩ m₁ Z μ) := by
  let : MeasurableSpace Ω := mΩ
  let g : E₂ → ℝ≥0∞ := fun x => ∫⁻ z, f (z, x) ∂(μ.map Z)
  have hg : Measurable g := hf.lintegral_prod_left'
  have hX' := hX.mono hm le_rfl
  have hp := hZ.prodMk hX'
  symm
  apply ae_eq_condLExp (hm := hm) μ _ (hg.comp hX)
  intro s hs
  have hjoint : (μ.restrict s).map (fun ω => (Z ω, X ω)) =
      (μ.map Z).prod ((μ.restrict s).map X) := by
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.map_apply hp (hA.prod hB), Measure.prod_prod,
      Measure.map_apply hZ hA, Measure.map_apply hX' hB,
      Measure.restrict_apply (hp (hA.prod hB)), Measure.restrict_apply (hX' hB)]
    have hZA : MeasurableSet[MeasurableSpace.comap Z m₁] (Z ⁻¹' A) :=
      ⟨A, hA, rfl⟩
    rw [show (fun ω => (Z ω, X ω)) ⁻¹' (A ×ˢ B) ∩ s =
      (Z ⁻¹' A) ∩ ((X ⁻¹' B) ∩ s) by ext; simp [and_assoc]]
    exact (hindep.indepSet_of_measurableSet hZA ((hX hB).inter hs)).measure_inter_eq_mul
  change (∫⁻ ω in s, g (X ω) ∂μ) = ∫⁻ ω in s, f (Z ω, X ω) ∂μ
  rw [← lintegral_map hg hX', ← lintegral_map hf hp, hjoint, lintegral_prod_symm' f hf]

/-- Lemma `l.wt.weights`(b) for a child shell sum bounded by the independent fresh band
plus the contracted parent shell sum. -/
theorem condLExp_phiWeight_le_phiBarWeight {Ω : Type*} [mΩ : MeasurableSpace Ω] {m : MeasurableSpace Ω}
    {μ : Measure[mΩ] Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {csg θ₀ θ₁ CΦ p qh : ℝ}
    (hcsg : 0 ≤ csg) (hθ₁ : 0 < θ₁) (hC : 1 ≤ CΦ) (hp : 0 ≤ p)
    (hq : 0 < qh) (hqSmall : qh ≤ 1 / 4) (hθ₀ : θ₀ = θ₁ / (2 * qh))
    (hRare : CΦ ^ p * 2 * Real.exp (-(csg * θ₁ ^ 2 / 32)) ≤ 1)
    {X Y Z : Ω → ℝ} (hX : Measurable[m] X) (hZ : Measurable[mΩ] Z)
    (hindep : Indep (MeasurableSpace.comap Z inferInstance) m μ)
    (hNonneg : ∀ᵐ ω ∂μ, 0 ≤ X ω ∧ 0 ≤ Y ω ∧ 0 ≤ Z ω)
    (hChild : ∀ᵐ ω ∂μ, Y ω ≤ Z ω + qh * X ω)
    (hMoment : (∫⁻ ω, ENNReal.ofReal (Real.exp (csg * Z ω ^ 2)) ∂μ) ≤ 2) :
    ∀ᵐ ω ∂μ,
      (μ⁻[fun η => ENNReal.ofReal (phiWeight csg θ₁ CΦ p (Y η) ^ (8 : ℕ)) | m] ω) ^
          (1 / 8 : ℝ) ≤ ENNReal.ofReal (phiBarWeight csg θ₀ θ₁ CΦ p (X ω)) := by
  let : MeasurableSpace Ω := mΩ
  let B := phiBarWeight csg θ₀ θ₁ CΦ p
  let f : ℝ × ℝ → ℝ≥0∞ := fun zx =>
    ENNReal.ofReal (((2 / 3 * B zx.2) * Real.exp (csg * zx.1 ^ 2 / 8)) ^ (8 : ℕ))
  have hB (x : ℝ) : 0 ≤ B x := by
    dsimp only [B, phiBarWeight]
    split_ifs
    · norm_num
    · unfold psiWeight
      positivity
  have hf : Measurable f := by
    have hmB : Measurable B := measurable_phiBarWeight csg θ₀ θ₁ CΦ p
    dsimp only [f]
    fun_prop
  have hdom : (fun η => ENNReal.ofReal (phiWeight csg θ₁ CΦ p (Y η) ^ (8 : ℕ))) ≤ᵐ[μ]
      fun η => f (Z η, X η) := by
    filter_upwards [hNonneg, hChild] with ω hω hchild
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (phiWeight_nonneg (zero_le_one.trans hC))
      (phiWeight_le_scaled_phiBarWeight hcsg hθ₁ hC hp hq hqSmall hθ₀ hRare
        hω.1 hω.2.1 hω.2.2 hchild) _)
  have hfiber (x : ℝ) : (∫⁻ z, f (z, x) ∂(μ.map Z)) ≤ ENNReal.ofReal (B x ^ (8 : ℕ)) := by
    have hfx : Measurable (fun z => f (z, x)) :=
      hf.comp (measurable_id.prodMk measurable_const)
    rw [lintegral_map hfx hZ]
    calc
      _ ≤ ENNReal.ofReal ((2 / 3 * B x) ^ (8 : ℕ)) * 2 :=
        eighth_scaled_exp_moment (mul_nonneg (by norm_num) (hB x)) hMoment
      _ ≤ _ := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity), mul_pow]
        apply ENNReal.ofReal_le_ofReal
        nlinarith only [pow_nonneg (hB x) 8]
  filter_upwards [condLExp_mono (mΩ := m) hdom, condLExp_indep_pair hm hZ hX hindep hf]
    with ω hle heq
  exact eighth_root_le (hB (X ω)) (hle.trans (heq.le.trans (hfiber (X ω))))

/-- Exponential and polynomial weight bounds from the available squared threshold. -/
theorem weight_threshold_bounds_of_budget {csg L CΦ Cbw θ₁ p : ℝ} {h : ℕ}
    (hcsg : 0 < csg) (hC : 1 ≤ CΦ) (hL : 0 ≤ L) (hCbw : 1 ≤ Cbw)
    (hp : 1 ≤ p) (hh : 0 < h) (hlog : Real.log CΦ ≤ L * h)
    (hcap : 256 * (Real.log 4 + 3 * L + Cbw + 1) * (p * h) ≤ csg * θ₁ ^ 2) :
    CΦ ^ p * 2 * Real.exp (-(csg * θ₁ ^ 2 / 32)) ≤ 1 ∧
      4 * CΦ ^ (3 * p) ≤ Real.exp ((csg / 128) * θ₁ ^ 2 / 2) ∧
      Cbw * p ≤ (3 / 2) * (csg / 128) * θ₁ ^ 2 := by
  have hh₁ : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hlog₄ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
  have hph : 1 ≤ p * (h : ℝ) :=
    one_le_mul_of_one_le_of_one_le hp hh₁
  have hlog₄ph := le_mul_of_one_le_right hlog₄ hph
  have hlog₂₄ : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hpLog := mul_le_mul_of_nonneg_left hlog hp₀
  have hCbwph : Cbw * p ≤ Cbw * p * h :=
    le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hCbw) hp₀) hh₁
  have hLph : 0 ≤ L * (p * h) := by positivity
  have hcsgθ : 0 ≤ csg * θ₁ ^ 2 := by positivity
  have hCpos := zero_lt_one.trans_le hC
  refine ⟨?_, ?_, ?_⟩
  · rw [← le_div_iff₀ (Real.exp_pos _), one_div, ← Real.exp_neg, neg_neg]
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (Real.rpow_pos_of_pos hCpos _).ne' (by norm_num), Real.log_rpow hCpos]
    nlinarith only [hcap, hlog₄ph, hlog₂₄, hpLog, hCbwph, hLph, hcsgθ, hph,
      mul_nonneg (zero_le_one.trans hCbw) hp₀]
  · apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hCpos _).ne', Real.log_rpow hCpos]
    nlinarith only [hcap, hlog₄ph, hpLog, hCbwph, hph,
      mul_nonneg (zero_le_one.trans hCbw) hp₀]
  · nlinarith only [hcap, hCbwph, hph, hLph, mul_nonneg hlog₄ (zero_le_one.trans hph),
      hcsgθ]

/-- The three numerical bounds in the proof of the weights lemma follow from a
lower bound on the block length after the fixed coefficients have been chosen.
Here `A = c_T √c_*` and `L` is the coefficient of `h` in the bound for `log CΦ`. -/
theorem weight_threshold_bounds {csg A L CΦ Cbw θ₁ p γ : ℝ} {h : ℕ}
    (hcsg : 0 < csg) (hA : 0 < A) (hC : 1 ≤ CΦ) (hL : 0 ≤ L) (hCbw : 1 ≤ Cbw)
    (hp : 2 ≤ p) (hγ : 0 < γ) (hh : 0 < h)
    (hθ₁ : θ₁ = A / (Real.sqrt γ * h)) (hlog : Real.log CΦ ≤ L * h)
    (hrange : p ^ 2 * γ * h ≤ 1) (hsmall : γ * (h : ℝ) ^ 9 ≤ 1)
    (hlarge : 256 * (Real.log 4 + 3 * L + Cbw + 1) ≤ csg * A ^ 2 * (h : ℝ) ^ 2) :
    CΦ ^ p * 2 * Real.exp (-(csg * θ₁ ^ 2 / 32)) ≤ 1 ∧
      4 * CΦ ^ (3 * p) ≤ Real.exp ((csg / 128) * θ₁ ^ 2 / 2) ∧
      Cbw * p ≤ (3 / 2) * (csg / 128) * θ₁ ^ 2 := by
  have hp₀ : 0 ≤ p := by linarith only [hp]
  have hfive : p * γ * (h : ℝ) ^ 5 ≤ 1 := by
    have H := AnomalousScaling.Range.mul_gamma_block_length_pow_five_le_range hγ.le
      (show (0 : ℝ) ≤ 1 by norm_num) (by simpa using hrange)
    exact H.trans (by simpa using Real.sqrt_le_one.mpr hsmall)
  have hsq : θ₁ ^ 2 * (γ * (h : ℝ) ^ 2) = A ^ 2 := by
    rw [hθ₁, div_pow, mul_pow, Real.sq_sqrt hγ.le, div_mul_cancel₀ _ (by positivity)]
  have hcap : 256 * (Real.log 4 + 3 * L + Cbw + 1) * (p * h) ≤ csg * θ₁ ^ 2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < γ * (h : ℝ) ^ 2)
    rw [mul_assoc csg, hsq]
    calc
      _ ≤ csg * A ^ 2 * (h : ℝ) ^ 2 * (p * h) * (γ * (h : ℝ) ^ 2) := by gcongr
      _ = csg * A ^ 2 * (p * γ * (h : ℝ) ^ 5) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hfive
        (mul_nonneg hcsg.le (pow_nonneg hA.le 2))).trans_eq (mul_one _)
  exact weight_threshold_bounds_of_budget hcsg hC hL hCbw (one_le_two.trans hp) hh hlog hcap

end AnomalousScaling.Weighted
