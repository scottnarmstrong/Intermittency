module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Moments of a product of two perturbations of the identity

The scalar estimates in the proof of AZ Proposition 3.13(b) (`sections/10-block.tex:9-45`).
Here `X₁ = |T'|`, `X₂ = |T_z|`, `Y = |Γ_k|` are sub-Gaussian, `U = |P_i - I|` and
`V = |Δ_k P_i|`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AnomalousScaling.Block

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- (e.blk.psi), first half: `E X⁴ ≤ 4 s⁴`. -/
private theorem blk_eLpNorm_four {X : Ω → ℝ} {s : ℝ} (hs : 0 < s)
    (hX : AEStronglyMeasurable X μ)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / s ^ 2)) ∂μ ≤ 2) :
    eLpNorm X 4 μ ≤ ENNReal.ofReal (√2 * s) := by
  have h4 : ∫⁻ ω, ‖X ω‖ₑ ^ (4 : ℝ) ∂μ ≤ ENNReal.ofReal (√2 * s) ^ (4 : ℝ) := by
    have hpt (ω : Ω) : ‖X ω‖ₑ ^ (4 : ℝ) ≤
        ENNReal.ofReal (2 * s ^ 4) * ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / s ^ 2)) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        ← ENNReal.ofReal_mul (by positivity), Real.rpow_ofNat]
      refine ENNReal.ofReal_le_ofReal ?_
      have hq := Real.quadratic_le_exp_of_nonneg
        (show 0 ≤ ‖X ω‖ ^ 2 / s ^ 2 by positivity)
      have h0 : 0 ≤ ‖X ω‖ ^ 2 / s ^ 2 := by positivity
      have h2 : (‖X ω‖ ^ 2 / s ^ 2) ^ 2 ≤ 2 * Real.exp (‖X ω‖ ^ 2 / s ^ 2) := by
        linarith only [hq, h0]
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ s ^ 4 by positivity)
      rw [show (‖X ω‖ ^ 2 / s ^ 2) ^ 2 * s ^ 4 = ‖X ω‖ ^ 4 by
        field_simp] at h3
      linarith only [h3]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    refine (mul_le_mul_right h _).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity), Real.rpow_ofNat,
      mul_pow, show (√2 : ℝ) ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    ring_nf
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hX,
    ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow h4 (by norm_num)).trans_eq ?_
  rw [← ENNReal.rpow_mul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, ENNReal.rpow_one]

/-- (e.blk.psi), second half: `E e^{θ₁X + θ₂X²} ≤ 2 e^{θ₁²s²/2}`. -/
private theorem blk_lintegral_exp {X : Ω → ℝ} {s θ₁ θ₂ : ℝ} (hs : 0 < s)
    (hθ : θ₂ * (2 * s ^ 2) ≤ 1)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / s ^ 2)) ∂μ ≤ 2)
    (h0 : ∀ ω, 0 ≤ X ω) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ₁ * X ω + θ₂ * X ω ^ 2)) ∂μ ≤
      ENNReal.ofReal (2 * Real.exp ((θ₁ * s) ^ 2 / 2)) := by
  have hpt (ω : Ω) : ENNReal.ofReal (Real.exp (θ₁ * X ω + θ₂ * X ω ^ 2)) ≤
      ENNReal.ofReal (Real.exp ((θ₁ * s) ^ 2 / 2)) *
        ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / s ^ 2)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      Real.norm_of_nonneg (h0 ω)]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have h1 : θ₁ * X ω ≤ (θ₁ * s) ^ 2 / 2 + X ω ^ 2 / s ^ 2 / 2 := by
      have h := two_mul_le_add_sq (θ₁ * s) (X ω / s)
      rw [show 2 * (θ₁ * s) * (X ω / s) = 2 * (θ₁ * X ω) by field_simp, div_pow] at h
      linarith only [h]
    have h2 : θ₂ * X ω ^ 2 ≤ X ω ^ 2 / s ^ 2 / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      have h := mul_le_mul_of_nonneg_right hθ (sq_nonneg (X ω))
      linarith only [h]
    linarith only [h1, h2]
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm 2,
    ENNReal.ofReal_mul (Real.exp_nonneg _), ENNReal.ofReal_ofNat 2]
  exact mul_le_mul_right h _

private theorem blk_eLpNorm_mul_indep {X Y : Ω → ℝ} (hX : AEStronglyMeasurable X μ)
    (hY : AEStronglyMeasurable Y μ) (h : IndepFun X Y μ) :
    eLpNorm (fun ω ↦ X ω * Y ω) 4 μ = eLpNorm X 4 μ * eLpNorm Y 4 μ := by
  have hm : Measurable fun t : ℝ ↦ ‖t‖ₑ ^ (4 : ℝ) := measurable_enorm.pow_const _
  have hi := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
    (hm.comp_aemeasurable hX.aemeasurable) (hm.comp_aemeasurable hY.aemeasurable)
    (h.comp hm hm)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hX,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hY,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun ω ↦ X ω * Y ω) (by norm_num)
      (by norm_num) (by exact hX.mul hY),
    ENNReal.toReal_ofNat, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine congrArg (· ^ (1 / 4 : ℝ)) (Eq.trans (lintegral_congr fun ω ↦ ?_) hi)
  simp only [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (show (0 : ℝ) ≤ 4 by norm_num),
    Function.comp_apply]

private theorem blk_exp_add_three (a b c : ℝ) :
    Real.exp (a + b + c) ≤
      (Real.exp (3 * a) + Real.exp (3 * b) + Real.exp (3 * c)) / 3 := by
  have h (x : ℝ) : Real.exp (3 * x) = Real.exp x ^ 3 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat]
  rw [h, h, h, Real.exp_add, Real.exp_add]
  have hx := Real.exp_pos a
  have hy := Real.exp_pos b
  have hz := Real.exp_pos c
  generalize Real.exp a = x at hx ⊢
  generalize Real.exp b = y at hy ⊢
  generalize Real.exp c = z at hz ⊢
  have hs : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by positivity
  linarith only [hs]

/-- The three bounds of AZ Proposition 3.13(b), from the sub-Gaussian bounds on the two fresh
matrices (scale `s`) and on the one-shell term (scale `b`). -/
theorem blk_scalar_estimates [IsProbabilityMeasure μ] {X₁ X₂ Xa Y U V : Ω → ℝ}
    {s b p : ℝ} (hb : 0 < b) (hbs : b ≤ s) (hp : 1 ≤ p) (hsmall : 96 * p * s ^ 2 ≤ 1)
    (hsmall' : (96 * p * s) ^ 2 ≤ 1)
    (hX₁ : AEStronglyMeasurable X₁ μ) (hX₂ : AEStronglyMeasurable X₂ μ)
    (hY : AEStronglyMeasurable Y μ) (hU : AEStronglyMeasurable U μ)
    (hV : AEStronglyMeasurable V μ)
    (n₁ : ∀ ω, 0 ≤ X₁ ω) (n₂ : ∀ ω, 0 ≤ X₂ ω) (nY : ∀ ω, 0 ≤ Y ω) (nU : ∀ ω, 0 ≤ U ω)
    (nV : ∀ ω, 0 ≤ V ω)
    (e₁ : ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X₁ ω‖ ^ 2 / s ^ 2)) ∂μ ≤ 2)
    (e₂ : ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X₂ ω‖ ^ 2 / s ^ 2)) ∂μ ≤ 2)
    (eY : ∫⁻ ω, ENNReal.ofReal (Real.exp (‖Y ω‖ ^ 2 / b ^ 2)) ∂μ ≤ 2)
    (ha : Xa = X₁ ∨ Xa = X₂) (h12 : IndepFun X₁ X₂ μ) (haY : IndepFun Xa Y μ)
    (hUle : ∀ᵐ ω ∂μ, U ω ≤ X₁ ω + X₂ ω + X₁ ω * X₂ ω)
    (hVle : ∀ᵐ ω ∂μ, V ω ≤ (1 + Xa ω) * Y ω) :
    eLpNorm U 4 μ ≤ ENNReal.ofReal (5 * s) ∧
      eLpNorm V 4 μ ≤ ENNReal.ofReal (4 * b) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (16 * p * (U ω + X₂ ω + V ω))) ∂μ ≤
        ENNReal.ofReal 4 := by
  have hs : 0 < s := hb.trans_le hbs
  have hs1 : s ≤ 1 := by
    have h1 : s ^ 2 ≤ 1 := by
      have h2 := mul_le_mul_of_nonneg_right (show 1 ≤ 96 * p by linarith only [hp])
        (sq_nonneg s)
      linarith only [h2, hsmall]
    exact (sq_le_one_iff₀ hs.le).1 h1
  have h2 : √2 ≤ 3 / 2 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hn₁ := blk_eLpNorm_four hs hX₁ e₁
  have hn₂ := blk_eLpNorm_four hs hX₂ e₂
  have hnY := blk_eLpNorm_four hb hY eY
  refine ⟨?_, ?_, ?_⟩
  · have h : eLpNorm U 4 μ ≤ eLpNorm (X₁ + X₂ + fun ω ↦ X₁ ω * X₂ ω) 4 μ :=
      eLpNorm_mono_ae_real hU (hUle.mono fun ω h ↦ by
        rw [Real.norm_of_nonneg (nU ω)]
        exact h)
    refine h.trans ((eLpNorm_add_le (by norm_num)).trans ?_)
    refine (add_le_add_left (eLpNorm_add_le (by norm_num)) _).trans ?_
    rw [blk_eLpNorm_mul_indep hX₁ hX₂ h12]
    refine (add_le_add (add_le_add hn₁ hn₂) (mul_le_mul' hn₁ hn₂)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
      (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : √2 * s * (√2 * s) = 2 * s ^ 2 := by
      linear_combination s ^ 2 * h22
    have e1 := mul_le_mul_of_nonneg_right h2 hs.le
    have e2 : s ^ 2 ≤ s := by
      rw [sq]
      exact mul_le_of_le_one_right hs.le hs1
    linarith only [e, e1, e2]
  · have haX : AEStronglyMeasurable Xa μ := by
      rcases ha with h | h <;> rw [h]
      exacts [hX₁, hX₂]
    have hna : eLpNorm Xa 4 μ ≤ ENNReal.ofReal (√2 * s) := by
      rcases ha with h | h <;> rw [h]
      exacts [hn₁, hn₂]
    have hVm : eLpNorm V 4 μ ≤ eLpNorm (Y + fun ω ↦ Xa ω * Y ω) 4 μ :=
      eLpNorm_mono_ae_real hV (hVle.mono fun ω h ↦ by
        rw [Real.norm_of_nonneg (nV ω)]
        exact h.trans_eq (by rw [Pi.add_apply]; ring))
    refine hVm.trans ((eLpNorm_add_le (by norm_num)).trans ?_)
    rw [blk_eLpNorm_mul_indep haX hY haY]
    refine (add_le_add hnY (mul_le_mul' hna hnY)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : √2 * s * (√2 * b) = 2 * (s * b) := by
      linear_combination s * b * h22
    have e1 := mul_le_mul_of_nonneg_right h2 hb.le
    have e2 : s * b ≤ b := mul_le_of_le_one_left hb.le hs1
    linarith only [e, e1, e2, hb]
  · -- each of the three factors has the exponential moment `≤ 4`
    have hexp : ∀ (X : Ω → ℝ) (t : ℝ), 0 < t → t ≤ s → (∀ ω, 0 ≤ X ω) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (‖X ω‖ ^ 2 / t ^ 2)) ∂μ ≤ 2 →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (96 * p * X ω + 48 * p * X ω ^ 2)) ∂μ ≤ 4 := by
      intro X t ht hts h0 h
      have hts2 : t ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ ht.le hts 2
      have hp0 : 0 ≤ 96 * p := by linarith only [hp]
      refine (blk_lintegral_exp ht ?_ h h0).trans ?_
      · have h1 := mul_le_mul_of_nonneg_left hts2 hp0
        linarith only [h1, hsmall]
      rw [← ENNReal.ofReal_ofNat 4]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (96 * p * t) ^ 2 / 2 ≤ 1 / 2 := by
        have h3 := pow_le_pow_left₀ (mul_nonneg hp0 ht.le)
          (mul_le_mul_of_nonneg_left hts hp0) 2
        linarith only [h3, hsmall']
      have h4 : Real.exp (1 / 2) ≤ 2 := by
        have h5 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]
          norm_num
        refine le_of_pow_le_pow_left₀ two_ne_zero zero_le_two ?_
        rw [h5]
        linarith only [Real.exp_one_lt_d9]
      linarith only [(Real.exp_le_exp.2 h1).trans h4]
    let F (X : Ω → ℝ) (ω : Ω) := ENNReal.ofReal (Real.exp (96 * p * X ω + 48 * p * X ω ^ 2))
    have hF (X : Ω → ℝ) (hX : AEStronglyMeasurable X μ) : AEMeasurable (F X) μ := by
      have hX' := hX.aemeasurable
      exact (Real.measurable_exp.comp_aemeasurable
        ((hX'.const_mul _).add ((hX'.pow_const 2).const_mul _))).ennreal_ofReal
    have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (Real.exp (16 * p * (U ω + X₂ ω + V ω))) ≤
        ENNReal.ofReal (1 / 3) * (F X₁ ω + F X₂ ω + F Y ω) := by
      filter_upwards [hUle, hVle] with ω h1 h3
      have hsum : U ω + X₂ ω + V ω ≤ (2 * X₁ ω + X₁ ω ^ 2) + (2 * X₂ ω + X₂ ω ^ 2) +
          (2 * Y ω + Y ω ^ 2) := by
        have q12 := two_mul_le_add_sq (X₁ ω) (X₂ ω)
        have q1Y := two_mul_le_add_sq (X₁ ω) (Y ω)
        have q2Y := two_mul_le_add_sq (X₂ ω) (Y ω)
        have a1 := n₁ ω
        have a2 := n₂ ω
        have a3 := nY ω
        rcases ha with h | h <;> rw [h] at h3 <;>
          linarith only [h1, h3, q12, q1Y, q2Y, a1, a2, a3, sq_nonneg (X₁ ω),
            sq_nonneg (X₂ ω), sq_nonneg (Y ω)]
      simp only [F]
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 16 * p by linarith only [hp])
      refine (Real.exp_le_exp.2 (h4.trans_eq (show _ =
        16 * p * (2 * X₁ ω + X₁ ω ^ 2) + 16 * p * (2 * X₂ ω + X₂ ω ^ 2) +
          16 * p * (2 * Y ω + Y ω ^ 2) by ring))).trans
        ((blk_exp_add_three _ _ _).trans_eq ?_)
      rw [one_div, inv_mul_eq_div]
      ring_nf
    refine (lintegral_mono_ae hpt).trans ?_
    have hF12 : AEMeasurable (fun ω ↦ F X₁ ω + F X₂ ω) μ := (hF X₁ hX₁).add (hF X₂ hX₂)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' hF12,
      lintegral_add_left' (hF X₁ hX₁)]
    refine (mul_le_mul_right (add_le_add (add_le_add (hexp X₁ s hs le_rfl n₁ e₁)
      (hexp X₂ s hs le_rfl n₂ e₂)) (hexp Y b hb hbs nY eY)) _).trans_eq ?_
    rw [show (4 : ℝ≥0∞) + 4 + 4 = ENNReal.ofReal 12 by
        rw [ENNReal.ofReal_ofNat]; norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num

end AnomalousScaling.Block
