module

public import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.RateSum
import Mathlib.MeasureTheory.Integral.MeanInequalities
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.BlockMeasurable
import QuenchedIntermittency.Ext.UpdB.OrderUpperBlock.OuterMoment
import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.RateTerms
import QuenchedIntermittency.Separation.Background.Errors.Meas

/-! # The exponential moment of the exponent of the upper block bound

Steps 5f–5g of Section 11 (`sections/12-order.tex:226–262`). By Hölder's inequality for the nine
sums of the exponent, the exponent has an exponential moment `exp(δ P (S + 2) + C)` at all charges
at most `Q γ^{-1/2}`. The parameters are chosen in the order `ε`, `L_h`, `L`, `γ`.
-/

public section

open MeasureTheory Homogenization Homogenization.Book.Ch02
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling
open QuenchedIntermittency.Separation QuenchedIntermittency.OrderBlock
open scoped ENNReal

namespace QuenchedIntermittency.OrderMoment

/-- Hölder's inequality for the exponential of a sum of `n` variables. -/
theorem lintegral_exp_sum_le_of_forall {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
    (hn : 0 < n) {X : Fin n → Ω → ℝ} (hX : ∀ i, Measurable (X i)) {B : ℝ}
    (h : ∀ i, ∫⁻ ω, ENNReal.ofReal (Real.exp (n * X i ω)) ∂μ ≤ ENNReal.ofReal (Real.exp B)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i, X i ω)) ∂μ ≤ ENNReal.ofReal (Real.exp B) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : ∑ _i : Fin n, (n : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hn0.ne']
  have e (ω : Ω) : ENNReal.ofReal (Real.exp (∑ i, X i ω)) =
      ∏ i : Fin n, ENNReal.ofReal (Real.exp (n * X i ω)) ^ (n : ℝ)⁻¹ := by
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2
    field_simp
  simp only [e]
  refine (ENNReal.lintegral_prod_norm_pow_le Finset.univ
    (fun i _ ↦ ((hX i).const_mul _).exp.ennreal_ofReal.aemeasurable) hn1
      fun _ _ ↦ by positivity).trans ?_
  refine (Finset.prod_le_prod fun i _ ↦ ENNReal.rpow_le_rpow (h i) (by positivity)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_mul_natCast,
    inv_mul_cancel₀ hn0.ne', ENNReal.rpow_one]

/-- The case of nine variables. -/
private theorem lintegral_exp_nine_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ : Ω → ℝ} {B : ℝ≥0∞} {β : ℝ} (hB : B = ENNReal.ofReal (Real.exp β))
    (h₁ : Measurable X₁) (h₂ : Measurable X₂) (h₃ : Measurable X₃) (h₄ : Measurable X₄)
    (h₅ : Measurable X₅) (h₆ : Measurable X₆) (h₇ : Measurable X₇) (h₈ : Measurable X₈)
    (h₉ : Measurable X₉)
    (m₁ : ∫⁻ ω, ENNReal.ofReal (Real.exp (9 * X₁ ω)) ∂μ ≤ B)
    (m₂ : ∫⁻ ω, ENNReal.ofReal (Real.exp (9 * X₂ ω)) ∂μ ≤ B)
    (m₃ : ∫⁻ ω, ENNReal.ofReal (Real.exp (9 * X₃ ω)) ∂μ ≤ B)
    (m₄ : ∫⁻ ω, ENNReal.ofReal (Real.exp (9 * X₄ ω)) ∂μ ≤ B)
    (m₅ : ∫⁻ ω, ENNReal.ofReal (Real.exp (9 * X₅ ω)) ∂μ ≤ B)
    (m₆ : ∫⁻ ω, ENNReal.ofReal (Real.exp (9 * X₆ ω)) ∂μ ≤ B)
    (m₇ : ∫⁻ ω, ENNReal.ofReal (Real.exp (9 * X₇ ω)) ∂μ ≤ B)
    (m₈ : ∫⁻ ω, ENNReal.ofReal (Real.exp (9 * X₈ ω)) ∂μ ≤ B)
    (m₉ : ∫⁻ ω, ENNReal.ofReal (Real.exp (9 * X₉ ω)) ∂μ ≤ B) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (X₁ ω + X₂ ω + X₃ ω + X₄ ω + X₅ ω + X₆ ω + X₇ ω + X₈ ω + X₉ ω))
      ∂μ ≤ B := by
  subst hB
  let X : Fin 9 → Ω → ℝ := ![X₁, X₂, X₃, X₄, X₅, X₆, X₇, X₈, X₉]
  have hX (i : Fin 9) : Measurable (X i) := by
    fin_cases i <;> assumption
  have hm (i : Fin 9) : ∫⁻ ω, ENNReal.ofReal (Real.exp ((9 : ℕ) * X i ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp β) := by
    rw [Nat.cast_ofNat]
    fin_cases i <;> assumption
  refine (lintegral_congr fun ω ↦ ?_).trans_le (lintegral_exp_sum_le_of_forall (by norm_num) hX hm)
  congr 2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, X]
  simp only [← add_assoc]
  rfl

variable {d : ℕ} [NeZero d]

theorem measurable_thirdFailureCount (M : ABKModel d) (L P : ℕ) (x : Vec d) (l₀ : ℤ) (S : ℕ) :
    Measurable fun ω ↦ (thirdFailureCount M L P x l₀ S ω : ℝ) := by
  classical
  simp only [thirdFailureCount_eq, Finset.card_filter]
  push_cast
  refine Finset.measurable_fun_sum _ fun j _ ↦ Measurable.ite ?_ measurable_const measurable_const
  exact ((measurableSet_le (ShellField.continuous_matrixOperatorNorm.measurable.comp
    (measurable_activeMatrix M L x _)) measurable_const).inter
      (measurableSet_le (measurable_blockDefect M L x _) measurable_const)).compl

/-- The deterministic term is much smaller than `γ^{1/2}`. -/
private theorem logTerm_le {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) : logTerm γ ≤ 65 * √γ * √√γ := by
  have hs : 0 < √γ := Real.sqrt_pos.2 hγ
  have hss : 0 < √√γ := Real.sqrt_pos.2 hs
  set y := √√√γ with hy
  have hy0 : 0 < y := Real.sqrt_pos.2 hss
  have hy1 : y ≤ 1 := Real.sqrt_le_one.2 (Real.sqrt_le_one.2 (Real.sqrt_le_one.2 hγ₁))
  have e₁ : √√γ = y ^ 2 := (Real.sq_sqrt hss.le).symm
  have e₂ : √γ = y ^ 4 := by rw [← Real.sq_sqrt hs.le, e₁]; ring
  have e₃ : γ = y ^ 8 := by rw [← Real.sq_sqrt hγ.le, e₂]; ring
  have hlog : |Real.log γ| ≤ 8 * y⁻¹ := by
    rw [abs_of_nonpos (Real.log_nonpos hγ.le hγ₁), e₃, Real.log_pow, ← mul_neg, ← Real.log_inv]
    have := Real.add_one_le_exp (Real.log y⁻¹)
    rw [Real.exp_log (inv_pos.2 hy0)] at this
    push_cast
    linarith only [this]
  have h₁ : |Real.log γ| ^ 2 ≤ 64 * (y⁻¹) ^ 2 :=
    (pow_le_pow_left₀ (abs_nonneg _) hlog 2).trans_eq (by ring)
  have h₂ : 1 ≤ (y⁻¹) ^ 2 := one_le_pow₀ ((one_le_inv₀ hy0).2 hy1)
  rw [logTerm, e₁, e₂]
  calc γ * (1 + |Real.log γ| ^ 2) ≤ y ^ 8 * (65 * (y⁻¹) ^ 2) :=
        mul_le_mul e₃.le (by linarith only [h₁, h₂]) (by positivity) (by positivity)
    _ = _ := by field_simp

private theorem exists_logTerm_small {D Q δ : ℝ} (hD : 0 ≤ D) (hQ : 0 ≤ Q) (hδ : 0 < δ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ τ : ℝ, 0 < γ → γ ≤ γ₀ → 0 ≤ τ → τ ≤ Q * γ ^ (-(1 / 2) : ℝ) →
      logTerm γ ≤ 65 ∧ τ * (D * logTerm γ) ≤ δ := by
  let γ₁ := δ / (65 * D * Q + 1)
  have hγ₁ : 0 < γ₁ := by positivity
  refine ⟨min 1 (γ₁ ^ 4), lt_min one_pos (by positivity), fun γ τ hγ h hτ hτQ ↦ ?_⟩
  have hγ1 : γ ≤ 1 := h.trans (min_le_left _ _)
  have hs : 0 < √γ := Real.sqrt_pos.2 hγ
  have hs₁ : √γ ≤ 1 := Real.sqrt_le_one.2 hγ1
  have hss₁ : √√γ ≤ 1 := Real.sqrt_le_one.2 hs₁
  have hl := logTerm_le hγ hγ1
  have hss : √√γ ≤ γ₁ := by
    refine Real.sqrt_le_iff.2 ⟨hγ₁.le, Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
    refine (h.trans (min_le_right _ _)).trans_eq ?_
    ring
  have hτs : τ * √γ ≤ Q := by
    rw [Real.rpow_neg hγ.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, le_div_iff₀ hs] at hτQ
    exact hτQ
  constructor
  · refine hl.trans ?_
    calc _ ≤ 65 * 1 * (1 : ℝ) := by gcongr
      _ = 65 := by norm_num
  · calc _ ≤ τ * (D * (65 * √γ * √√γ)) := by gcongr
      _ = 65 * D * (τ * √γ) * √√γ := by ring
      _ ≤ 65 * D * Q * γ₁ := by gcongr
      _ ≤ (65 * D * Q + 1) * γ₁ := by
        refine mul_le_mul_of_nonneg_right ?_ hγ₁.le
        linarith only
      _ = δ := mul_div_cancel₀ _ (by positivity)

/-- The exponential moment of the random part of the exponent. -/
private theorem exists_rateMajorant_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ)
    (hcstar : 0 < cstar) :
    ∃ C₀ Chom : ℝ, 0 ≤ C₀ ∧ ∀ (Q a b δ : ℝ), 0 ≤ Q → 0 ≤ a → 0 ≤ b → 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2), ε ≤ ε₀ → ∀ g Lh : ℕ, Chom * |Real.log ε| ≤ Lh →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ c e : ℝ, 0 ≤ c → 0 ≤ e → ∃ γ₀ : ℝ, 0 < γ₀ ∧
        ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
          ∀ (x : Vec d) (l₀ : ℤ) (S : ℕ) (τ : ℝ), 0 ≤ τ → τ ≤ Q * γ ^ (-(1 / 2) : ℝ) →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (τ * rateMajorant M a b c e L g Lh x l₀ S ω))
            ∂M.P.toMeasure ≤
              ENNReal.ofReal (Real.exp (δ * ((L + g + 7 : ℕ) * (S + 2)) + C₀)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_weightedTerms_moment d hcstar
  obtain ⟨C₂, Ch₂, hC₂, h₂⟩ := exists_homRoot_moment d hcstar
  obtain ⟨C₃, Ch₃, hC₃, h₃⟩ := exists_linearTerms_moment d hcstar
  refine ⟨C₁ + C₂ + C₃, max Ch₂ Ch₃, by positivity, fun Q a b δ hQ ha hb hδ ↦ ?_⟩
  obtain ⟨ε₀, hε₀, h₂⟩ := h₂ (9 * Q * b) δ (by positivity) hδ
  refine ⟨ε₀, hε₀, fun ε hε hεε₀ g Lh hLh ↦ ?_⟩
  obtain ⟨γ₂, hγ₂, h₂⟩ := h₂ ε hε hεε₀
  obtain ⟨L₁, γ₁, hγ₁, h₁⟩ := h₁ (9 * Q * b) δ (by positivity) hδ (g + 3 + Lh)
  obtain ⟨L₄, h₄⟩ := exists_blockTerms_moment d hd hcstar (9 * Q * a) δ (by positivity) hδ
  refine ⟨max L₁ L₄, fun L hL c e hc he ↦ ?_⟩
  obtain ⟨γ₄, hγ₄, h₄⟩ := h₄ L ((le_max_right _ _).trans hL)
  obtain ⟨γ₃, hγ₃, h₃⟩ := h₃ (9 * Q * c) δ (by positivity) hδ ε hε
  obtain ⟨γ₅, hγ₅, h₅⟩ := exists_thirdFailure_moment d hd hcstar (9 * Q * e) δ (by positivity) hδ L
  refine ⟨min (min γ₁ γ₂) (min γ₃ (min γ₄ γ₅)),
    lt_min (lt_min hγ₁ hγ₂) (lt_min hγ₃ (lt_min hγ₄ hγ₅)), ?_⟩
  intro γ M hM hR hγ x l₀ S τ hτ hτQ
  have hLh₂ : Ch₂ * |Real.log ε| ≤ ((Lh : ℤ) : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)).trans (by exact_mod_cast hLh)
  have hLh₃ : Ch₃ * |Real.log ε| ≤ ((Lh : ℤ) : ℝ) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)).trans (by exact_mod_cast hLh)
  have hLh0 : (0 : ℤ) ≤ Lh := Int.natCast_nonneg _
  have hch {y : ℝ} (hy : 0 ≤ y) : 9 * τ * y ≤ 9 * Q * y * γ ^ (-(1 / 2) : ℝ) := by
    have := mul_le_mul_of_nonneg_left hτQ (show 0 ≤ 9 * y by positivity)
    linarith only [this]
  have hch0 {y : ℝ} (hy : 0 ≤ y) : 0 ≤ 9 * τ * y := by positivity
  have hP1 : 1 ≤ L + g + 7 := by lia
  have hP4 : L + 4 ≤ L + g + 7 := by lia
  have hPL : L₁ ≤ L + g + 7 := ((le_max_left _ _).trans hL).trans (by lia)
  obtain ⟨m₁, m₂⟩ := h₄ γ M hM hR
    (hγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    (L + g + 7) hP4 x l₀ S (9 * τ * a) (hch0 ha) (hch ha)
  have m₃ := h₂ γ M hM hR (hγ.trans ((min_le_left _ _).trans (min_le_right _ _)))
    (L + g + 7) hP1 Lh hLh0 hLh₂ x l₀ S (9 * τ * b) (hch0 hb) (hch hb)
  obtain ⟨m₄, m₅⟩ := h₁ γ M hM hR (hγ.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (L + g + 7) hPL hP1 Lh x l₀ S (9 * τ * b) (hch0 hb) (hch hb)
  obtain ⟨m₆, m₇, m₈⟩ := h₃ γ M hM hR (hγ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (L + g + 7) hP1 Lh hLh0 hLh₃ x l₀ S (9 * τ * c) (hch0 hc) (hch hc)
  have m₉ := h₅ γ M hM
    (hγ.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    (L + g + 7) hP4 x l₀ S (9 * τ * e) (hch0 he) (hch he)
  have hmono {C : ℝ} (hC : C ≤ C₁ + C₂ + C₃) :
      ENNReal.ofReal (Real.exp (δ * ((L + g + 7 : ℕ) * (S + 2)) + C)) ≤
        ENNReal.ofReal (Real.exp (δ * ((L + g + 7 : ℕ) * (S + 2)) + (C₁ + C₂ + C₃))) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (add_le_add_right hC _))
  have hc₁ : C₁ ≤ C₁ + C₂ + C₃ := by linarith only [hC₂, hC₃]
  have hc₂ : C₂ ≤ C₁ + C₂ + C₃ := by linarith only [hC₁, hC₃]
  have hc₃ : C₃ ≤ C₁ + C₂ + C₃ := by linarith only [hC₁, hC₂]
  have hc₀ : 0 ≤ C₁ + C₂ + C₃ := by positivity
  have hzero : ENNReal.ofReal (Real.exp (δ * ((L + g + 7 : ℕ) * (S + 2)))) ≤
      ENNReal.ofReal (Real.exp (δ * ((L + g + 7 : ℕ) * (S + 2)) + (C₁ + C₂ + C₃))) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (le_add_of_nonneg_right hc₀))
  have hconv {y : ℝ} {Y : (ℤ → ShellField d) → ℝ} {B : ℝ≥0∞}
      (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (9 * τ * y * Y ω)) ∂M.P.toMeasure ≤ B) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (9 * (τ * (y * Y ω)))) ∂M.P.toMeasure ≤ B := by
    simpa only [mul_assoc] using h
  refine (lintegral_congr fun ω ↦ ?_).trans_le (lintegral_exp_nine_le rfl
    (((Finset.measurable_fun_sum _ fun j _ ↦ (measurable_blockDefect M L x _).add
      (measurable_blockInner M L x _)).const_mul a).const_mul τ)
    (((Finset.measurable_fun_sum _ fun j _ ↦
      (measurable_outerColumn M.gamma x _).ennreal_toReal).const_mul a).const_mul τ)
    (((Finset.measurable_fun_sum _ fun r _ ↦
      (measurable_homRootRow M Lh x r).const_mul _).const_mul b).const_mul τ)
    (((Finset.measurable_fun_sum _ fun r _ ↦
      (measurable_mainRootRow M Lh x r).const_mul _).const_mul b).const_mul τ)
    (((Finset.measurable_fun_sum _ fun r _ ↦
      (measurable_blockPi M.gamma x r).ennreal_toReal.sqrt.const_mul _).const_mul b).const_mul τ)
    (((Finset.measurable_fun_sum _ fun r _ ↦
      (measurable_mainRow M Lh x r).const_mul _).const_mul c).const_mul τ)
    (((Finset.measurable_fun_sum _ fun r _ ↦
      (measurable_homRow M Lh x r).const_mul _).const_mul c).const_mul τ)
    (((Finset.measurable_fun_sum _ fun r _ ↦
      (measurable_blockPi M.gamma x r).ennreal_toReal).const_mul c).const_mul τ)
    (((measurable_thirdFailureCount M L (L + g + 7) x l₀ S).const_mul e).const_mul τ)
    (hconv (m₁.trans hzero)) (hconv (m₂.trans hzero)) (hconv (m₃.trans (hmono hc₂)))
    (hconv (m₄.trans (hmono hc₁))) (hconv (m₅.trans (hmono hc₁))) (hconv (m₆.trans (hmono hc₃)))
    (hconv (m₇.trans (hmono hc₃))) (hconv (m₈.trans (hmono hc₃))) (hconv (m₉.trans hzero)))
  simp only [rateMajorant, mul_add]
  rfl

/-- **Steps 5f–5g**: the exponential moment of the exponent of the upper block bound, at all charges
at most `Q γ^{-1/2}`. The rate `δ` per scale is arbitrary; `L_h` depends on it, and `L` is large
depending on `L_h`. -/
theorem exists_exponent_moment (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (Q C₇ δ : ℝ), 0 ≤ Q → 0 ≤ C₇ → 0 < δ → ∀ g : ℕ,
      ∃ Lh L₀ : ℕ, 2 ≤ Lh ∧ ∀ L : ℕ, L₀ ≤ L → ∀ t C₅ c₈ : ℝ, 0 < t → t ≤ 1 → 1 ≤ C₅ → 0 ≤ c₈ →
        ∃ γ₀ : ℝ, 0 < γ₀ ∧
        ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M → γ ≤ γ₀ →
          ∀ (x : Vec d) (l₀ m : ℤ) (S : ℕ), l₀ + S * ((L + g + 7 : ℕ) : ℤ) ≤ m →
          ∀ τ : ℝ, 0 ≤ τ → τ ≤ Q * γ ^ (-(1 / 2) : ℝ) →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (τ * (C₇ * goodBlockRate M (qibCd d) m Lh L g t C₅ x l₀ S ω +
              c₈ * badBlockCount M (qibCd d) Lh L g t x l₀ S ω))) ∂M.P.toMeasure ≤
            ENNReal.ofReal (Real.exp (δ * ((L + g + 7 : ℕ) * (S + 2)) + C₀)) := by
  obtain ⟨K, C, Ch₁, γ₁, hK, hC, -, hγ₁, h₁⟩ := exists_exponent_le d hd cstar hcstar
  obtain ⟨C₀, Ch₂, hC₀, h₂⟩ := exists_rateMajorant_moment d hd cstar hcstar
  have hK0 := zero_le_one.trans hK
  have hC0 := zero_lt_one.trans_le hC
  refine ⟨C₀, hC₀, fun Q C₇ δ hQ hC₇ hδ g ↦ ?_⟩
  obtain ⟨ε₀, hε₀, h₂⟩ := h₂ Q C₇ (C₇ * K) (δ / 2) hQ hC₇ (by positivity) (half_pos hδ)
  let ε := min (1 / 2) ε₀
  have hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨lt_min (by norm_num) hε₀, min_le_left _ _⟩
  let Lh := max 2 ⌈max Ch₁ Ch₂ * |Real.log ε|⌉₊
  have hLh : max Ch₁ Ch₂ * |Real.log ε| ≤ Lh :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  have hLh₁ : Ch₁ * |Real.log ε| ≤ Lh :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)).trans hLh
  have hLh₂ : Ch₂ * |Real.log ε| ≤ Lh :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)).trans hLh
  obtain ⟨L₀, h₂⟩ := h₂ ε hε (min_le_right _ _) g Lh hLh₂
  refine ⟨Lh, L₀, le_max_left _ _, fun L hL t C₅ c₈ ht ht₁ hC₅ hc₈ ↦ ?_⟩
  have hC₅0 := zero_le_one.trans hC₅
  obtain ⟨γ₂, hγ₂, h₂⟩ := h₂ L hL (C₇ * K * C₅ + 3 * (c₈ / t)) c₈ (by positivity) hc₈
  obtain ⟨γ₃, hγ₃, h₃⟩ := exists_logTerm_small (D := C₇ * K + 65 * (C₇ * K * C₅)) (Q := Q)
    (by positivity) hQ (half_pos hδ)
  refine ⟨min (min γ₁ (ε / C)) (min γ₂ γ₃), lt_min (lt_min hγ₁ (div_pos hε.1 hC0))
    (lt_min hγ₂ hγ₃), fun γ M hM hR hγ x l₀ m S hm τ hτ hτQ ↦ ?_⟩
  have hγ0 : 0 < γ := hM.1 ▸ M.shellPrefix.gamma_pos
  obtain ⟨hl₁, hl₂⟩ := h₃ γ τ hγ0 (hγ.trans ((min_le_right _ _).trans (min_le_right _ _))) hτ hτQ
  have hl0 : 0 ≤ logTerm γ := mul_nonneg hγ0.le (by positivity)
  have hm₁ := h₂ γ M hM hR (hγ.trans ((min_le_right _ _).trans (min_le_left _ _))) x l₀ S τ hτ hτQ
  let N : ℝ := (L + g + 7 : ℕ) * (S + 2)
  have hP1 : (1 : ℝ) ≤ (L + g + 7 : ℕ) := by exact_mod_cast (by lia : 1 ≤ L + g + 7)
  have hSN : (S : ℝ) ≤ N := by
    have h₄ : (S : ℝ) + 2 ≤ N := le_mul_of_one_le_left (by positivity) hP1
    linarith only [h₄]
  have hN : 0 ≤ N := by positivity
  let W := ∑ r ∈ Finset.Ioc l₀ (l₀ + S * ((L + g + 7 : ℕ) : ℤ)),
    blockWeight (L + g + 7) l₀ (g + 3 + Lh : ℕ) r
  have hWN : W ≤ N := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun r _ ↦ (blockWeight_mem _ _ _ r).2).trans ?_
    rw [Int.card_Ioc, add_sub_cancel_left, nsmul_eq_mul, mul_one,
      show (S : ℤ) * ((L + g + 7 : ℕ) : ℤ) = ((S * (L + g + 7) : ℕ) : ℤ) by push_cast; rfl,
      Int.toNat_natCast, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_two) (zero_le_one.trans hP1)
  have hdet : τ * (C₇ * K * (logTerm γ * W) + C₇ * K * C₅ * (S * logTerm γ ^ 2)) ≤ δ / 2 * N := by
    have h₅ : S * logTerm γ ^ 2 ≤ 65 * (logTerm γ * N) := by
      calc S * logTerm γ ^ 2 = logTerm γ * (logTerm γ * S) := by ring
        _ ≤ 65 * (logTerm γ * N) := by gcongr
    calc _ ≤ τ * (C₇ * K * (logTerm γ * N) + C₇ * K * C₅ * (65 * (logTerm γ * N))) := by gcongr
      _ = τ * ((C₇ * K + 65 * (C₇ * K * C₅)) * logTerm γ) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hl₂ hN
  have hae := h₁ γ M hM hR (hγ.trans ((min_le_left _ _).trans (min_le_left _ _))) ε hε
    (hγ.trans ((min_le_left _ _).trans (min_le_right _ _))) Lh (le_max_left _ _) hLh₁ x
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (δ / 2 * N)) * ENNReal.ofReal (Real.exp (τ *
          rateMajorant M C₇ (C₇ * K) (C₇ * K * C₅ + 3 * (c₈ / t)) c₈ L g Lh x l₀ S ω))
            ∂M.P.toMeasure := by
        refine lintegral_mono_ae (hae.mono fun ω hω ↦ ?_)
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have h₆ := mul_le_mul_of_nonneg_left (hω L g t C₅ C₇ c₈ ht ht₁ hC₅ hC₇ hc₈ l₀ m S hm) hτ
        rw [show M.gamma = γ from hM.1] at h₆
        refine (h₆.trans_eq (mul_add _ _ _)).trans ?_
        rw [add_comm]
        exact add_le_add_left hdet _
    _ = ENNReal.ofReal (Real.exp (δ / 2 * N)) * ∫⁻ ω, ENNReal.ofReal (Real.exp (τ *
          rateMajorant M C₇ (C₇ * K) (C₇ * K * C₅ + 3 * (c₈ / t)) c₈ L g Lh x l₀ S ω))
            ∂M.P.toMeasure := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (δ / 2 * N)) * ENNReal.ofReal (Real.exp (δ / 2 * N + C₀)) :=
        mul_le_mul_right hm₁ _
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2
        ring

end QuenchedIntermittency.OrderMoment
