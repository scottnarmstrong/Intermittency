module

public import AnomalousScaling.Model.Core.Model
public import Mathlib.Probability.Independence.Basic
public import QuenchedIntermittency.Ext.UpdB.OrderUpperMoment.ClippedRow
import AnomalousScaling.Ext.HighOrder.Count.ClippedMoments
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Exponential moments of weighted sums of clipped rows

Step 5f(e) of Section 11 (`sections/12-order.tex:250–258`), for independent columns `Y_ι ≤ U_ι + V_ι`
with an exponential moment of `U_ι` at the scale `C₀ ε γ` and an exponentially small stretched
exponential remainder `V_ι`. The rows of `Y_ι` have an exponential moment at every charge up to a
small multiple of `γ⁻¹`, and the rows of `Y_ι^{1/2}` at every charge `K γ^{-3/4}`.
-/

public section

open MeasureTheory ProbabilityTheory
open AnomalousScaling
open scoped ENNReal

namespace QuenchedIntermittency.OrderMoment

private theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith only [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The moments of the rows of the columns and of their square roots. -/
theorem exists_clippedRow_moment (C₀ c₁ : ℝ) (hC₀ : 1 ≤ C₀) (hc₁ : 0 < c₁) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ K : ℝ, 0 < K → ∃ γ₀ : ℝ, 0 < γ₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (γ ε : ℝ)
        (Y : ℤ → Ω → ℝ≥0∞), 0 < γ → γ ≤ γ₀ → 0 < ε → ε ≤ 1 → (∀ i, Measurable (Y i)) →
        (∀ b : ℤ, iIndepFun (fun i : ℤ ↦ Y (i * 3 + b)) μ) →
        (∀ i, ∃ U V : Ω → ℝ, Measurable U ∧ Measurable V ∧ (∀ ω, 0 ≤ U ω) ∧ (∀ ω, 0 ≤ V ω) ∧
          (∀ ω, (Y i ω).toReal ≤ U ω + V ω) ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (U ω / (C₀ * ε * γ))) ∂μ ≤ 2 ∧
          ∀ z : ℝ, 0 ≤ z → μ {ω | z < V ω} ≤
            ENNReal.ofReal (C₀ * Real.exp (-((z * Real.exp (c₁ / γ)) ^ (1 / 4 : ℝ))))) →
        (∀ᵐ ω ∂μ, ∀ r, ClippedRowSummable (1 / 1024) (fun i ↦ (Y i ω).toReal) r ∧
          ClippedRowSummable (1 / 1024 / 2) (fun i ↦ Real.sqrt (Y i ω).toReal) r) ∧
        ∀ (lo hi : ℤ) (I : Finset ℤ) (w : ℤ → ℝ) (t : ℝ), lo ≤ hi → I ⊆ Finset.Icc lo hi →
          (∀ r ∈ I, w r ∈ Set.Icc 0 1) → 0 ≤ t → t ≤ K * γ ^ (-(3 / 4) : ℝ) →
          (C * t * γ ≤ 1 → ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ r ∈ I, w r *
              clippedRow (1 / 1024) (fun i ↦ (Y i ω).toReal) r)) ∂μ ≤
            ENNReal.ofReal (Real.exp (C * (t * γ * ∑ r ∈ I, w r +
              (t * γ ^ 2 + γ ^ 10) * ((hi : ℝ) - lo + 1) + 1)))) ∧
          ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ r ∈ I, w r *
              clippedRow (1 / 1024 / 2) (fun i ↦ Real.sqrt (Y i ω).toReal) r)) ∂μ ≤
            ENNReal.ofReal (Real.exp (C * ((t * Real.sqrt (ε * γ) + t ^ 2 * (ε * γ)) * ∑ r ∈ I, w r +
              (t * γ ^ 2 + γ ^ 10) * ((hi : ℝ) - lo + 1) + 1))) := by
  have hC₀0 := zero_lt_one.trans_le hC₀
  obtain ⟨A, hA, h₁⟩ := pre_count_interval_clipped_moment (1 / 1024) (1 / 4) C₀ c₁
    (by norm_num) (by norm_num) hC₀0.le hc₁
  obtain ⟨B, hB, h₂⟩ := pre_count_interval_clipped_moment (1 / 1024 / 2) (1 / 2) C₀ (c₁ / 2)
    (by norm_num) (by norm_num) hC₀0.le (by positivity)
  have hA0 := zero_lt_one.trans_le hA
  have hB0 := zero_lt_one.trans_le hB
  let C := max A B * C₀
  have hAC : A * C₀ ≤ C := mul_le_mul_of_nonneg_right (le_max_left _ _) hC₀0.le
  have hBC : B * C₀ ≤ C := mul_le_mul_of_nonneg_right (le_max_right _ _) hC₀0.le
  have hA' : A ≤ C := (le_mul_of_one_le_right hA0.le hC₀).trans hAC
  have hB' : B ≤ C := (le_mul_of_one_le_right hB0.le hC₀).trans hBC
  refine ⟨C, hA.trans hA', fun K hK ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, h₁⟩ := h₁ K hK
  obtain ⟨γ₂, hγ₂, h₂⟩ := h₂ K hK
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  intro Ω _ μ _ γ ε Y hγ hγ₀ hε hε₁ hY hind hW
  choose U V hU hV hU0 hV0 hle hUm hVt using hW
  let σ := C₀ * ε * γ
  have hσ : 0 < σ := by positivity
  have hsq : Real.sqrt σ = Real.sqrt C₀ * Real.sqrt (ε * γ) := by
    rw [← Real.sqrt_mul hC₀0.le, ← mul_assoc]
  have hC₀s : Real.sqrt C₀ ≤ C₀ := Real.sqrt_le_self_iff.2 (.inr hC₀)
  have hind₁ (b : ℤ) : iIndepFun (fun i : ℤ ↦ fun ω ↦ (Y (i * 3 + b) ω).toReal) μ :=
    (hind b).comp (fun _ ↦ ENNReal.toReal) fun _ ↦ ENNReal.measurable_toReal
  have hind₂ (b : ℤ) : iIndepFun (fun i : ℤ ↦ fun ω ↦ Real.sqrt (Y (i * 3 + b) ω).toReal) μ :=
    (hind b).comp (fun _ y ↦ Real.sqrt y.toReal) fun _ ↦ ENNReal.measurable_toReal.sqrt
  have hUm₁ (i : ℤ) : ∫⁻ ω, ENNReal.ofReal (Real.exp ((U i ω / σ) ^ 1)) ∂μ ≤ 2 := by
    simpa only [pow_one] using hUm i
  have hUm₂ (i : ℤ) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp ((Real.sqrt (U i ω) / Real.sqrt σ) ^ 2)) ∂μ ≤ 2 := by
    refine (lintegral_congr fun ω ↦ ?_).trans_le (hUm i)
    rw [div_pow, Real.sq_sqrt (hU0 i ω), Real.sq_sqrt hσ.le]
  have hVt₂ (i : ℤ) (z : ℝ) (hz : 0 ≤ z) : μ {ω | z < Real.sqrt (V i ω)} ≤
      ENNReal.ofReal (C₀ * Real.exp (-((z * Real.exp (c₁ / 2 / γ)) ^ (1 / 2 : ℝ)))) := by
    have e : {ω | z < Real.sqrt (V i ω)} = {ω | z ^ 2 < V i ω} :=
      Set.ext fun ω ↦ Real.lt_sqrt hz
    rw [e]
    refine (hVt i (z ^ 2) (sq_nonneg z)).trans_eq ?_
    have e₂ : z ^ 2 * Real.exp (c₁ / γ) = (z * Real.exp (c₁ / 2 / γ)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    rw [e₂, ← Real.rpow_natCast_mul (by positivity)]
    norm_num
  have hle₂ (i : ℤ) (ω : Ω) :
      Real.sqrt (Y i ω).toReal ≤ Real.sqrt (U i ω) + Real.sqrt (V i ω) :=
    (Real.sqrt_le_sqrt (hle i ω)).trans (sqrt_add_le_sqrt_add_sqrt (hU0 i ω) (hV0 i ω))
  have hs₁ := ae_clippedRowSummable (a := 1 / 1024) (by norm_num) (by norm_num) hC₀0.le hc₁ hγ hσ
    (.inl rfl) hU hV (fun i ω ↦ ENNReal.toReal_nonneg (a := Y i ω)) hU0 hV0 hle hUm₁ hVt
  have hs₂ := ae_clippedRowSummable (a := 1 / 1024 / 2) (by norm_num) (by norm_num) hC₀0.le
    (half_pos hc₁) hγ (Real.sqrt_pos.2 hσ) (.inr rfl) (fun i ↦ (hU i).sqrt) (fun i ↦ (hV i).sqrt)
    (fun i ω ↦ Real.sqrt_nonneg (Y i ω).toReal) (fun _ _ ↦ Real.sqrt_nonneg _)
    (fun _ _ ↦ Real.sqrt_nonneg _) hle₂ hUm₂ hVt₂
  have hs := hs₁.and hs₂
  refine ⟨hs.mono fun ω hω r ↦ ⟨hω.1 r, hω.2 r⟩, ?_⟩
  intro lo hi I w t hlo hI hw ht htK
  have hW : 0 ≤ ∑ r ∈ I, w r := Finset.sum_nonneg fun r hr ↦ (hw r hr).1
  have hlen : 0 ≤ (hi : ℝ) - lo + 1 := by
    have : (lo : ℝ) ≤ hi := by exact_mod_cast hlo
    linarith only [this]
  have hE : 0 ≤ (t * γ ^ 2 + γ ^ 10) * ((hi : ℝ) - lo + 1) := by positivity
  have final {D a b : ℝ} (hD : 0 ≤ D) (hDC : D ≤ C) (hab : D * a ≤ C * b) :
      D * (a + (t * γ ^ 2 + γ ^ 10) * ((hi : ℝ) - lo + 1) + 1) ≤
        C * (b + (t * γ ^ 2 + γ ^ 10) * ((hi : ℝ) - lo + 1) + 1) := by
    have h3 := mul_le_mul_of_nonneg_right hDC (add_nonneg hE zero_le_one)
    linarith only [hab, h3]
  constructor
  · intro hCt
    have h3 := h₁ μ γ t σ 1 lo hi I w (fun i ω ↦ (Y i ω).toReal) U V hγ
      (hγ₀.trans (min_le_left _ _)) ht htK hσ (.inr ⟨rfl, by
        refine le_trans ?_ hCt
        calc A * t * (C₀ * ε * γ) = A * C₀ * t * γ * ε := by ring
          _ ≤ A * C₀ * t * γ := mul_le_of_le_one_right (by positivity) hε₁
          _ ≤ _ := by gcongr⟩) hlo hI hw (fun i ↦ (hY i).ennreal_toReal) hU hV
      (fun _ _ ↦ ENNReal.toReal_nonneg) hU0 hV0 hle hind₁ hUm₁ hVt
    refine le_trans (lintegral_mono_ae (hs₁.mono fun ω hω ↦ ?_)) (h3.trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (final hA0.le hA' ?_))))
    · rw [sum_mul_clippedRow _ _ _ _ fun r _ ↦ hω r]
    · rw [ite_eq_right (by norm_num), add_zero]
      calc A * (t * (C₀ * ε * γ) * ∑ r ∈ I, w r) = A * C₀ * (t * γ * ∑ r ∈ I, w r) * ε := by ring
        _ ≤ A * C₀ * (t * γ * ∑ r ∈ I, w r) := mul_le_of_le_one_right (by positivity) hε₁
        _ ≤ _ := by gcongr
  · have h3 := h₂ μ γ t (Real.sqrt σ) 2 lo hi I w (fun i ω ↦ Real.sqrt (Y i ω).toReal)
      (fun i ω ↦ Real.sqrt (U i ω)) (fun i ω ↦ Real.sqrt (V i ω)) hγ
      (hγ₀.trans (min_le_right _ _)) ht htK (Real.sqrt_pos.2 hσ) (.inl rfl) hlo hI hw
      (fun i ↦ (hY i).ennreal_toReal.sqrt) (fun i ↦ (hU i).sqrt) (fun i ↦ (hV i).sqrt)
      (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _)
      hle₂ hind₂ hUm₂ hVt₂
    refine le_trans (lintegral_mono_ae (hs₂.mono fun ω hω ↦ ?_)) (h3.trans
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (final hB0.le hB' ?_))))
    · rw [sum_mul_clippedRow _ _ _ _ fun r _ ↦ hω r]
    · rw [ite_eq_left rfl, mul_pow, Real.sq_sqrt hσ.le, hsq]
      have h4 : t * (Real.sqrt C₀ * Real.sqrt (ε * γ)) + t ^ 2 * (C₀ * ε * γ) ≤
          C₀ * (t * Real.sqrt (ε * γ) + t ^ 2 * (ε * γ)) := by
        have := mul_le_mul_of_nonneg_right hC₀s (mul_nonneg ht (Real.sqrt_nonneg (ε * γ)))
        linarith only [this]
      calc _ ≤ B * (C₀ * (t * Real.sqrt (ε * γ) + t ^ 2 * (ε * γ)) * ∑ r ∈ I, w r) := by gcongr
        _ = B * C₀ * ((t * Real.sqrt (ε * γ) + t ^ 2 * (ε * γ)) * ∑ r ∈ I, w r) := by ring
        _ ≤ _ := by gcongr

end QuenchedIntermittency.OrderMoment
