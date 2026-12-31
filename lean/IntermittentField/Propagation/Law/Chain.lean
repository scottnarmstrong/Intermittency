module

public import IntermittentField.Propagation.Semigroup.Norm
import IntermittentField.Propagation.Law.Time
import IntermittentField.Propagation.Step.StatHyp
import IntermittentField.Propagation.Semigroup.Regularity
import IntermittentField.Propagation.Semigroup.SmallTime
import IntermittentField.Propagation.Semigroup.Law

/-! # The sum over the blocks (`04:176`–`04:180`, `e.prop.sum`)

Abstract form: probability measures `μ k` on the tuples (`k = 0, …, K`), times `τ k` decreasing from
`τ 0` to `τ K = 0`, and a one-step estimate at every block with the increment `ρ_j = τ j - τ (j+1)`.
With `f_k = 𝒫_{τ k} f` (`f_K = f`, `f_j = 𝒫_{ρ_j} f_{j+1}`), the telescoping sum gives
`|∫ f dμ K - ∫ 𝒫_{τ 0} f dμ 0| ≤ K C ‖f‖* (ε + ρ̄^{3/2})`.
-/

public section

open MeasureTheory Homogenization
open scoped NNReal ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- **The block sum** (`e.prop.sum`), abstract form. -/
theorem pglaw_chain (d : ℕ) (hd : 2 ≤ d) (T : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N r : ℕ}, N ≤ 2 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {G : ℝ≥0 → Ω → Mat d} (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
        (μ : ℕ → Measure (Fin N → Fin r → Mat d)) [∀ k, IsProbabilityMeasure (μ k)]
        (τ : ℕ → ℝ≥0) (K : ℕ), (∀ j < K, τ (j + 1) ≤ τ j) → τ K = 0 → τ 0 ≤ T →
        ∀ ε ρ : ℝ, 0 ≤ ε → 0 ≤ ρ → (∀ j < K, (τ j : ℝ) - τ (j + 1) ≤ ρ) →
        (∀ j < K, ∀ g : (Fin N → Fin r → Mat d) → ℝ, ContDiff ℝ 4 g → pgsemiNorm g ≠ ∞ →
          |∫ x, g x ∂μ (j + 1) - ∫ x, g x ∂μ j - ((τ j : ℝ) - τ (j + 1)) * ∫ x, pgsemiL g x ∂μ j| ≤
            ε * (pgsemiNorm g).toReal) →
        ∀ {f : (Fin N → Fin r → Mat d) → ℝ}, ContDiff ℝ 4 f → pgsemiNorm f ≠ ∞ →
          |∫ x, f x ∂μ K - ∫ x, pgsemiP hG (τ 0) f x ∂μ 0| ≤
            K * (C * (pgsemiNorm f).toReal * (ε + ρ ^ ((3 : ℝ) / 2))) := by
  obtain ⟨C₁, hC₁, H₁⟩ := pgsemi_sub_generator_le d hd T
  obtain ⟨C₃, hC₃, H₃⟩ := pgsemi_contDiff_norm_le d hd T
  refine ⟨C₃ * (1 + C₁), by positivity, ?_⟩
  intro N r hN Ω _ P _ G hG μ _ τ K hτ hτK hT ε ρ hε hρ0 hρ hstep f hf hn
  have hmono : ∀ j ≤ K, τ j ≤ T := fun j hj ↦ by
    refine le_trans ?_ hT
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (hτ j (by omega)).trans (ih (by omega))
  have hbd : ∀ W, |f W| ≤ (pgsemiNorm f).toReal := pgsemi_abs_le_norm hn
  have hfs : ∀ j ≤ K, ContDiff ℝ 4 (pgsemiP hG (τ j) f) ∧ pgsemiNorm (pgsemiP hG (τ j) f) ≠ ∞ ∧
      (pgsemiNorm (pgsemiP hG (τ j) f)).toReal ≤ C₃ * (pgsemiNorm f).toReal := fun j hj ↦ by
    obtain ⟨h1, h2⟩ := H₃ hN hG (τ j) (hmono j hj) hf hn
    have h3 : pgsemiNorm (pgsemiP hG (τ j) f) ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) h2
    refine ⟨h1, h3, ?_⟩
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hn) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₃.le] at this
  -- one block
  have hblock : ∀ j < K, |∫ x, pgsemiP hG (τ (j + 1)) f x ∂μ (j + 1) -
      ∫ x, pgsemiP hG (τ j) f x ∂μ j| ≤ C₃ * (1 + C₁) * (pgsemiNorm f).toReal * (ε + ρ ^ ((3 : ℝ) / 2)) := by
    intro j hj
    obtain ⟨hg, hgn, hgr⟩ := hfs (j + 1) hj
    set g := pgsemiP hG (τ (j + 1)) f with hgdef
    have hadd := pgsemi_add hd hG (τ j - τ (j + 1)) (τ (j + 1)) (pglaw_measurable hf.continuous) hbd
    rw [tsub_add_cancel_of_le (hτ j hj)] at hadd
    have hd' : ((τ j - τ (j + 1) : ℝ≥0) : ℝ) = (τ j : ℝ) - τ (j + 1) := NNReal.coe_sub (hτ j hj)
    have h1 := H₁ hN hG (τ j - τ (j + 1)) (tsub_le_self.trans (hmono j hj.le)) hg hgn
    rw [hd'] at h1
    set ρj : ℝ := (τ j : ℝ) - τ (j + 1) with hρj
    have hρ0' : 0 ≤ ρj := by rw [← hd']; exact NNReal.coe_nonneg _
    have hint : ∀ φ : (Fin N → Fin r → Mat d) → ℝ, Continuous φ → (∀ W, |φ W| ≤ (pgsemiNorm φ).toReal) →
        ∀ k, Integrable φ (μ k) := fun φ hφ hb k ↦
      Integrable.of_bound (pglaw_measurable hφ).aestronglyMeasurable _
        (Filter.Eventually.of_forall fun W ↦ by rw [Real.norm_eq_abs]; exact hb W)
    have hgb : ∀ W, |g W| ≤ (pgsemiNorm g).toReal := pgsemi_abs_le_norm hgn
    have hLb : ∀ W, |pgsemiL g W| ≤ _ := fun W ↦ (pgsemi_generator_le d).choose_spec.2 hN hgn W
    have hLi : ∀ k, Integrable (pgsemiL g) (μ k) := fun k ↦
      Integrable.of_bound (pglaw_measurable (pgsemiL_continuous hg)).aestronglyMeasurable _
        (Filter.Eventually.of_forall fun W ↦ by rw [Real.norm_eq_abs]; exact hLb W)
    have hfj : pgsemiP hG (τ j) f = pgsemiP hG (τ j - τ (j + 1)) g := hadd
    have hfjc : Continuous (pgsemiP hG (τ j) f) := (hfs j hj.le).1.continuous
    have hfjb := pgsemi_abs_le_norm (hfs j hj.le).2.1
    have hi1 := hint _ hfjc hfjb j
    have hi2 := hint g hg.continuous hgb j
    have key : ∫ x, g x ∂μ (j + 1) - ∫ x, pgsemiP hG (τ j) f x ∂μ j =
        (∫ x, g x ∂μ (j + 1) - ∫ x, g x ∂μ j - ρj * ∫ x, pgsemiL g x ∂μ j) -
          ∫ x, (pgsemiP hG (τ j) f x - g x - ρj * pgsemiL g x) ∂μ j := by
      rw [integral_sub (f := fun x ↦ pgsemiP hG (τ j) f x - g x) (g := fun x ↦ ρj * pgsemiL g x)
        (hi1.sub hi2) ((hLi j).const_mul _), integral_sub hi1 hi2, integral_const_mul]
      ring
    have h2 : |∫ x, (pgsemiP hG (τ j) f x - g x - ρj * pgsemiL g x) ∂μ j| ≤
        C₁ * (pgsemiNorm g).toReal * ρj ^ ((3 : ℝ) / 2) := by
      have := norm_integral_le_of_norm_le_const (μ := μ j)
        (f := fun x ↦ pgsemiP hG (τ j) f x - g x - ρj * pgsemiL g x)
        (C := C₁ * (pgsemiNorm g).toReal * ρj ^ ((3 : ℝ) / 2))
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, hfj]; exact h1 x)
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using this
    rw [key]
    refine (abs_sub _ _).trans ?_
    have h3 := hstep j hj g hg hgn
    have hn0 : 0 ≤ (pgsemiNorm f).toReal := ENNReal.toReal_nonneg
    have hg0 : 0 ≤ (pgsemiNorm g).toReal := ENNReal.toReal_nonneg
    have hρ32 : ρj ^ ((3 : ℝ) / 2) ≤ ρ ^ ((3 : ℝ) / 2) :=
      Real.rpow_le_rpow hρ0' (hρ j hj) (by norm_num)
    have h4 : C₁ * (pgsemiNorm g).toReal * ρj ^ ((3 : ℝ) / 2) ≤
        C₁ * (C₃ * (pgsemiNorm f).toReal) * ρ ^ ((3 : ℝ) / 2) := by
      have := mul_le_mul hgr hρ32 (Real.rpow_nonneg hρ0' _) (by positivity)
      calc _ = C₁ * ((pgsemiNorm g).toReal * ρj ^ ((3 : ℝ) / 2)) := by ring
        _ ≤ C₁ * (C₃ * (pgsemiNorm f).toReal * ρ ^ ((3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left this hC₁.le
        _ = _ := by ring
    have h5 : ε * (pgsemiNorm g).toReal ≤ ε * (C₃ * (pgsemiNorm f).toReal) :=
      mul_le_mul_of_nonneg_left hgr hε
    have e : C₃ * (1 + C₁) * (pgsemiNorm f).toReal * (ε + ρ ^ ((3 : ℝ) / 2)) =
        ε * (C₃ * (pgsemiNorm f).toReal) + C₁ * (C₃ * (pgsemiNorm f).toReal) * ρ ^ ((3 : ℝ) / 2) +
          C₃ * (pgsemiNorm f).toReal * ρ ^ ((3 : ℝ) / 2) + C₁ * C₃ * (pgsemiNorm f).toReal * ε := by
      ring
    have h6 : 0 ≤ C₃ * (pgsemiNorm f).toReal * ρ ^ ((3 : ℝ) / 2) +
        C₁ * C₃ * (pgsemiNorm f).toReal * ε := by positivity
    linarith
  -- telescoping
  have hsum : ∫ x, pgsemiP hG (τ K) f x ∂μ K - ∫ x, pgsemiP hG (τ 0) f x ∂μ 0 =
      ∑ j ∈ Finset.range K, (∫ x, pgsemiP hG (τ (j + 1)) f x ∂μ (j + 1) -
        ∫ x, pgsemiP hG (τ j) f x ∂μ j) :=
    (Finset.sum_range_sub (fun j ↦ ∫ x, pgsemiP hG (τ j) f x ∂μ j) K).symm
  rw [hτK, pglaw_semi_zero hd hG hN hf hn] at hsum
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j hj ↦ hblock j (Finset.mem_range.1 hj)).trans ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

end IntermittentField
