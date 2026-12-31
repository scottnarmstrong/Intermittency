module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-! # The tail of a Gaussian smoothing of a compactly supported function

`sections/07-pf-composition.tex:17-18` (`(e.pf.comp.tail)`): if `h` is bounded and vanishes outside
a ball and `Z` is standard Gaussian, then `E|h(y + σZ)|` decays like `(1+|y|)^{-(d+2)}`, uniformly
in `σ ≤ σ̄`. The paper uses a Gaussian tail; Markov's inequality with the moment of order `d + 2` of
`Z` gives a polynomial bound, which is integrable against `(1 + |y|)`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MatrixChaos

variable {d : ℕ}

/-- **Tail bound.** For `h` continuous, bounded by `B` and zero outside `B(0, R)`, there is `C` with
`E|h(y + σZ)| ≤ C (1+|y|)^{-(d+2)}` for all `y` and `0 ≤ σ ≤ σ̄`. -/
theorem exists_integral_norm_comp_gaussian_le {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Continuous h) {B R σ' : ℝ} (hB : ∀ x, ‖h x‖ ≤ B) (hR : ∀ x, R < ‖x‖ → h x = 0) :
    ∃ C : ℝ, ∀ σ : ℝ, 0 ≤ σ → σ ≤ σ' → ∀ y : EuclideanSpace ℝ (Fin d),
      ∫ z, ‖h (y + σ • z)‖ ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) ≤
        C * (1 + ‖y‖) ^ (-((d : ℝ) + 2)) := by
  set γ₀ := stdGaussian (EuclideanSpace ℝ (Fin d))
  set p : ℕ := d + 2
  have hp : (-((d : ℝ) + 2)) = -(p : ℝ) := by simp [p]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hmom : Integrable (fun z : EuclideanSpace ℝ (Fin d) => ‖z‖ ^ p) γ₀ :=
    ((IsGaussian.memLp_id γ₀ p (by simp)).integrable_norm_pow (by simp [p]))
  set m := ∫ z, ‖z‖ ^ p ∂γ₀
  set T := max (2 * R) 1
  refine ⟨B * ((1 + T) ^ p + 2 ^ p * (2 * σ') ^ p * m), fun σ hσ hσσ' y => ?_⟩
  have hint : Integrable (fun z => ‖h (y + σ • z)‖) γ₀ :=
    Integrable.of_bound (C := B) (by fun_prop) (ae_of_all _ fun z => by simpa using hB _)
  rw [hp, Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hy : 0 < (1 + ‖y‖) ^ p := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hy]
  by_cases hyT : ‖y‖ ≤ T
  · have hσ' : 0 ≤ σ' := hσ.trans hσσ'
    calc (∫ z, ‖h (y + σ • z)‖ ∂γ₀) * (1 + ‖y‖) ^ p ≤ B * (1 + T) ^ p := by
          refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) (by linarith) _)
            (by positivity) hB0
          calc _ ≤ ∫ _z, B ∂γ₀ := integral_mono hint (integrable_const _) fun z => hB _
            _ = B := by simp
      _ ≤ _ := by
          have : 0 ≤ B * (2 ^ p * (2 * σ') ^ p * m) := by
            have : 0 ≤ m := integral_nonneg fun _ => by positivity
            positivity
          nlinarith
  · rw [not_le] at hyT
    have hy2 : 2 * R < ‖y‖ := lt_of_le_of_lt (le_max_left _ _) hyT
    have hy1 : 1 < ‖y‖ := lt_of_le_of_lt (le_max_right _ _) hyT
    have hσ' : 0 ≤ σ' := hσ.trans hσσ'
    have hpt : ∀ z, ‖h (y + σ • z)‖ ≤ B * (2 * σ' * ‖z‖ / ‖y‖) ^ p := by
      intro z
      by_cases hz : R < ‖y + σ • z‖
      · rw [hR _ hz]; simp only [norm_zero]; exact mul_nonneg hB0 (by positivity)
      · rw [not_lt] at hz
        have h1 : ‖y‖ / 2 ≤ σ * ‖z‖ := by
          have := norm_sub_norm_le y (-(σ • z))
          have h2 : ‖y - -(σ • z)‖ = ‖y + σ • z‖ := by rw [sub_neg_eq_add]
          rw [h2, norm_neg, norm_smul, Real.norm_of_nonneg hσ] at this
          linarith
        have h3 : 1 ≤ 2 * σ' * ‖z‖ / ‖y‖ := by
          rw [le_div_iff₀ (by linarith)]
          have : σ * ‖z‖ ≤ σ' * ‖z‖ := mul_le_mul_of_nonneg_right hσσ' (norm_nonneg _)
          linarith
        calc ‖h (y + σ • z)‖ ≤ B := hB _
          _ = B * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (one_le_pow₀ h3) hB0
    have heq : (fun z : EuclideanSpace ℝ (Fin d) => B * (2 * σ' * ‖z‖ / ‖y‖) ^ p) =
        fun z => (B * (2 * σ' / ‖y‖) ^ p) * ‖z‖ ^ p := by
      funext z
      rw [show 2 * σ' * ‖z‖ / ‖y‖ = (2 * σ' / ‖y‖) * ‖z‖ by ring, mul_pow]; ring
    have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) => B * (2 * σ' * ‖z‖ / ‖y‖) ^ p) γ₀ := by
      rw [heq]; exact hmom.const_mul _
    have hbd : ∫ z, ‖h (y + σ • z)‖ ∂γ₀ ≤ B * (2 * σ' / ‖y‖) ^ p * m := by
      calc _ ≤ ∫ z, B * (2 * σ' * ‖z‖ / ‖y‖) ^ p ∂γ₀ := integral_mono hint hint2 hpt
        _ = _ := by rw [heq, integral_const_mul]
    have hm0 : 0 ≤ m := integral_nonneg fun _ => by positivity
    have hfin : (2 * σ' / ‖y‖) ^ p * (1 + ‖y‖) ^ p ≤ 2 ^ p * (2 * σ') ^ p := by
      rw [← mul_pow, ← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    calc (∫ z, ‖h (y + σ • z)‖ ∂γ₀) * (1 + ‖y‖) ^ p
        ≤ B * (2 * σ' / ‖y‖) ^ p * m * (1 + ‖y‖) ^ p := mul_le_mul_of_nonneg_right hbd hy.le
      _ = B * m * ((2 * σ' / ‖y‖) ^ p * (1 + ‖y‖) ^ p) := by ring
      _ ≤ B * m * (2 ^ p * (2 * σ') ^ p) :=
          mul_le_mul_of_nonneg_left hfin (mul_nonneg hB0 hm0)
      _ ≤ _ := by
          have : 0 ≤ B * (1 + T) ^ p := by positivity
          nlinarith

/-- A function bounded by `C (a + |y|) (1+|y|)^{-(d+2)}` is integrable. -/
theorem integrable_of_norm_le_tail {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f volume) {C a : ℝ} (hC : 0 ≤ C)
    (hle : ∀ y, ‖f y‖ ≤ C * ((a + ‖y‖) * (1 + ‖y‖) ^ (-((d : ℝ) + 2)))) : Integrable f := by
  have hi : Integrable (fun y : EuclideanSpace ℝ (Fin d) => (1 + ‖y‖) ^ (-((d : ℝ) + 1))) := by
    refine integrable_one_add_norm ?_
    simp
  refine (hi.const_mul (C * max a 1)).mono' hf (ae_of_all _ fun y => (hle y).trans ?_)
  have h1 : (0 : ℝ) < 1 + ‖y‖ := by positivity
  have h2 : (1 + ‖y‖) ^ (-((d : ℝ) + 1)) = (1 + ‖y‖) * (1 + ‖y‖) ^ (-((d : ℝ) + 2)) := by
    rw [show -((d : ℝ) + 1) = 1 + -((d : ℝ) + 2) by ring, Real.rpow_add h1, Real.rpow_one]
  have hw : 0 ≤ (1 + ‖y‖) ^ (-((d : ℝ) + 2)) := Real.rpow_nonneg h1.le _
  have : a + ‖y‖ ≤ max a 1 * (1 + ‖y‖) := by
    nlinarith [le_max_left a 1, le_max_right a 1, norm_nonneg y]
  rw [h2]
  calc C * ((a + ‖y‖) * (1 + ‖y‖) ^ (-((d : ℝ) + 2)))
      ≤ C * (max a 1 * (1 + ‖y‖) * (1 + ‖y‖) ^ (-((d : ℝ) + 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hw) hC
    _ = _ := by ring

end MatrixChaos
