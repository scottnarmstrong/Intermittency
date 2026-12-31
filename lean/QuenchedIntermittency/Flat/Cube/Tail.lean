module

public import AnomalousScaling.Frozen.Defs.IsRotationInvariant
public import AnomalousScaling.Frozen.Defs.IsShellModel
public import AnomalousScaling.Frozen.Defs.coeffField
public import AnomalousScaling.Frozen.Defs.sigmaBar
public import AnomalousScaling.Prelim.Defs.Error
import AnomalousScaling.Prelim.HomogModel.ErrorBounds

/-! # The tail of the homogenization error (`07-flat.tex:26`)

`ℙ[𝓔_{1/16}(D; a_0, σ̄_0) > τ] ≤ 2e·exp(-τ²/(C γ))` for `τ ∈ [0, 1]`, uniformly in the viscosity.
The error is split by AZ Lemma 5.2(a) into a `Γ_2` part of size `C√γ` and a `Γ_{1/2}` part of size
`exp(-1/(Cγ))`; the tail bounds are the definition of `O_{Γ_σ}` (ABK (A.3)–(A.5) is not needed
beyond it). -/

public section

namespace QuenchedIntermittency

open MeasureTheory Homogenization Homogenization.IndependentSums
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3
open AnomalousScaling

variable {d : ℕ}

/-- The tail of an `O_{Γ_σ}(A)` variable at every level `s ≥ 0`, with the factor `e` which makes
it valid below the level `A`. -/
private theorem qiflatcube_gamma_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ A s : ℝ} {X : Ω → ℝ} (hσ : 0 < σ) (hA : 0 < A) (hs : 0 ≤ s)
    (hX : IsBigOWith μ (gammaSigma σ) X A) :
    μ {ω | s < X ω} ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-((s / A) ^ σ))) := by
  have hsA : 0 ≤ s / A := div_nonneg hs hA.le
  by_cases h1 : 1 ≤ s / A
  · have h := hX h1
    rw [show A * (s / A) = s by field_simp, gammaSigma_apply, ← Real.exp_neg] at h
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal
      (h.trans (le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp zero_le_one)))
  · refine prob_le_one.trans ?_
    rw [← Real.exp_add, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
    have := Real.rpow_le_one hsA (le_of_not_ge h1) hσ.le
    linarith

/-- The two tails of AZ Lemma 5.2(a) at the index `1/16` give a Gaussian bound for the error
exceeding a level `τ ≤ 1`, uniformly in the viscosity. -/
theorem qiflatcube_error_tail (d : ℕ) [NeZero d] (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C γ₀ : ℝ, 1 ≤ C ∧ 0 < γ₀ ∧
      ∀ (γ : ℝ) (M : ABKModel d), IsShellModel M γ cstar → IsRotationInvariant M →
        0 < γ → γ ≤ γ₀ → ∀ (ν : {v : ℝ // 0 < v}) (τ : ℝ), 0 ≤ τ → τ ≤ 1 →
          M.P.toMeasure {ω | τ < homogErrorS (1 / 16) 1 0 0 (coeffField ν.1 0 ω)
              (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)} ≤
            ENNReal.ofReal (2 * Real.exp 1 * Real.exp (-(τ ^ 2 / (1024 * C ^ 2 * γ)))) := by
  obtain ⟨C, γ₀, hC, hγ₀, H⟩ := Prelim.homogErrorS_tail_and_moment d cstar hcstar
  refine ⟨C, min γ₀ (1 / 128), hC, lt_min hγ₀.1 (by norm_num),
    fun γ M hM hrot hγ hle ν τ hτ hτ1 ↦ ?_⟩
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have hs : (1 / 16 : ℝ) ∈ Set.Icc (8 * γ) 1 :=
    ⟨by linarith [hle.trans (min_le_right _ _)], by norm_num⟩
  obtain ⟨⟨Y, Z, -, -, hdom, hY, hZ⟩, -⟩ :=
    H γ { M with nu := ν.1, nu_pos := ν.2 } hM hrot (hle.trans (min_le_left _ _)) 0 (1 / 16) hs
      1 (one_mem _) 0
  set P := M.P.toMeasure with hP
  have hτ2 : 0 ≤ τ / 2 := by positivity
  set R := τ ^ 2 / (1024 * C ^ 2 * γ) with hR
  have hY' : P {ω | τ / 2 < Y ω} ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-R)) := by
    have hA : 0 < C * (1 / 16 : ℝ)⁻¹ * Real.sqrt γ :=
      mul_pos (by positivity) (Real.sqrt_pos.2 hγ)
    refine (qiflatcube_gamma_tail two_pos hA hτ2 hY).trans_eq ?_
    rw [Real.rpow_two, div_pow, mul_pow, Real.sq_sqrt hγ.le, hR]
    congr 4
    field_simp
    ring
  have hZ' : P {ω | τ / 2 < Z ω} ≤ ENNReal.ofReal (Real.exp 1 * Real.exp (-R)) := by
    refine (qiflatcube_gamma_tail one_half_pos (Real.exp_pos _) hτ2 hZ).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
        (Real.exp_pos _).le))
    have hx : 0 ≤ 1 / (2 * C * γ) := by positivity
    have heq : (τ / 2 / Real.exp (-1 / (C * γ))) ^ (1 / 2 : ℝ) =
        Real.sqrt (τ / 2) * Real.exp (1 / (2 * C * γ)) := by
      rw [neg_div, Real.exp_neg, div_inv_eq_mul, ← Real.sqrt_eq_rpow, Real.sqrt_mul hτ2,
        ← Real.exp_half]
      congr 2
      field_simp
    have hroot : τ / 2 ≤ Real.sqrt (τ / 2) :=
      Real.le_sqrt_of_sq_le (pow_le_of_le_one hτ2 (by linarith) two_ne_zero)
    have hexp : 1 / (2 * C * γ) ≤ Real.exp (1 / (2 * C * γ)) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    rw [heq]
    refine le_trans ?_ (mul_le_mul hroot hexp hx (Real.sqrt_nonneg _))
    rw [hR, show τ / 2 * (1 / (2 * C * γ)) = τ / (4 * C * γ) by ring]
    refine div_le_div₀ hτ (pow_le_of_le_one hτ hτ1 two_ne_zero) (by positivity)
      (mul_le_mul_of_nonneg_right ?_ hγ.le)
    nlinarith
  calc P {ω | τ < homogErrorS (1 / 16) 1 0 0 (coeffField ν.1 0 ω)
          (sigmaBar { M with nu := ν.1, nu_pos := ν.2 } 0)}
      ≤ P ({ω | τ / 2 < Y ω} ∪ {ω | τ / 2 < Z ω}) := by
        refine measure_mono_ae ?_
        filter_upwards [hdom] with ω hω h
        by_contra hn
        rw [Set.mem_union, not_or] at hn
        have h1 : Y ω ≤ τ / 2 := le_of_not_gt hn.1
        have h2 : Z ω ≤ τ / 2 := le_of_not_gt hn.2
        exact absurd (lt_of_lt_of_le h (hω.trans (add_le_add h1 h2))) (by linarith)
    _ ≤ P {ω | τ / 2 < Y ω} + P {ω | τ / 2 < Z ω} := measure_union_le _ _
    _ ≤ _ := by
        refine (add_le_add hY' hZ').trans_eq ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end QuenchedIntermittency
