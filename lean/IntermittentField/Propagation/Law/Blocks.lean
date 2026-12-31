module

public import IntermittentField.Propagation.Semigroup.Norm
public import IntermittentField.Frozen.Defs.profile
public import AnomalousScaling.Frozen.Defs.molecularRatio
import IntermittentField.Propagation.Law.Chain
import IntermittentField.Propagation.Law.Scales
import IntermittentField.Heights.Profile
import IntermittentField.Ceiling.Basic.Molecular
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Step 2: the sum over the blocks (`04:171`–`04:179`)

`s_k = m₀ + k h`, `τ_k = log (S_m / S_{s_k})`, `m = s_K`. By the increments of `log S` over a block
(`pglaw_increment`), the number of blocks is `K ≤ (1 + R) τ₀ / (γ h log 3)`; with the one-step
estimate `ε = e γ` at every block, `pglaw_chain` gives
`|∫ f dμ_m - ∫ 𝒫_{τ₀} f dμ_{m₀}| ≤ C (1 + R) T ‖f‖* (e / h + (γ h log 3)^{1/2})`. -/

public section

open MeasureTheory Homogenization AnomalousScaling
open scoped NNReal ENNReal Matrix.Norms.Elementwise

namespace IntermittentField

variable {d : ℕ}

/-- **The sum over the blocks** (`e.prop.sum`), for probability measures `μ s` (`s ∈ ℤ`) satisfying the
one-step estimate with error `e γ` along `s_k = m₀ + k h`, `0 ≤ k < K`. -/
theorem pglaw_blocks (d : ℕ) (hd : 2 ≤ d) (T : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N r : ℕ}, N ≤ 2 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {G : ℝ≥0 → Ω → Mat d} (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
        {cstar γ ν R : ℝ}, (0 < cstar ∧ cstar ≤ 3 / 2) → (0 < γ ∧ γ ≤ 1 / 4) → 0 ≤ ν →
        ∀ {h m₀ : ℤ}, 0 < h → ∀ K : ℕ,
        ∀ (μ : ℤ → Measure (Fin N → Fin r → Mat d)) [∀ s, IsProbabilityMeasure (μ s)],
        molecularRatio ν γ cstar m₀ ≤ R →
        Real.log (profile ν γ cstar ((m₀ + (K : ℤ) * h : ℤ) : ℝ) / profile ν γ cstar (m₀ : ℝ)) ≤ T →
        ∀ e : ℝ, 0 ≤ e →
        (∀ j < K, ∀ g : (Fin N → Fin r → Mat d) → ℝ, ContDiff ℝ 4 g → pgsemiNorm g ≠ ∞ →
          |∫ x, g x ∂μ (m₀ + ((j + 1 : ℕ) : ℤ) * h) - ∫ x, g x ∂μ (m₀ + (j : ℤ) * h) -
            (Real.log (profile ν γ cstar ((m₀ + ((j + 1 : ℕ) : ℤ) * h : ℤ) : ℝ)) -
              Real.log (profile ν γ cstar ((m₀ + (j : ℤ) * h : ℤ) : ℝ))) *
                ∫ x, pgsemiL g x ∂μ (m₀ + (j : ℤ) * h)| ≤ e * γ * (pgsemiNorm g).toReal) →
        ∀ {f : (Fin N → Fin r → Mat d) → ℝ}, ContDiff ℝ 4 f → pgsemiNorm f ≠ ∞ →
          |∫ x, f x ∂μ (m₀ + (K : ℤ) * h) - ∫ x, pgsemiP hG
              (Real.log (profile ν γ cstar ((m₀ + (K : ℤ) * h : ℤ) : ℝ) / profile ν γ cstar (m₀ : ℝ))).toNNReal
                f x ∂μ m₀| ≤
            C * (1 + R) * T * (pgsemiNorm f).toReal * (e / h + Real.sqrt (γ * h * Real.log 3)) := by
  obtain ⟨C, hC, H⟩ := pglaw_chain d hd T
  refine ⟨C, hC, ?_⟩
  intro N r hN Ω _ P _ G hG cstar γ ν R hc hγ hν h m₀ hh K μ _ hR hT e he hstep f hf hn
  let s : ℕ → ℤ := fun k ↦ m₀ + (k : ℤ) * h
  let L : ℤ → ℝ := fun x ↦ Real.log (profile ν γ cstar (x : ℝ))
  have hp := profile_pos (ν := ν) hγ.1 hc.1
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact le_trans Real.exp_one_lt_d9.le (by norm_num)
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hR0 : 0 ≤ R := (molecularRatio_nonneg ν hγ.1 hc.1 m₀).trans hR
  have hs_mono : ∀ {a b : ℕ}, a ≤ b → s a ≤ s b := fun {a b} hab ↦ by
    simp only [s]; have : (a : ℤ) ≤ b := by exact_mod_cast hab
    nlinarith
  have hL_mono : ∀ {a b : ℕ}, a ≤ b → L (s a) ≤ L (s b) := fun {a b} hab ↦ by
    have := (log_profile_sub_mem (ν := ν) hγ.1 hc.1 (x := (s a : ℝ)) (y := (s b : ℝ))
      (by exact_mod_cast hs_mono hab)).1
    simp only [L]; linarith
  have hsucc : ∀ j : ℕ, s (j + 1) = s j + h := fun j ↦ by simp only [s]; push_cast; ring
  have hinc := fun j : ℕ ↦ pglaw_increment hc hγ hν (s j) hh.le
  -- the real value of the increments
  have hτ_of : ∀ k ≤ K, ((L (s K) - L (s k)).toNNReal : ℝ) = L (s K) - L (s k) := fun k hk ↦
    Real.coe_toNNReal _ (sub_nonneg.2 (hL_mono hk))
  have hdiff : ∀ j < K, (((L (s K) - L (s j)).toNNReal : ℝ) - ((L (s K) - L (s (j + 1))).toNNReal : ℝ)) =
      L (s (j + 1)) - L (s j) := fun j hj ↦ by
    rw [hτ_of j hj.le, hτ_of (j + 1) hj]; ring
  have hγ0 := hγ.1
  have h0 : s 0 = m₀ := by simp [s]
  have hlogd : L (s K) - L m₀ =
      Real.log (profile ν γ cstar ((m₀ + (K : ℤ) * h : ℤ) : ℝ) / profile ν γ cstar (m₀ : ℝ)) := by
    simp only [L]; rw [Real.log_div (hp _).ne' (hp _).ne']
  have hmain := H hN hG (fun k ↦ μ (s k)) (fun k ↦ (L (s K) - L (s k)).toNNReal) K
    (fun j hj ↦ Real.toNNReal_le_toNNReal (by linarith [hL_mono (Nat.le_succ j)]))
    (by simp) (by
      rw [Real.toNNReal_le_iff_le_coe, h0, hlogd]
      exact hT)
    (e * γ) (γ * h * Real.log 3) (by positivity) (by positivity)
    (fun j hj ↦ by
      rw [hdiff j hj]
      have := (hinc j).2
      rw [← hsucc j] at this
      simpa [L] using this)
    (fun j hj g hg hgn ↦ by
      have := hstep j hj g hg hgn
      rw [← hdiff j hj] at this
      exact this) hf hn
  simp only [h0] at hmain
  rw [hlogd] at hmain
  refine hmain.trans ?_
  -- the number of blocks
  have hterm : ∀ j < K, γ * h * Real.log 3 / (1 + R) ≤ L (s (j + 1)) - L (s j) := fun j hj ↦ by
    have hj1 := (hinc j).1
    rw [← hsucc j] at hj1
    refine le_trans ?_ hj1
    refine div_le_div_of_nonneg_left (by positivity)
      (by linarith [molecularRatio_nonneg ν hγ0 hc.1 (s j)]) ?_
    have := pglaw_molecular_anti ν hγ0 hc.1 (hs_mono (Nat.zero_le j))
    rw [h0] at this
    linarith
  have hsum : ∑ j ∈ Finset.range K, (L (s (j + 1)) - L (s j)) = L (s K) - L m₀ := by
    rw [Finset.sum_range_sub (fun j ↦ L (s j)) K, h0]
  have hKρ : (K : ℝ) * (γ * h * Real.log 3) ≤ (1 + R) * T := by
    have h1 : (K : ℝ) * (γ * h * Real.log 3 / (1 + R)) ≤ L (s K) - L m₀ := by
      rw [← hsum]
      calc (K : ℝ) * (γ * h * Real.log 3 / (1 + R)) = ∑ _j ∈ Finset.range K, γ * h * Real.log 3 / (1 + R) := by
            simp
        _ ≤ _ := Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_range.1 hj)
    have h2 : L (s K) - L m₀ ≤ T := by rw [hlogd]; exact hT
    have h3 : (0 : ℝ) < 1 + R := by linarith
    calc (K : ℝ) * (γ * h * Real.log 3) = (K : ℝ) * (γ * h * Real.log 3 / (1 + R)) * (1 + R) := by
          field_simp
      _ ≤ (L (s K) - L m₀) * (1 + R) := mul_le_mul_of_nonneg_right h1 h3.le
      _ ≤ T * (1 + R) := mul_le_mul_of_nonneg_right h2 h3.le
      _ = _ := by ring
  have hρ0 : 0 < γ * h * Real.log 3 := by positivity
  have hKn : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hT0 : (0 : ℝ) ≤ (1 + R) * T := by positivity
  have hrpow : (γ * h * Real.log 3) ^ ((3 : ℝ) / 2) =
      (γ * h * Real.log 3) * Real.sqrt (γ * h * Real.log 3) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hρ0.le (by norm_num)]
    norm_num
  have hA : (K : ℝ) * γ ≤ (1 + R) * T / h := by
    rw [le_div_iff₀ hh']
    have : (K : ℝ) * γ * h ≤ K * (γ * h * Real.log 3) := by
      have := mul_le_mul_of_nonneg_left hlog3 (mul_nonneg hKn (mul_nonneg hγ0.le hh'.le))
      nlinarith
    linarith
  have hB : (K : ℝ) * (γ * h * Real.log 3) ^ ((3 : ℝ) / 2) ≤
      (1 + R) * T * Real.sqrt (γ * h * Real.log 3) := by
    rw [hrpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hKρ (Real.sqrt_nonneg _)
  have hn : 0 ≤ (pgsemiNorm f).toReal := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ C * (pgsemiNorm f).toReal := mul_nonneg hC.le hn
  calc (K : ℝ) * (C * (pgsemiNorm f).toReal * (e * γ + (γ * h * Real.log 3) ^ ((3 : ℝ) / 2))) =
      C * (pgsemiNorm f).toReal * (e * ((K : ℝ) * γ) + (K : ℝ) * (γ * h * Real.log 3) ^ ((3 : ℝ) / 2)) := by
        ring
    _ ≤ C * (pgsemiNorm f).toReal * (e * ((1 + R) * T / h) + (1 + R) * T * Real.sqrt (γ * h * Real.log 3)) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hA he) hB) hC0
    _ = _ := by ring

end IntermittentField
