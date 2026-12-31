module

public import IntermittentField.Propagation.Semigroup.Basic
import IntermittentField.Propagation.Law.Chain
import IntermittentField.Propagation.Law.Time
import IntermittentField.Propagation.Semigroup.Law
import IntermittentField.Propagation.Semigroup.Norm
import IntermittentField.Propagation.Semigroup.Regularity

/-! # The Brownian semigroup on long time intervals (Lemma 10.9, Step 1)

Source: `sections/10b-heights.tex:96-98`. *The intermittent field* bounds the weighted norm of
`𝒫_u f` for `u` in a bounded interval. By the semigroup property the bound is `C e^{Cu}` for every
`u ≥ 0`, and the sum over the blocks of the one-step estimate has the error
`K C e^{C τ₀} ‖f‖* (ε + ρ^{3/2})`, with `K` the number of blocks. -/

public section

open MeasureTheory Homogenization IntermittentField
open scoped NNReal ENNReal Matrix.Norms.Elementwise

namespace ScalarMultifractal.Typical.Fluctuations

/-- **The norm of `𝒫_u f` for every `u ≥ 0`**, `‖𝒫_u f‖* ≤ C e^{Cu} ‖f‖*`. -/
theorem semigroup_norm_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N r : ℕ}, N ≤ 2 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {G : ℝ≥0 → Ω → Mat d} (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2)) (u : ℝ≥0),
          ∀ {f : (Fin N → Fin r → Mat d) → ℝ}, ContDiff ℝ 4 f → pgsemiNorm f ≠ ∞ →
            ContDiff ℝ 4 (pgsemiP hG u f) ∧ pgsemiNorm (pgsemiP hG u f) ≠ ∞ ∧
              (pgsemiNorm (pgsemiP hG u f)).toReal ≤ C * Real.exp (C * u) *
                (pgsemiNorm f).toReal := by
  obtain ⟨C₁, hC₁, H⟩ := pgsemi_contDiff_norm_le d hd 1
  set A : ℝ := 1 + C₁
  have hA : 1 ≤ A := by simp only [A]; linarith
  have hl : 0 ≤ Real.log A := Real.log_nonneg hA
  refine ⟨A + Real.log A, by positivity, fun {N r} hN Ω _ P _ G hG u f hf hn ↦ ?_⟩
  have key (k : ℕ) : ∀ u : ℝ≥0, u ≤ k → ContDiff ℝ 4 (pgsemiP hG u f) ∧
    pgsemiNorm (pgsemiP hG u f) ≠ ∞ ∧
      (pgsemiNorm (pgsemiP hG u f)).toReal ≤ A ^ k * (pgsemiNorm f).toReal := by
    have step {g : (Fin N → Fin r → Mat d) → ℝ} (hg : ContDiff ℝ 4 g) (hgn : pgsemiNorm g ≠ ∞)
      {v : ℝ≥0} (hv : v ≤ 1) :
        ContDiff ℝ 4 (pgsemiP hG v g) ∧ pgsemiNorm (pgsemiP hG v g) ≠ ∞ ∧
          (pgsemiNorm (pgsemiP hG v g)).toReal ≤ A * (pgsemiNorm g).toReal := by
      obtain ⟨h1, h2⟩ := H hN hG v hv hg hgn
      have ht : ENNReal.ofReal C₁ * pgsemiNorm g ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgn
      have h3 := ENNReal.toReal_mono ht h2
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁.le] at h3
      exact ⟨h1, ne_top_of_le_ne_top ht h2,
        h3.trans (mul_le_mul_of_nonneg_right (by simp [A]) ENNReal.toReal_nonneg)⟩
    induction k with
    | zero =>
      intro u hu
      have hu0 : u = 0 := by simpa using hu
      rw [hu0, pglaw_semi_zero hd hG hN hf hn]
      simp [hf, hn]
    | succ k ih =>
      intro u hu
      have h1 : u - min u 1 ≤ k := by
        rcases le_total u 1 with h | h
        · simp [h]
        · rw [min_eq_right h]; exact tsub_le_iff_right.2 (by exact_mod_cast hu)
      obtain ⟨a1, a2, a3⟩ := ih _ h1
      have hadd := pgsemi_add hd hG (min u 1) (u - min u 1) (pglaw_measurable hf.continuous)
        (pgsemi_abs_le_norm hn)
      rw [add_tsub_cancel_of_le (min_le_left u 1)] at hadd
      rw [hadd]
      obtain ⟨b1, b2, b3⟩ := step a1 a2 (min_le_right u 1)
      refine ⟨b1, b2, b3.trans ((mul_le_mul_of_nonneg_left a3 (by linarith)).trans_eq ?_)⟩
      ring
  obtain ⟨h1, h2, h3⟩ := key ⌈u⌉₊ u (Nat.le_ceil u)
  refine ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)⟩
  have hc : (⌈u⌉₊ : ℝ) ≤ u + 1 := by exact_mod_cast (Nat.ceil_lt_add_one (zero_le (a := u))).le
  calc A ^ ⌈u⌉₊ = Real.exp (Real.log A * ⌈u⌉₊) := by
        rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by linarith)]
    _ ≤ Real.exp (Real.log A + (A + Real.log A) * u) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_left hc hl,
          mul_nonneg (by linarith : (0 : ℝ) ≤ A) (NNReal.coe_nonneg u)]
    _ = A * Real.exp ((A + Real.log A) * u) := by rw [Real.exp_add, Real.exp_log (by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- **Continuity in time for every time**: `|𝒫_{u+δ} f - 𝒫_u f| ≤ C e^{Cu} ‖f‖* δ` for
`0 ≤ δ ≤ 1`. -/
theorem semigroup_time_le (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N r : ℕ}, N ≤ 2 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {G : ℝ≥0 → Ω → Mat d} (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
          (u δ : ℝ≥0), δ ≤ 1 →
          ∀ {f : (Fin N → Fin r → Mat d) → ℝ}, ContDiff ℝ 4 f → pgsemiNorm f ≠ ∞ → ∀ V,
            |pgsemiP hG (δ + u) f V - pgsemiP hG u f V| ≤ C * Real.exp (C * u) *
              (pgsemiNorm f).toReal * δ := by
  obtain ⟨C₁, hC₁, H₁⟩ := semigroup_norm_le d hd
  obtain ⟨C₂, hC₂, H₂⟩ := pglaw_semi_time d hd 1
  refine ⟨C₁ + 2 * C₂ * C₁, by positivity, fun {N r} hN Ω _ P _ G hG u δ hδ f hf hn V ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := H₁ hN hG u hf hn
  have h4 := H₂ hN hG 0 δ zero_le hδ h1 h2 V
  rw [pglaw_semi_zero hd hG hN h1 h2, NNReal.coe_zero, sub_zero] at h4
  rw [pgsemi_add hd hG δ u (pglaw_measurable hf.continuous) (pgsemi_abs_le_norm hn)]
  have hδ' : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ
  have h5 : (δ : ℝ) ^ ((3 : ℝ) / 2) ≤ δ := by
    conv_rhs => rw [← Real.rpow_one (δ : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_ge' (NNReal.coe_nonneg δ) hδ' zero_le_one (by norm_num)
  have hn0 : 0 ≤ (pgsemiNorm f).toReal := ENNReal.toReal_nonneg
  calc _ ≤ _ := h4
    _ ≤ C₂ * (C₁ * Real.exp (C₁ * u) * (pgsemiNorm f).toReal) * (δ + δ) := by gcongr
    _ = 2 * C₂ * C₁ * Real.exp (C₁ * u) * (pgsemiNorm f).toReal * δ := by ring
    _ ≤ _ := by
        have h6 : C₁ * u ≤ (C₁ + 2 * C₂ * C₁) * u := mul_le_mul_of_nonneg_right (by nlinarith)
          (NNReal.coe_nonneg u)
        gcongr
        linarith

/-- **The sum over the blocks**, with the dependence on the total time: `μ_k` are the laws at the
ends of the blocks and `τ_k` the times from there to the last end. -/
theorem semigroup_chain (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N r : ℕ}, N ≤ 2 →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {G : ℝ≥0 → Ω → Mat d} (hG : MatrixChaos.IsSlBrownian P G (1 / 2) (1 / 2))
        (μ : ℕ → Measure (Fin N → Fin r → Mat d)) [∀ k, IsProbabilityMeasure (μ k)]
        (Δ : ℕ → ℝ≥0) (K : ℕ), ∀ ε ρ : ℝ, 0 ≤ ε → 0 ≤ ρ → ρ ≤ 1 → (∀ j < K, (Δ j : ℝ) ≤ ρ) →
        (∀ j < K, ∀ g : (Fin N → Fin r → Mat d) → ℝ, ContDiff ℝ 4 g → pgsemiNorm g ≠ ∞ →
          |∫ x, g x ∂μ (j + 1) - ∫ x, g x ∂μ j - Δ j * ∫ x, pgsemiL g x ∂μ j| ≤
            ε * (pgsemiNorm g).toReal) →
        ∀ {f : (Fin N → Fin r → Mat d) → ℝ}, ContDiff ℝ 4 f → pgsemiNorm f ≠ ∞ →
          |∫ x, f x ∂μ K - ∫ x, pgsemiP hG (∑ j ∈ Finset.range K, Δ j) f x ∂μ 0| ≤
            K * (C * Real.exp (C * ∑ j ∈ Finset.range K, (Δ j : ℝ)) * (pgsemiNorm f).toReal *
              (ε + ρ ^ ((3 : ℝ) / 2))) := by
  obtain ⟨C₁, hC₁, H₁⟩ := semigroup_norm_le d hd
  obtain ⟨C₂, hC₂, H₂⟩ := pglaw_chain d hd 1
  refine ⟨C₁ + C₂ * C₁, by positivity,
    fun {N r} hN Ω _ P _ G hG μ hμ Δ K ε ρ hε hρ hρ1 hΔ hstep f hf hn ↦ ?_⟩
  have hb : 0 ≤ ε + ρ ^ ((3 : ℝ) / 2) := by positivity
  induction K generalizing μ Δ with
  | zero =>
    rw [Finset.sum_range_zero, pglaw_semi_zero hd hG hN hf hn]
    simp
  | succ K ih =>
    set S : ℝ≥0 := ∑ j ∈ Finset.range K, Δ (j + 1) with hS
    obtain ⟨g1, g2, g3⟩ := H₁ hN hG S hf hn
    have h1 := H₂ hN hG μ (fun k ↦ if k = 0 then Δ 0 else 0) 1 (by simp) (by simp)
      (by simpa using (hΔ 0 (by omega)).trans hρ1) ε ρ hε hρ (by simpa using hΔ 0 (by omega))
      (by simpa using hstep 0 (by omega)) g1 g2
    simp only [Nat.cast_one, one_mul, ite_true] at h1
    rw [← pgsemi_add hd hG (Δ 0) S (pglaw_measurable hf.continuous) (pgsemi_abs_le_norm hn),
      add_comm (Δ 0), hS,
      ← Finset.sum_range_succ' Δ K] at h1
    have h2 := ih (fun k ↦ μ (k + 1)) (fun k ↦ hμ (k + 1)) (fun k ↦ Δ (k + 1))
      (fun j hj ↦ hΔ (j + 1) (by omega))
      (fun j hj ↦ hstep (j + 1) (by omega))
    have hSe : ((S : ℝ≥0) : ℝ) = ∑ j ∈ Finset.range K, (Δ (j + 1) : ℝ) := by rw [hS]; push_cast; rfl
    rw [← hSe] at h2
    have hle : (S : ℝ) ≤ ∑ j ∈ Finset.range (K + 1), (Δ j : ℝ) := by
      rw [Finset.sum_range_succ', hSe]; linarith [NNReal.coe_nonneg (Δ 0)]
    set T : ℝ := ∑ j ∈ Finset.range (K + 1), (Δ j : ℝ)
    have hn0 : 0 ≤ (pgsemiNorm f).toReal := ENNReal.toReal_nonneg
    have hT : 0 ≤ T := (NNReal.coe_nonneg S).trans hle
    set C := C₁ + C₂ * C₁ with hCdef
    have hC : 0 < C := by positivity
    have e1 : Real.exp (C * S) ≤ Real.exp (C * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hC.le)
    have e2 : Real.exp (C₁ * S) ≤ Real.exp (C * T) :=
      Real.exp_le_exp.2 (mul_le_mul (by simp only [hCdef]; nlinarith) hle
      (NNReal.coe_nonneg S) hC.le)
    have h3 : C₂ * (pgsemiNorm (pgsemiP hG S f)).toReal * (ε + ρ ^ ((3 : ℝ) / 2)) ≤
        C * Real.exp (C * T) * (pgsemiNorm f).toReal * (ε + ρ ^ ((3 : ℝ) / 2)) := by
      refine mul_le_mul_of_nonneg_right ?_ hb
      calc _ ≤ C₂ * (C₁ * Real.exp (C * T) * (pgsemiNorm f).toReal) := by
            refine mul_le_mul_of_nonneg_left (g3.trans ?_) hC₂.le
            gcongr
        _ = C₂ * C₁ * Real.exp (C * T) * (pgsemiNorm f).toReal := by ring
        _ ≤ _ := by gcongr; simp only [hCdef]; linarith
    have h4 : (K : ℝ) * (C * Real.exp (C * S) * (pgsemiNorm f).toReal * (ε + ρ ^ ((3 : ℝ) / 2))) ≤
        K * (C * Real.exp (C * T) * (pgsemiNorm f).toReal * (ε + ρ ^ ((3 : ℝ) / 2))) := by gcongr
    push_cast
    refine (abs_sub_le _ (∫ x, pgsemiP hG S f x ∂μ 1) _).trans
      ((add_le_add (h2.trans h4) (h1.trans h3)).trans_eq ?_)
    ring

end ScalarMultifractal.Typical.Fluctuations
