module

public import MatrixChaos.Composition.Kunita.Strat.Jac.Majorant
import MatrixChaos.Composition.Kunita.Back.Jac.Orth
import MatrixChaos.Composition.Kunita.Strat.Young

/-! # The `θ = 1/2` and `θ = 1` Jacobian sums differ by `O(s + r + r' + ε)` in `L¹`

For a flow driver `V`, adapted points `X_k` and vectors `z_k` along times `τ_0 ≤ … ≤ τ_N` with steps
`s²`, which follow the Euler scheme up to errors `ρ_k`, `ρ'_k`
(`X_{k+1} - X_k = -c_k f_k(X_k) + ρ_k`, `z_{k+1} - z_k = -c_k f_k'(X_k) z_k + ρ'_k`, `f_k = V_{τ_{k+1}} - V_{τ_k}`)
with `E ‖ρ_k‖² ≤ r² s²`, `E ‖ρ'_k‖² ≤ r'² s²`, the sum
`∑_k (c_k/2) (f_k'(X_{k+1}) z̄_k - f_k'(X_k) z̄_k + f_k'(X_k)(z_{k+1} - z_k))`, `z̄_k = (z_k + z_{k+1})/2`,
is the sum of a martingale transform (second moment `O(s²)`, by the two second-order drift identities
of the driver and Kunita's isometry) and of terms with majorants of first moment `O(s³ + (r + r' + ε) s²)`
(`Majorant.lean`); `ε` bounds the second-order Taylor remainder of `f_k'` between `X_k` and `X_{k+1}`
(`sections/01-statements.tex:243-245`; `sections/07-pf-composition.tex:3`).
-/

public section

open MeasureTheory Finset
open scoped NNReal ENNReal

namespace MatrixChaos

universe u

variable {d : ℕ} {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : ℝ≥0 → MeasurableSpace Ω} {s₀ Λ : ℝ≥0}
  {V : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The arithmetic of the final bound. -/
private theorem jac_final_arith {s L q A C₁ B K M : ℝ} (hs : 0 ≤ s) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hC₁ : 0 ≤ C₁) (hB : 0 ≤ B) (hK : 0 ≤ K) (hM : 0 ≤ M) (hq : 0 ≤ q) :
    C₁ * (B + B ^ 2) * (1 + K + M) * (L * (s + q)) + s * (1 + L * ((1 + M) * (B ^ 4 / 4 * A))) ≤
      (1 + A + C₁) * (1 + B ^ 4 * L * (1 + M) + (B + B ^ 2) * L * (1 + K + M)) * (s + q) := by
  obtain ⟨X, hX⟩ : ∃ X, X = B ^ 4 * L * (1 + M) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (B + B ^ 2) * L * (1 + K + M) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have hP : 0 ≤ s + q := by positivity
  have e1 : C₁ * (B + B ^ 2) * (1 + K + M) * (L * (s + q)) = C₁ * Y * (s + q) := by
    rw [hY]; ring
  have e2 : s * (1 + L * ((1 + M) * (B ^ 4 / 4 * A))) = s + A * X * s / 4 := by
    rw [hX]; ring
  rw [e1, e2, ← hX, ← hY]
  have h1 : s ≤ s + q := by linarith
  nlinarith [mul_nonneg (mul_nonneg hA hX0) hq, mul_nonneg hA hX0, mul_nonneg hC₁ hY0,
    mul_nonneg (mul_nonneg hA hX0) hs, mul_nonneg (mul_nonneg hC₁ hY0) hP,
    mul_nonneg (mul_nonneg hA hX0) hP, mul_nonneg (mul_nonneg hA hY0) hP,
    mul_nonneg (mul_nonneg hC₁ hX0) hP, mul_nonneg (mul_nonneg hA hX0) (sub_nonneg.2 h1),
    mul_nonneg (mul_nonneg hA hC₁) hP, mul_nonneg (mul_nonneg hA hC₁) (mul_nonneg hX0 hP),
    mul_nonneg (mul_nonneg hA hY0) hP, mul_nonneg (mul_nonneg hC₁ hY0) hP,
    mul_nonneg (mul_nonneg hA hC₁) (mul_nonneg hY0 hP)]

/-- **The `θ = 1/2` and `θ = 1` Jacobian sums of a flow driver differ by `O(s + r + r' + ε)` in `L¹`.** -/
theorem IsFlowDriver.exists_lintegral_jac_strat_le (h : IsFlowDriver P 𝓕 s₀ Λ V)
    (hdr : ∀ {u u' : ℝ≥0}, s₀ ≤ u → u ≤ u' → u' ≤ Λ → ∀ (x : EuclideanSpace ℝ (Fin d)) (a b : Fin d),
      ((∀ m, Integrable (fun ω => (V u' ω x - V u ω x) m *
          fderiv ℝ (fderiv ℝ (fun y => (V u' ω y - V u ω y) b)) x (EuclideanSpace.single m 1)
            (EuclideanSpace.single a 1)) P) ∧
        ∑ m, ∫ ω, (V u' ω x - V u ω x) m *
          fderiv ℝ (fderiv ℝ (fun y => (V u' ω y - V u ω y) b)) x (EuclideanSpace.single m 1)
            (EuclideanSpace.single a 1) ∂P = 0) ∧
      ((∀ m, Integrable (fun ω => fderiv ℝ (fun y => (V u' ω y - V u ω y) m) x
          (EuclideanSpace.single a 1) * fderiv ℝ (fun y => (V u' ω y - V u ω y) b) x
            (EuclideanSpace.single m 1)) P) ∧
        ∑ m, ∫ ω, fderiv ℝ (fun y => (V u' ω y - V u ω y) m) x (EuclideanSpace.single a 1) *
          fderiv ℝ (fun y => (V u' ω y - V u ω y) b) x (EuclideanSpace.single m 1) ∂P = 0)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} {τ : ℕ → ℝ≥0} {s L : ℝ},
      (∀ k < N, s₀ ≤ τ k ∧ τ k ≤ τ (k + 1) ∧ τ (k + 1) ≤ Λ) → 0 < s →
      (∀ k < N, ((τ (k + 1) - τ k : ℝ≥0) : ℝ) = s ^ 2) → (N : ℝ) * s ^ 2 = L →
      ∀ {B K M r r' ε : ℝ} {c : ℕ → ℝ}, (∀ k < N, |c k| ≤ B) → 0 ≤ K → 0 ≤ M → 0 ≤ r → 0 ≤ r' →
      0 ≤ ε → ∀ {X z : ℕ → Ω → EuclideanSpace ℝ (Fin d)},
      (∀ k ≤ N, Measurable[𝓕 (τ k)] (X k)) → (∀ k ≤ N, Measurable[𝓕 (τ k)] (z k)) →
      (∀ k < N, ∫⁻ ω, ‖X (k + 1) ω - X k ω + c k • (V (τ (k + 1)) ω (X k ω) - V (τ k) ω (X k ω))‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (r ^ 2 * s ^ 2)) →
      (∀ k < N, ∫⁻ ω, ‖z (k + 1) ω - z k ω + c k • fderiv ℝ
        (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω) (z k ω)‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (r' ^ 2 * s ^ 2)) →
      (∀ k < N, ∫⁻ ω, ‖z (k + 1) ω - z k ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal (K * s ^ 4)) →
      (∀ k ≤ N, ∫⁻ ω, ‖z k ω‖ₑ ^ 4 ∂P ≤ ENNReal.ofReal M) →
      (∀ k < N, ∃ gR : Ω → ℝ≥0∞, Measurable gR ∧
        (∀ ω, ‖fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X (k + 1) ω) -
          fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω) -
          fderiv ℝ (fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y)) (X k ω)
            (X (k + 1) ω - X k ω)‖ₑ ≤ gR ω) ∧
        ∫⁻ ω, gR ω ^ 2 ∂P ≤ ENNReal.ofReal (ε ^ 2 * s ^ 4)) →
      ∫⁻ ω, ‖∑ k ∈ range N, (c k / 2) • (
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X (k + 1) ω)
          ((1 / 2 : ℝ) • (z k ω + z (k + 1) ω)) -
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω)
          ((1 / 2 : ℝ) • (z k ω + z (k + 1) ω)) +
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω) (z (k + 1) ω - z k ω))‖ₑ ∂P ≤
      ENNReal.ofReal (C * (1 + B ^ 4 * L * (1 + M) + (B + B ^ 2) * L * (1 + K + M)) *
        (s + r + r' + ε)) := by
  obtain ⟨A, hA, hmom⟩ := h.exists_jacDrift_moment
  obtain ⟨C₁, hC₁, hstep⟩ := h.exists_jac_step_majorant
  refine ⟨1 + A + C₁, by positivity, fun {N τ s L} hτ hs hτs hNs {B K M r r' ε c} hc hK hM hr hr' hε
    {X z} hX hz hρ hρ' hZ hz4 hRem => ?_⟩
  rcases Nat.eq_zero_or_pos N with hN0 | hN0
  · subst hN0
    simp
  have hB : 0 ≤ B := (abs_nonneg _).trans (hc 0 hN0)
  have hL : 0 ≤ L := hNs ▸ by positivity
  have hs2 : 0 < s ^ 2 := by positivity
  -- the martingale part
  have hAσ : ∀ k < N, ∀ y, Measurable[⨆ x : EuclideanSpace ℝ (Fin d),
      MeasurableSpace.comap (fun ω => V (τ (k + 1)) ω x - V (τ k) ω x) inferInstance]
      fun ω => (-(c k ^ 2 / 2)) • jacDrift (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y :=
    fun k _ y => (measurable_const_smul (-(c k ^ 2 / 2))).comp
      (h.jacDrift_measurable (τ k) (τ (k + 1)) y)
  have hAc : ∀ k < N, ∀ ω, Continuous fun y => (-(c k ^ 2 / 2)) •
      jacDrift (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y :=
    fun k _ ω => (continuous_const_smul (-(c k ^ 2 / 2))).comp
      (h.continuous_jacDrift (τ k) (τ (k + 1)) ω)
  have hA0 : ∀ k < N, ∀ y, Integrable (fun ω => (-(c k ^ 2 / 2)) •
      jacDrift (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y) P ∧
      ∫ ω, (-(c k ^ 2 / 2)) • jacDrift (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y ∂P = 0 :=
    fun k hk y => by
    have hi := ((hmom (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2 y).1.integrable one_le_two)
    refine ⟨hi.smul (-(c k ^ 2 / 2)), ?_⟩
    rw [integral_smul, h.integral_jacDrift_eq_zero (hdr (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2) y hi,
      smul_zero]
  have hw : ∀ k < N, ∀ y, ∫⁻ ω, ‖(-(c k ^ 2 / 2)) •
      jacDrift (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (B ^ 4 / 4 * (A * s ^ 4)) := fun k hk y => by
    have h1 := (hmom (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2 y).2
    rw [hτs k hk] at h1
    have hck : c k ^ 4 ≤ B ^ 4 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (hc k hk) 4
      rwa [pow_abs, abs_of_nonneg (by positivity)] at this
    calc ∫⁻ ω, ‖(-(c k ^ 2 / 2)) • jacDrift (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y‖ₑ ^ 2 ∂P
        = ENNReal.ofReal (c k ^ 4 / 4) * ∫⁻ ω, ‖jacDrift (fun z => V (τ (k + 1)) ω z -
            V (τ k) ω z) y‖ₑ ^ 2 ∂P := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun ω => ?_
          rw [enorm_smul, mul_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
          ring_nf
      _ ≤ ENNReal.ofReal (B ^ 4 / 4) * ENNReal.ofReal (A * (s ^ 2) ^ 2) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) h1
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          ring_nf
  have hz2 : ∀ k ≤ N, ∫⁻ ω, ‖z k ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((1 + M) * 1 ^ 2) := fun k hk =>
    strat_lintegral_pow_le (p := 2) (q := 4) (by norm_num) one_pos hM (by simpa using hz4 k hk)
  have hfin : ∀ k < N, ∫⁻ ω, ‖z k ω‖ₑ ^ 2 * ENNReal.ofReal (B ^ 4 / 4 * (A * s ^ 4)) ∂P ≠ ⊤ :=
    fun k hk => by
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hz2 k hk.le))
      ENNReal.ofReal_ne_top
  obtain ⟨hTmem, hTbd⟩ := h.integral_norm_sum_fieldTerm_le (N := N) (τ := τ) hτ
    (A := fun k ω y => (-(c k ^ 2 / 2)) • jacDrift (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) y)
    (w := fun _ _ => ENNReal.ofReal (B ^ 4 / 4 * (A * s ^ 4))) (Y := X) (r := z) hAσ hAc hA0 hw
    (fun k hk => hX k hk.le) (fun k hk => hz k hk.le) hfin
  -- the martingale part in `L¹`
  set T : Ω → EuclideanSpace ℝ (Fin d) := fun ω => ∑ k ∈ range N, ((-(c k ^ 2 / 2)) •
    jacDrift (fun z => V (τ (k + 1)) ω z - V (τ k) ω z) (X k ω)) (z k ω) with hT
  have hTsq : ∫⁻ ω, ‖T ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (N * ((1 + M) * (B ^ 4 / 4 * (A * s ^ 4)))) := by
    have hi := hTmem.integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)
    have e : ∀ ω, ENNReal.ofReal (‖T ω‖ ^ 2) = ‖T ω‖ₑ ^ 2 := fun ω => by
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    simp only [← e]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => by positivity)]
    refine ENNReal.ofReal_le_ofReal (hTbd.trans ?_)
    calc ∑ k ∈ range N, (∫⁻ ω, ‖z k ω‖ₑ ^ 2 * ENNReal.ofReal (B ^ 4 / 4 * (A * s ^ 4)) ∂P).toReal
        ≤ ∑ _k ∈ range N, (1 + M) * (B ^ 4 / 4 * (A * s ^ 4)) := by
          refine sum_le_sum fun k hk => ?_
          have hk' := mem_range.1 hk
          rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
          have := mul_le_mul' (hz2 k hk'.le) (le_refl (ENNReal.ofReal (B ^ 4 / 4 * (A * s ^ 4))))
          rw [← ENNReal.ofReal_mul (by positivity)] at this
          have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top this
          rw [ENNReal.toReal_ofReal (by positivity)] at h2
          simpa using h2
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hT1 : ∫⁻ ω, ‖T ω‖ₑ ∂P ≤ ENNReal.ofReal (s * (1 + L * ((1 + M) * (B ^ 4 / 4 * A)))) := by
    have := strat_lintegral_mul_le (P := P) (f := fun _ => (1 : ℝ≥0∞)) (g := fun ω => ‖T ω‖ₑ)
      measurable_const (σ := s) (α := 1) (β := N * ((1 + M) * (B ^ 4 / 4 * (A * s ^ 4)))) hs
      zero_le_one (by positivity) (by simp) hTsq
    simp only [one_mul] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    have : (N : ℝ) * ((1 + M) * (B ^ 4 / 4 * (A * s ^ 4))) =
        (N * s ^ 2) * ((1 + M) * (B ^ 4 / 4 * A)) * s ^ 2 := by ring
    rw [this, hNs]
    field_simp
  -- the step terms
  obtain ⟨g, hg⟩ : ∃ g : ℕ → Ω → ℝ≥0∞, ∀ k < N, Measurable (g k) ∧
      (∀ ω, ‖(c k / 2) • (fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X (k + 1) ω)
          ((1 / 2 : ℝ) • (z k ω + z (k + 1) ω)) -
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω)
          ((1 / 2 : ℝ) • (z k ω + z (k + 1) ω)) +
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω) (z (k + 1) ω - z k ω)) +
        (c k ^ 2 / 2) • jacDrift (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω) (z k ω)‖ₑ ≤
        g k ω) ∧
      ∫⁻ ω, g k ω ∂P ≤ ENNReal.ofReal (C₁ * (B + B ^ 2) * (1 + K + M) *
        (s ^ 3 + (r + r' + ε) * s ^ 2)) := by
    have hex : ∀ k, k < N → ∃ g : Ω → ℝ≥0∞, Measurable g ∧
        (∀ ω, ‖(c k / 2) • (fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X (k + 1) ω)
            ((1 / 2 : ℝ) • (z k ω + z (k + 1) ω)) -
          fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω)
            ((1 / 2 : ℝ) • (z k ω + z (k + 1) ω)) +
          fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω) (z (k + 1) ω - z k ω)) +
          (c k ^ 2 / 2) • jacDrift (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω) (z k ω)‖ₑ ≤
          g ω) ∧
        ∫⁻ ω, g ω ∂P ≤ ENNReal.ofReal (C₁ * (B + B ^ 2) * (1 + K + M) *
          (s ^ 3 + (r + r' + ε) * s ^ 2)) := fun k hk => by
      obtain ⟨gR, hgRm, hgR, hgR2⟩ := hRem k hk
      exact hstep (hτ k hk).1 (hτ k hk).2.1 (hτ k hk).2.2 hs (hτs k hk).symm (hc k hk) hK hM hr hr' hε
        (hX k hk.le) (hX (k + 1) hk) (hz k hk.le) (hz (k + 1) hk) hgRm (hρ k hk) (hρ' k hk) (hZ k hk)
        (hz4 k hk.le) (hz4 (k + 1) hk) hgR hgR2
    choose! g hg using hex
    exact ⟨g, hg⟩
  have hpt : ∀ ω, ‖∑ k ∈ range N, (c k / 2) • (
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X (k + 1) ω)
          ((1 / 2 : ℝ) • (z k ω + z (k + 1) ω)) -
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω)
          ((1 / 2 : ℝ) • (z k ω + z (k + 1) ω)) +
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω) (z (k + 1) ω - z k ω))‖ₑ ≤
      ∑ k ∈ range N, g k ω + ‖T ω‖ₑ := fun ω => by
    have e : ∑ k ∈ range N, (c k / 2) • (
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X (k + 1) ω)
          ((1 / 2 : ℝ) • (z k ω + z (k + 1) ω)) -
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω)
          ((1 / 2 : ℝ) • (z k ω + z (k + 1) ω)) +
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω) (z (k + 1) ω - z k ω)) =
        ∑ k ∈ range N, ((c k / 2) • (
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X (k + 1) ω)
          ((1 / 2 : ℝ) • (z k ω + z (k + 1) ω)) -
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω)
          ((1 / 2 : ℝ) • (z k ω + z (k + 1) ω)) +
        fderiv ℝ (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω) (z (k + 1) ω - z k ω)) +
        (c k ^ 2 / 2) • jacDrift (fun y => V (τ (k + 1)) ω y - V (τ k) ω y) (X k ω) (z k ω)) +
        T ω := by
      rw [hT, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [smul_apply, neg_smul]
      abel
    rw [e]
    refine (enorm_add_le _ _).trans (add_le_add ((enorm_sum_le _ _).trans ?_) le_rfl)
    exact sum_le_sum fun k hk => (hg k (mem_range.1 hk)).2.1 ω
  have hsum : ∑ k ∈ range N, ∫⁻ ω, g k ω ∂P ≤ ENNReal.ofReal (C₁ * (B + B ^ 2) * (1 + K + M) *
      (L * (s + (r + r' + ε)))) := by
    calc ∑ k ∈ range N, ∫⁻ ω, g k ω ∂P
        ≤ ∑ _k ∈ range N, ENNReal.ofReal (C₁ * (B + B ^ 2) * (1 + K + M) *
          (s ^ 3 + (r + r' + ε) * s ^ 2)) := sum_le_sum fun k hk => (hg k (mem_range.1 hk)).2.2
      _ = _ := by
          rw [sum_const, card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [← hNs]
          ring
  calc _ ≤ ∫⁻ ω, (∑ k ∈ range N, g k ω + ‖T ω‖ₑ) ∂P := lintegral_mono hpt
    _ = ∑ k ∈ range N, ∫⁻ ω, g k ω ∂P + ∫⁻ ω, ‖T ω‖ₑ ∂P := by
        rw [lintegral_add_left (Finset.measurable_sum _ fun k hk => (hg k (mem_range.1 hk)).1),
          lintegral_finsetSum _ fun k hk => (hg k (mem_range.1 hk)).1]
    _ ≤ ENNReal.ofReal (C₁ * (B + B ^ 2) * (1 + K + M) * (L * (s + (r + r' + ε)))) +
        ENNReal.ofReal (s * (1 + L * ((1 + M) * (B ^ 4 / 4 * A)))) := add_le_add hsum hT1
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show s + r + r' + ε = s + (r + r' + ε) by ring]
        exact jac_final_arith hs.le hL hA hC₁ hB hK hM (by positivity : 0 ≤ r + r' + ε)

end MatrixChaos
