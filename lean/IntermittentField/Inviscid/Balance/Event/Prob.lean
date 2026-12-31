module

public import IntermittentField.Inviscid.Balance.Event.Defs
import IntermittentField.Inviscid.Limit.Bounds
import IntermittentField.Inviscid.Coarse.Moments
import IntermittentField.Inviscid.Negative.Path.Finite
import IntermittentField.Inviscid.PreA.EnergyMoments
import AnomalousScaling.Frozen.Defs.IsRotationInvariant

/-!
# The event `Ω₂` has probability one (Lemma 7.3)

`sections/07-inviscid.tex:206-217`. The expectations of the nonnegative terms defining `Ω₂` (`ivbalEvent`) are finite:
`E K_{a,ν}`, `E R_ν²` bounded uniformly in `ν`
(`ivcoarse_moments`, `ivpre_R_moments`), and by Hölder's inequality in `ℙ` with the exponents `1/(1-θ)`, `1/θ`
and (e.A.pair) (`ivlim_pair_all`), `E B_n^a ≲ 2^{-nκ₀θ}`; Fatou's lemma gives the `liminf`.
-/

public section

open MeasureTheory Homogenization AnomalousScaling Filter Topology
open Algsuperdiff.Frozen.Assumptions Algsuperdiff.Section3 Homogenization.Book.Ch02 SpontaneousStochasticity
open scoped ENNReal

namespace IntermittentField

variable {d : ℕ}

/-- A nonnegative series with finite total expectation is almost surely finite. -/
private theorem ivbal_ae_tsum_ne_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : ℕ → Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (h : ∑' n, ∫⁻ ω, f n ω ∂P ≠ ⊤) : ∀ᵐ ω ∂P, ∑' n, f n ω ≠ ⊤ := by
  rw [← lintegral_tsum fun n ↦ (hf n).aemeasurable] at h
  exact (ae_lt_top (Measurable.tsum hf) h).mono fun _ h ↦ h.ne

/-- `√k · R ≤ k + R²` in `ℝ≥0∞`, for `R ≥ 1`. -/
theorem ivbal_sqrt_mul_le (K : ℝ≥0∞) {R : ℝ} (hR : 1 ≤ R) :
    ENNReal.ofReal (Real.sqrt K.toReal * R) ≤ K + ENNReal.ofReal R ^ 2 := by
  have h1 : Real.sqrt K.toReal * R ≤ K.toReal + R ^ 2 := by
    nlinarith [sq_nonneg (Real.sqrt K.toReal - R), Real.sq_sqrt (ENNReal.toReal_nonneg (a := K)),
      Real.sqrt_nonneg K.toReal]
  calc ENNReal.ofReal (Real.sqrt K.toReal * R) ≤ ENNReal.ofReal (K.toReal + R ^ 2) :=
        ENNReal.ofReal_le_ofReal h1
    _ = ENNReal.ofReal K.toReal + ENNReal.ofReal R ^ 2 := by
        rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity), ENNReal.ofReal_pow (by linarith)]
    _ ≤ _ := add_le_add ENNReal.ofReal_toReal_le le_rfl

/-- Uniform bound of the first moment of `K_{a,ν} + R_ν²`. -/
theorem ivbal_moment_Y (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ a : ℝ, γ < a → ∃ Cb : ℝ≥0∞, Cb ≠ ⊤ ∧
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M → ∀ ν : {v : ℝ // 0 < v},
        ∫⁻ ω, ivcoarse_K M a ν ω + ENNReal.ofReal (ivpre_R M ν ω) ^ 2 ∂M.P.toMeasure ≤ Cb := by
  obtain ⟨γ₁, h₁, hK⟩ := ivcoarse_moments d hd cstar hc
  obtain ⟨γ₂, h₂, hR⟩ := ivpre_R_moments d cstar hc
  refine ⟨min γ₁ γ₂, lt_min h₁ h₂, fun γ hγ hle a hγa ↦ ?_⟩
  obtain ⟨CK, hCK⟩ := hK γ hγ (hle.trans (min_le_left _ _)) a hγa 1 le_rfl
  obtain ⟨B, hBt, hB⟩ := hR γ hγ (hle.trans (min_le_right _ _)) 2
  refine ⟨ENNReal.ofReal CK + B, (ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, hBt⟩).ne,
    fun M hM hrot ν ↦ ?_⟩
  rw [lintegral_add_left (ivneg_measurable_K M a ν)]
  refine add_le_add ?_ ?_
  · simpa using hCK M hM hrot ν
  · simpa [ENNReal.rpow_two] using hB M hM hrot ν

/-- The `liminf` of `K + R²` is almost surely finite (Fatou's lemma). -/
private theorem ivbal_ae_liminf (d : ℕ) [NeZero d] (hd : 2 ≤ d) (cstar : ℝ) (hc : 0 < cstar) :
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA → ∀ a : ℝ, γ < a →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ ν : ℕ → {v : ℝ // 0 < v}, ∀ᵐ ω ∂M.P.toMeasure,
        liminf (fun n ↦ ivcoarse_K M a (ν n) ω + ENNReal.ofReal (ivpre_R M (ν n) ω) ^ 2) atTop ≠ ⊤ := by
  obtain ⟨γA, hγA, hY⟩ := ivbal_moment_Y d hd cstar hc
  refine ⟨γA, hγA, fun γ hγ hle a hγa M hM hrot ν ↦ ?_⟩
  obtain ⟨Cb, hCb, hb⟩ := hY γ hγ hle a hγa
  have hYm n : Measurable fun ω ↦ ivcoarse_K M a (ν n) ω + ENNReal.ofReal (ivpre_R M (ν n) ω) ^ 2 :=
    (ivneg_measurable_K M a (ν n)).add
      ((ENNReal.measurable_ofReal.comp (ivpre_measurable_R M (ν n))).pow_const 2)
  have hlt : ∫⁻ ω, liminf (fun n ↦ ivcoarse_K M a (ν n) ω + ENNReal.ofReal (ivpre_R M (ν n) ω) ^ 2) atTop
      ∂M.P.toMeasure < ⊤ :=
    (lintegral_liminf_le hYm).trans_lt ((liminf_le_of_frequently_le'
      (Frequently.of_forall fun n ↦ hb M hM hrot (ν n))).trans_lt hCb.lt_top)
  exact (ae_lt_top (Measurable.liminf hYm) hlt.ne).mono fun _ h ↦ h.ne

/-- The Hölder step: `E B_n^a ≤ (E A_n)^{1-θ} (E Δ_n)^θ` for `B = A^{1-θ} Δ^θ`. -/
theorem ivbal_holder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A Δ : Ω → ℝ≥0∞}
    (hA : Measurable A) (hΔ : Measurable Δ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∫⁻ ω, A ω ^ (1 - θ) * Δ ω ^ θ ∂P ≤ (∫⁻ ω, A ω ∂P) ^ (1 - θ) * (∫⁻ ω, Δ ω ∂P) ^ θ := by
  have hpq : (1 / (1 - θ)).HolderConjugate (1 / θ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · simp only [one_div, inv_inv]; ring
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq P hpq (f := fun ω ↦ A ω ^ (1 - θ)) (g := fun ω ↦ Δ ω ^ θ)
    (hA.pow_const _).aemeasurable (hΔ.pow_const _).aemeasurable
  simp only [← ENNReal.rpow_mul, Pi.mul_apply] at this
  have e1 : (1 - θ) * (1 - θ)⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have e2 : θ * θ⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  simp only [one_div, inv_inv, e1, e2, ENNReal.rpow_one] at this
  exact this

/-- The consecutive-increment series has finite expectation: `Σ_n E B_n^a < ∞`. -/
private theorem ivbal_term_ne_top [NeZero d] (M : ABKModel d) (σ₀ : {v : ℝ // 0 < v}) (a : Fin d)
    {κ₀ c1 : ℝ} (h0 : 0 < ivbalTheta M.gamma) (h1 : ivbalTheta M.gamma < 1) (hκ : 0 < κ₀) (hc1 : 0 ≤ c1)
    {Atot : ℝ≥0∞} (hA : Atot ≠ ⊤) (hAn : ∀ n, ∫⁻ ω, ivbalAmp M σ₀ n ω ∂M.P.toMeasure ≤ Atot)
    (hΔ : ∀ n, ∫⁻ ω, ivbalDelta σ₀ a n ω ∂M.P.toMeasure ≤ ENNReal.ofReal (c1 * ((1 / 2 : ℝ) ^ κ₀) ^ n)) :
    ∑' n, ∫⁻ ω, ivbalTerm M σ₀ a n ω ∂M.P.toMeasure ≠ ⊤ := by
  set θ := ivbalTheta M.gamma with hθ
  set r : ℝ := ((1 / 2 : ℝ) ^ κ₀) ^ θ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by positivity)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hκ) h0
  have hn n : ∫⁻ ω, ivbalTerm M σ₀ a n ω ∂M.P.toMeasure ≤
      Atot ^ (1 - θ) * ENNReal.ofReal c1 ^ θ * ENNReal.ofReal (r ^ n) := by
    refine (ivbal_holder (ivbal_measurable_amp M σ₀ n) (ivbal_measurable_delta σ₀ a n) h0 h1).trans ?_
    have hq : (((1 / 2 : ℝ) ^ κ₀) ^ n) ^ θ = r ^ n := by
      have hX : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ κ₀ := by positivity
      rw [hr, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hX, ← Real.rpow_mul hX, mul_comm]
    have e : ENNReal.ofReal (c1 * ((1 / 2 : ℝ) ^ κ₀) ^ n) ^ θ =
        ENNReal.ofReal c1 ^ θ * ENNReal.ofReal (r ^ n) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) h0.le, Real.mul_rpow hc1 (by positivity),
        ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg hc1 h0.le, hq]
    calc _ ≤ Atot ^ (1 - θ) * ENNReal.ofReal (c1 * ((1 / 2 : ℝ) ^ κ₀) ^ n) ^ θ := by
          gcongr
          · exact hAn n
          · exact hΔ n
      _ = _ := by rw [e, mul_assoc]
  have hc : Atot ^ (1 - θ) * ENNReal.ofReal c1 ^ θ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hA)
      (ENNReal.rpow_ne_top_of_nonneg h0.le ENNReal.ofReal_ne_top)
  refine ne_top_of_le_ne_top (b := ∑' n, Atot ^ (1 - θ) * ENNReal.ofReal c1 ^ θ * ENNReal.ofReal (r ^ n))
    ?_ (ENNReal.tsum_le_tsum hn)
  rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity)
    (summable_geometric_of_lt_one hr0 hr1)]
  exact ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top

/-- `ν_n / σ₀ = (1/2)^n`, and `((1/2)^n)^κ₀ = ((1/2)^κ₀)^n`. -/
private theorem ivbal_ratio_rpow (σ₀ : {v : ℝ // 0 < v}) (n : ℕ) (κ₀ : ℝ) :
    ((ivbalNu σ₀ n).1 / σ₀.1) ^ κ₀ = ((1 / 2 : ℝ) ^ κ₀) ^ n := by
  have h : (ivbalNu σ₀ n).1 / σ₀.1 = (1 / 2 : ℝ) ^ n := by
    have := σ₀.2.ne'
    simp only [ivbalNu]; field_simp; rw [← mul_pow]; norm_num
  rw [h, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by positivity), mul_comm]

/-- **`Ω₂` has probability one** (07:206-217): for `γ ≤ γA` and every rotation-invariant shell model, with `σ₀ = σ̄_0(0)`
the limit of `σ̄_0(ν)` as `ν ↓ 0`, almost surely `ω ∈ Ω₂`. -/
theorem ivbalEvent_ae (d : ℕ) (hd : 2 ≤ d) (cstar : ℝ) (hcstar : 0 < cstar) :
    haveI : NeZero d := ⟨by omega⟩
    ∃ γA : ℝ, 0 < γA ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γA →
      ∀ M : ABKModel d, IsShellModel M γ cstar → IsRotationInvariant M →
      ∀ s₀ : ℤ → ℝ, (∀ m, Tendsto (fun ν : {v : ℝ // 0 < v} ↦
        sigmaBar { M with nu := ν.1, nu_pos := ν.2 } m) (comap Subtype.val (𝓝[>] 0)) (𝓝 (s₀ m))) →
      ∀ σ₀ : {v : ℝ // 0 < v}, σ₀.1 = s₀ 0 → ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbalEvent M σ₀ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨γ₁, h₁, hK0⟩ := ivneg_K_ae_ne_top d hd cstar hcstar
  obtain ⟨γ₂, h₂, hL⟩ := ivbal_ae_liminf d hd cstar hcstar
  obtain ⟨γ₃, h₃, hY⟩ := ivbal_moment_Y d hd cstar hcstar
  obtain ⟨γ₄, h₄, hRm⟩ := ivpre_R_moments d cstar hcstar
  obtain ⟨γ₅, h₅, hPair⟩ := ivlim_pair_all d hd cstar hcstar
  refine ⟨min (min (min γ₁ γ₂) (min γ₃ γ₄)) (min γ₅ (1 / 32)),
    lt_min (lt_min (lt_min h₁ h₂) (lt_min h₃ h₄)) (lt_min h₅ (by norm_num)), fun γ hγ hle M hM hrot s₀ hs σ₀ hσ ↦ ?_⟩
  simp only [le_min_iff] at hle
  obtain ⟨⟨⟨l1, l2⟩, l3, l4⟩, l5, l6⟩ := hle
  have hMγ : M.gamma = γ := hM.1
  have hae : ∀ᵐ ω ∂M.P.toMeasure, ω ∈ ivbridge_regEvent M := by
    have hprop := ivbridge_regEvent_properties M hM hcstar
    rw [ae_iff]; exact (prob_compl_eq_zero_iff hprop.1).2 hprop.2.1
  have hexp : ivbalExp M = 9 * γ / 8 := by simp [ivbalExp, hMγ]
  have hγa : γ < ivbalExp M := by rw [hexp]; linarith
  have hθ0 : 0 < ivbalTheta M.gamma := by
    rw [ivbalTheta, hMγ]; exact div_pos (by linarith) (by linarith)
  have hθ1 : ivbalTheta M.gamma < 1 := by
    rw [ivbalTheta, hMγ]; exact (div_lt_one (by linarith)).2 (by linarith)
  have hK : ∀ᵐ ω ∂M.P.toMeasure, ∀ n, ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ n) ω ≠ ⊤ :=
    ae_all_iff.2 fun n ↦ hK0 γ hγ l1 _ hγa M hM hrot (ivbalNu σ₀ n)
  have hLm := hL γ hγ l2 _ hγa M hM hrot (ivbalNu σ₀)
  -- the amplitude
  obtain ⟨Cb, hCb, hb⟩ := hY γ hγ l3 _ hγa
  have hAn n : ∫⁻ ω, ivbalAmp M σ₀ n ω ∂M.P.toMeasure ≤ Cb + Cb := by
    have hYm n : Measurable fun ω ↦ ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ n) ω +
        ENNReal.ofReal (ivpre_R M (ivbalNu σ₀ n) ω) ^ 2 :=
      (ivneg_measurable_K M _ _).add ((ENNReal.measurable_ofReal.comp (ivpre_measurable_R M _)).pow_const 2)
    calc ∫⁻ ω, ivbalAmp M σ₀ n ω ∂M.P.toMeasure
        ≤ ∫⁻ ω, (ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ n) ω +
            ENNReal.ofReal (ivpre_R M (ivbalNu σ₀ n) ω) ^ 2) +
          (ivcoarse_K M (ivbalExp M) (ivbalNu σ₀ (n + 1)) ω +
            ENNReal.ofReal (ivpre_R M (ivbalNu σ₀ (n + 1)) ω) ^ 2) ∂M.P.toMeasure := by
          refine lintegral_mono fun ω ↦ (ENNReal.ofReal_add_le).trans ?_
          exact add_le_add (ivbal_sqrt_mul_le _ (ivpre_one_le_R M _ ω))
            (ivbal_sqrt_mul_le _ (ivpre_one_le_R M _ ω))
      _ = _ := lintegral_add_left (hYm n) _
      _ ≤ _ := add_le_add (hb M hM hrot _) (hb M hM hrot _)
  -- the increments
  obtain ⟨κ₀, Cp, hκ, hP⟩ := hPair γ hγ l5
  have hT (a : Fin d) : ∀ᵐ ω ∂M.P.toMeasure, ∑' n, ivbalTerm M σ₀ a n ω ≠ ⊤ := by
    refine ivbal_ae_tsum_ne_top (ivbal_measurable_term M σ₀ a) (ivbal_term_ne_top M σ₀ a (κ₀ := κ₀)
      (c1 := max (Cp * vecNorm (Pi.single a 1 : Vec d)) 0) hθ0 hθ1 hκ.1 (le_max_right _ _)
      (Atot := Cb + Cb) (ENNReal.add_ne_top.2 ⟨hCb, hCb⟩) hAn fun n ↦ ?_)
    refine (hP M hM hrot s₀ hs 0 (Pi.single a 1) (ivbalNu σ₀ (n + 1)) (ivbalNu σ₀ n) ?_ ?_).trans ?_
    · exact div_le_div_of_nonneg_left σ₀.2.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    · rw [← hσ]; exact div_le_self σ₀.2.le (one_le_pow₀ (by norm_num))
    · rw [← hσ, ivbal_ratio_rpow]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [zpow_zero, mul_one]
      gcongr
      exact le_max_left _ _
  -- `Σ ν_n R_n²`
  obtain ⟨B, hBt, hB⟩ := hRm γ hγ l4 2
  have hRe n := ENNReal.measurable_ofReal.comp (ivpre_measurable_R M (ivbalNu σ₀ n))
  have hS : ∀ᵐ ω ∂M.P.toMeasure, ∑' n, ENNReal.ofReal (ivbalNu σ₀ n).1 *
      ENNReal.ofReal (ivpre_R M (ivbalNu σ₀ n) ω) ^ 2 ≠ ⊤ := by
    refine ivbal_ae_tsum_ne_top (fun n ↦ measurable_const.mul ((hRe n).pow_const 2)) ?_
    have hsum : Summable fun n : ℕ ↦ (ivbalNu σ₀ n).1 := by
      refine (summable_geometric_two.mul_left σ₀.1).congr fun n ↦ ?_
      simp [ivbalNu, div_eq_mul_inv]
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, ENNReal.ofReal (ivbalNu σ₀ n).1 * B) ?_
      (ENNReal.tsum_le_tsum fun n ↦ ?_)
    · rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ (ivbalNu σ₀ n).2.le) hsum]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt.ne
    · have hm : Measurable fun ω ↦ ENNReal.ofReal (ivpre_R M (ivbalNu σ₀ n) ω) ^ 2 := (hRe n).pow_const 2
      rw [lintegral_const_mul _ hm]
      gcongr
      simpa [ENNReal.rpow_two] using hB M hM hrot (ivbalNu σ₀ n)
  filter_upwards [hae, hK, hLm, ae_all_iff.2 hT, hS] with ω h1 h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩


end IntermittentField
