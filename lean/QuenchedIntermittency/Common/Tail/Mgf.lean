module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.Moments.Basic
import QuenchedIntermittency.Common.Tail.ExpBound

/-! # The exponential moment of a truncated summand (`04-window.tex`, Lemma 6.1 (a))

With `λ = (2 e σ)⁻¹`, `‖Z‖_k ≤ k σ` for `1 ≤ k ≤ q_max`, `w ∈ (0,1]`, `T > 0` with `⌈2 λ T⌉ ≤ q_max`:
`E[e^{λ min(w Z, T)}] ≤ 1 + w`. -/

public section

open MeasureTheory Finset ENNReal

namespace QuenchedIntermittency.Common

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The `k`-th moment of a nonnegative variable with `‖Z‖_{L^k} ≤ k σ`: integrable and at most `(k σ)^k`. -/
theorem qitail_integral_pow_le (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ0 : ∀ ω, 0 ≤ Z ω) {σ : ℝ} (hσ : 0 < σ) {k : ℕ} (hk : 1 ≤ k)
    (h : eLpNorm Z k P ≤ ENNReal.ofReal (k * σ)) :
    Integrable (fun ω => Z ω ^ k) P ∧ ∫ ω, Z ω ^ k ∂P ≤ (k * σ) ^ k := by
  have hmem : MemLp Z k P := memLp_iff.2 (lt_of_le_of_lt h ENNReal.ofReal_lt_top)
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.1 hk)
  have hI : Integrable (fun ω => Z ω ^ k) P := by
    simpa [Real.norm_of_nonneg (hZ0 _)] using hmem.integrable_norm_pow (Nat.pos_iff_ne_zero.1 hk)
  refine ⟨hI, ?_⟩
  have h2 := hmem.eLpNorm_eq_integral_rpow_norm hk0 (ENNReal.natCast_ne_top k)
  rw [h2] at h
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hint : (∫ a, ‖Z a‖ ^ (k : ℝ≥0∞).toReal ∂P) = ∫ ω, Z ω ^ k ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp [Real.norm_of_nonneg (hZ0 ω)]
  rw [hint, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have hnn : 0 ≤ ∫ ω, Z ω ^ k ∂P := integral_nonneg fun ω => pow_nonneg (hZ0 ω) k
  simp only [ENNReal.toReal_natCast] at h
  calc ∫ ω, Z ω ^ k ∂P = ((∫ ω, Z ω ^ k ∂P) ^ (k : ℝ)⁻¹) ^ (k : ℝ) := by
        rw [← Real.rpow_mul hnn, inv_mul_cancel₀ hkpos.ne', Real.rpow_one]
    _ ≤ (k * σ) ^ (k : ℝ) := Real.rpow_le_rpow (by positivity) h hkpos.le
    _ = (k * σ) ^ k := Real.rpow_natCast _ _

/-- `k! ≥ (k/e)^k` in the form `(k λ σ)^k ≤ k! / 2^k` for `λ = (2 e σ)⁻¹`. -/
private theorem qitail_term_aux (σ : ℝ) (hσ : 0 < σ) (k : ℕ) :
    (k * (2 * Real.exp 1 * σ)⁻¹ * σ) ^ k ≤ (1 / 2) ^ k * k.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
  have hf : (0 : ℝ) < k.factorial := by positivity
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  rw [div_le_iff₀ hf, ← Real.exp_one_pow] at h
  have e1 : k * (2 * Real.exp 1 * σ)⁻¹ * σ = (1 / 2) * ((k : ℝ) / Real.exp 1) := by
    field_simp
  rw [e1, mul_pow]
  gcongr
  rw [div_pow, div_le_iff₀ (by positivity)]
  linarith

/-- `∑_{k<m} a^k + 2 a^m ≤ 1 + 2a` for `0 ≤ a ≤ 1/2` and `m ≥ 1`. -/
private theorem qitail_geom_le {a : ℝ} (ha : 0 ≤ a) (ha2 : a ≤ 1 / 2) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ range m, a ^ k + 2 * a ^ m ≤ 1 + 2 * a := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_range_succ, pow_succ]
    have : 0 ≤ a ^ n := pow_nonneg ha n
    nlinarith

/-- The truncated summand has `E e^{λ min(w Z, T)} ≤ 1 + w`, `λ = (2 e σ)⁻¹` (Lemma 6.1 (a), first claim). -/
theorem qitail_mgf_trunc_le (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZm : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) {σ : ℝ}
    (hσ : 0 < σ) {qmax : ℕ}
    (hmom : ∀ k : ℕ, 1 ≤ k → k ≤ qmax → eLpNorm Z k P ≤ ENNReal.ofReal (k * σ))
    {T : ℝ} (hT : 0 < T) (hm0 : ⌈2 * (2 * Real.exp 1 * σ)⁻¹ * T⌉₊ ≤ qmax) :
    Integrable (fun ω => Real.exp ((2 * Real.exp 1 * σ)⁻¹ * min (w * Z ω) T)) P ∧
      ∫ ω, Real.exp ((2 * Real.exp 1 * σ)⁻¹ * min (w * Z ω) T) ∂P ≤ 1 + w := by
  set l : ℝ := (2 * Real.exp 1 * σ)⁻¹ with hl
  set m : ℕ := ⌈2 * l * T⌉₊ with hm
  have hlpos : 0 < l := by positivity
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hmle : 2 * l * T ≤ m := Nat.le_ceil _
  have hmom' : ∀ k ≤ m, Integrable (fun ω => Z ω ^ k) P ∧ ∫ ω, Z ω ^ k ∂P ≤ (k * σ) ^ k := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp
    · exact qitail_integral_pow_le P hZ0 hσ hk1 (hmom k hk1 (hk.trans hm0))
  have hY0 : ∀ ω, 0 ≤ min (w * Z ω) T := fun ω => le_min (mul_nonneg hw.le (hZ0 ω)) hT.le
  -- pointwise bound by a polynomial in `Z`
  set R : Ω → ℝ := fun ω => ∑ k ∈ range m, (l * w) ^ k / k.factorial * Z ω ^ k +
    2 * ((l * w) ^ m / m.factorial) * Z ω ^ m with hR
  have hRint : Integrable R P := by
    refine Integrable.add (integrable_finsetSum _ fun k hk => ?_) ?_
    · exact (hmom' k (mem_range.1 hk).le).1.const_mul _
    · exact (hmom' m le_rfl).1.const_mul _
  have hpt : ∀ ω, Real.exp (l * min (w * Z ω) T) ≤ R ω := by
    intro ω
    have hy0 := hY0 ω
    have hyle : min (w * Z ω) T ≤ w * Z ω := min_le_left _ _
    have hx0 : 0 ≤ l * min (w * Z ω) T := by positivity
    have hxm : l * min (w * Z ω) T ≤ m / 2 := by
      have : l * min (w * Z ω) T ≤ l * T := mul_le_mul_of_nonneg_left (min_le_right _ _) hlpos.le
      linarith
    have hxy : l * min (w * Z ω) T ≤ l * w * Z ω := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hyle hlpos.le
    have hpow : ∀ k : ℕ, (l * min (w * Z ω) T) ^ k / k.factorial ≤ (l * w) ^ k / k.factorial * Z ω ^ k :=
      fun k => by
        rw [div_mul_eq_mul_div, ← mul_pow]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hxy k) (by positivity)
    refine (qitail_exp_le_sum_add hx0 m hxm).trans (add_le_add (sum_le_sum fun k _ => hpow k) ?_)
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hpow m) (by norm_num)
  have hint : Integrable (fun ω => Real.exp (l * min (w * Z ω) T)) P := by
    refine hRint.mono' (by fun_prop : Measurable fun ω => Real.exp (l * min (w * Z ω) T)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hpt ω
  have hterm : ∀ k : ℕ, (l * w) ^ k / k.factorial * (k * σ) ^ k ≤ (w / 2) ^ k := by
    intro k
    have hf : (0 : ℝ) < k.factorial := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hf]
    calc (l * w) ^ k * (k * σ) ^ k = w ^ k * (k * l * σ) ^ k := by
          rw [← mul_pow, ← mul_pow]; congr 1; ring
      _ ≤ w ^ k * ((1 / 2) ^ k * k.factorial) := by
          gcongr; exact qitail_term_aux σ hσ k
      _ = (w / 2) ^ k * k.factorial := by rw [div_eq_mul_one_div w 2, mul_pow]; ring
  refine ⟨hint, ?_⟩
  have hsum : ∫ ω, R ω ∂P ≤ ∑ k ∈ range m, (w / 2) ^ k + 2 * (w / 2) ^ m := by
    rw [hR, integral_add (integrable_finsetSum _ fun k hk =>
        (hmom' k (mem_range.1 hk).le).1.const_mul _) ((hmom' m le_rfl).1.const_mul _),
      integral_finsetSum _ fun k hk => (hmom' k (mem_range.1 hk).le).1.const_mul _]
    simp only [integral_const_mul]
    refine add_le_add (sum_le_sum fun k hk => ?_) ?_
    · exact (mul_le_mul_of_nonneg_left (hmom' k (mem_range.1 hk).le).2 (by positivity)).trans (hterm k)
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact (mul_le_mul_of_nonneg_left (hmom' m le_rfl).2 (by positivity)).trans (hterm m)
  have hg := qitail_geom_le (a := w / 2) (by positivity) (by linarith) hm1
  calc ∫ ω, Real.exp (l * min (w * Z ω) T) ∂P ≤ ∫ ω, R ω ∂P := integral_mono hint hRint hpt
    _ ≤ _ := hsum
    _ ≤ 1 + w := by linarith

end QuenchedIntermittency.Common
