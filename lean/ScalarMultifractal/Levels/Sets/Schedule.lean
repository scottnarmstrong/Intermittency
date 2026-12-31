module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import ScalarMultifractal.Levels.Parent.Statement
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# The scales and the orders of the generations

Source: `sections/07-levels.tex:148-158` (proof of Theorem 3.7). The scales of the generations
satisfy `m (j+1) = m j + ⌊√(m j)⌋`, and each generation uses one of two slopes `tL`, `tR` so that
the sum of the slopes with the weights `L j = ⌊√(m j)⌋` stays within `C √(m j)` of `t (m j - m 0)`.
As `m (j+1) / m j → 1`, power bounds at the scales `m j` with errors `o(m j)` give power bounds at
all triadic radii.
-/

public section

open Filter Topology
open scoped ENNReal

namespace ScalarMultifractal.Levels.Sets

open Parent

theorem parentDepth_pos {m : ℕ} (hm : 1 ≤ m) : 1 ≤ parentDepth m :=
  Nat.le_floor (by simpa using Real.one_le_sqrt.2 (by exact_mod_cast hm : (1 : ℝ) ≤ m))

theorem parentDepth_le_sqrt (m : ℕ) : (parentDepth m : ℝ) ≤ Real.sqrt m :=
  Nat.floor_le (Real.sqrt_nonneg _)

/-- **The schedule.** For `tR ≤ t ≤ tL` the slopes `u j ∈ {tL, tR}` can be chosen so that
`∑_{i<j} (u i - t) L i` is at most `(tL - tR) √(m j)` in absolute value. -/
theorem exists_schedule (m₀ : ℕ) {tL tR t : ℝ} (hR : tR ≤ t) (hL : t ≤ tL) :
    ∃ (m : ℕ → ℕ) (u : ℕ → ℝ), m 0 = m₀ ∧ (∀ j, m (j + 1) = m j + parentDepth (m j)) ∧
      (∀ j, u j = tL ∨ u j = tR) ∧
      ∀ j, |∑ i ∈ Finset.range j, (u i - t) * parentDepth (m i)| ≤ (tL - tR) * Real.sqrt (m j) := by
  let v (E : ℝ) : ℝ := if E ≤ 0 then tL else tR
  let S : ℕ → ℕ × ℝ := fun j ↦ Nat.rec (m₀, 0)
    (fun _ s ↦ (s.1 + parentDepth s.1, s.2 + (v s.2 - t) * parentDepth s.1)) j
  have hE (j : ℕ) : ∑ i ∈ Finset.range j, (v (S i).2 - t) * parentDepth (S i).1 = (S j).2 := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Finset.sum_range_succ, ih]
  refine ⟨fun j ↦ (S j).1, fun j ↦ v (S j).2, rfl, fun _ ↦ rfl, fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases h : (S j).2 ≤ 0
    · exact .inl (ite_eq_left h)
    · exact .inr (ite_eq_right h)
  rw [hE]
  induction j with
  | zero => simpa [S] using mul_nonneg (by linarith : 0 ≤ tL - tR) (Real.sqrt_nonneg _)
  | succ j ih =>
    have h1 : Real.sqrt (S j).1 ≤ Real.sqrt (S (j + 1)).1 :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right _ _)
    have h2 := parentDepth_le_sqrt (S j).1
    have h0 : (0 : ℝ) ≤ parentDepth (S j).1 := Nat.cast_nonneg _
    have hD : 0 ≤ tL - tR := by linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hD
    have h4 := mul_le_mul_of_nonneg_left (h2.trans h1) hD
    have e : (S (j + 1)).2 = (S j).2 + (v (S j).2 - t) * parentDepth (S j).1 := rfl
    rw [abs_le] at ih ⊢
    rw [e]
    by_cases h : (S j).2 ≤ 0
    · have hv : v (S j).2 = tL := ite_eq_left h
      rw [hv]
      have h5 := mul_nonneg (by linarith : 0 ≤ tL - t) h0
      have h6 := mul_nonneg (by linarith : 0 ≤ t - tR) h0
      constructor <;> linarith
    · have hv : v (S j).2 = tR := ite_eq_right h
      rw [hv]
      have h5 := mul_nonneg (by linarith : 0 ≤ tL - t) h0
      have h6 := mul_nonneg (by linarith : 0 ≤ t - tR) h0
      push Not at h
      constructor <;> linarith

section Scales

variable {m : ℕ → ℕ} (h1 : 1 ≤ m 0) (hm : ∀ j, m (j + 1) = m j + parentDepth (m j))

include hm in
theorem schedule_mono : Monotone m :=
  monotone_nat_of_le_succ fun j ↦ by rw [hm]; exact Nat.le_add_right _ _

include h1 hm in
theorem add_le_schedule (j : ℕ) : m 0 + j ≤ m j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have := parentDepth_pos (by omega : 1 ≤ m j)
    rw [hm]
    omega

include h1 hm in
theorem tendsto_schedule : Tendsto m atTop atTop :=
  tendsto_atTop_mono (fun j ↦ (Nat.le_add_left j (m 0)).trans (add_le_schedule h1 hm j)) tendsto_id

include hm in
theorem sum_parentDepth (j : ℕ) :
    ∑ i ∈ Finset.range j, (parentDepth (m i) : ℝ) = m j - m 0 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, hm]
    push_cast
    ring

/-- `√(m j) = o(m j)`. -/
private theorem eventually_sqrt_le {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.sqrt n ≤ δ * n := by
  have h : ∀ᶠ n : ℕ in atTop, 1 / δ ≤ Real.sqrt n :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  filter_upwards [h] with n hn
  rw [div_le_iff₀ hδ] at hn
  nlinarith [Real.sqrt_nonneg n, Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg n)]

include h1 hm in
/-- The errors: `C √(m j) + ∑_{i<j} e(m i) L i + C'` is `o(m j)` if `e → 0`. -/
theorem eventually_error_le {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (C C' : ℝ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ j in atTop, C * Real.sqrt (m j) + ∑ i ∈ Finset.range j, e (m i) * parentDepth (m i) + C' ≤
      δ * m j := by
  have hmt := tendsto_schedule h1 hm
  have hmr : Tendsto (fun j ↦ (m j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hmt
  have ho : (fun j ↦ ∑ i ∈ Finset.range j, e (m i) * (parentDepth (m i) : ℝ)) =o[atTop]
      fun j ↦ ∑ i ∈ Finset.range j, (parentDepth (m i) : ℝ) := by
    refine Asymptotics.IsLittleO.sum_range ?_ (fun _ ↦ Nat.cast_nonneg _) ?_
    · have := (Asymptotics.isLittleO_one_iff ℝ).2 (he.comp hmt)
      simpa using this.mul_isBigO (Asymptotics.isBigO_refl (fun i ↦ (parentDepth (m i) : ℝ)) atTop)
    · simp_rw [sum_parentDepth hm]
      exact tendsto_atTop_add_const_right _ _ hmr
  have h2 := ho.bound (by positivity : 0 < δ / 3)
  have h3 := hmt.eventually (eventually_sqrt_le (by positivity : 0 < δ / (3 * (|C| + 1))))
  filter_upwards [h2, h3, hmr.eventually_ge_atTop (3 * C' / δ)] with j a1 a2 a3
  rw [sum_parentDepth hm, Real.norm_eq_abs, Real.norm_eq_abs] at a1
  have hj : (m 0 : ℝ) ≤ m j := by exact_mod_cast schedule_mono hm (Nat.zero_le j)
  have h0 : (0 : ℝ) ≤ m 0 := Nat.cast_nonneg _
  rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ m j - m 0)] at a1
  have b1 := (le_abs_self _).trans a1
  have b2 : C * Real.sqrt (m j) ≤ δ / 3 * m j := by
    have hC : 0 < |C| + 1 := by positivity
    calc C * Real.sqrt (m j) ≤ (|C| + 1) * Real.sqrt (m j) :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (Real.sqrt_nonneg _)
      _ ≤ (|C| + 1) * (δ / (3 * (|C| + 1)) * m j) := mul_le_mul_of_nonneg_left a2 hC.le
      _ = δ / 3 * m j := by field_simp
  rw [div_le_iff₀ hδ] at a3
  have b3 := mul_nonneg (by positivity : 0 ≤ δ / 3) h0
  linarith

include h1 hm in
/-- Every large `n` lies between two consecutive scales which differ from it by at most `δ n`. -/
theorem eventually_bracket {δ : ℝ} (hδ : 0 < δ) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ j ≥ J, m j ≤ n ∧ n ≤ m (j + 1) ∧ (m (j + 1) : ℝ) ≤ m j + δ * m j := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_sqrt_le hδ)
  have hmt := tendsto_schedule h1 hm
  obtain ⟨J', hJ'⟩ := eventually_atTop.1 (hmt.eventually_ge_atTop M)
  filter_upwards [eventually_ge_atTop (m (max J J'))] with n hn
  obtain ⟨k, hk⟩ := (hmt.eventually_gt_atTop n).exists
  classical
  let j := Nat.findGreatest (fun j ↦ m j ≤ n) k
  have hjk : max J J' ≤ k := by
    by_contra! h
    exact (hk.trans_le (schedule_mono hm h.le)).not_ge hn
  have hj1 : max J J' ≤ j := Nat.le_findGreatest hjk hn
  have hj2 : m j ≤ n := Nat.findGreatest_spec (P := fun j ↦ m j ≤ n) hjk hn
  have hj3 : n ≤ m (j + 1) := by
    by_contra! h
    have h' : j + 1 ≤ k := by
      by_contra! h''
      exact (hk.trans_le (schedule_mono hm (by omega : k ≤ j + 1))).not_gt h
    exact Nat.findGreatest_is_greatest (P := fun j ↦ m j ≤ n) (Nat.lt_succ_self j) h' h.le
  refine ⟨j, (le_max_left _ _).trans hj1, hj2, hj3, ?_⟩
  rw [hm]
  push_cast
  linarith [parentDepth_le_sqrt (m j), hM (m j) (hJ' j ((le_max_right _ _).trans hj1))]

private theorem ofReal_div_rpow (n : ℕ) (s : ℝ) :
    ENNReal.ofReal (1 / 3 ^ n) ^ s = ENNReal.ofReal ((3 : ℝ) ^ (-(s * n))) := by
  rw [ENNReal.ofReal_rpow_of_pos (by positivity)]
  congr 1
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num), ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

include h1 hm in
/-- An upper power bound at the scales `m j` with an error `o(m j)` gives one at all radii `3⁻ⁿ`. -/
theorem eventually_le_rpow_of_schedule {g : ℝ → ℝ≥0∞} (hg : Monotone g) {ρ : ℕ → ℝ}
    (hρ : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ρ j ≤ δ * m j) {c : ℝ}
    (h : ∀ j, g (3 ^ (-(m j : ℤ))) ≤ ENNReal.ofReal ((3 : ℝ) ^ (-(c * m j - ρ j)))) {s : ℝ}
    (hs : s < c) : ∀ᶠ n : ℕ in atTop, g (1 / 3 ^ n) ≤ ENNReal.ofReal (1 / 3 ^ n) ^ s := by
  let δ := (c - s) / (|c| + 1)
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hρ δ hδ)
  filter_upwards [eventually_bracket h1 hm hδ J] with n ⟨j, hj, a1, a2, a3⟩
  have hc : δ * (|c| + 1) = c - s := div_mul_cancel₀ _ (by positivity)
  have a1' : (m j : ℝ) ≤ n := by exact_mod_cast a1
  have a2' : (n : ℝ) ≤ m (j + 1) := by exact_mod_cast a2
  have hle : (1 : ℝ) / 3 ^ n ≤ 3 ^ (-(m j : ℤ)) := by
    rw [zpow_neg, zpow_natCast, one_div]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) a1)
  refine (hg hle).trans ((h j).trans ?_)
  rw [ofReal_div_rpow]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have b1 : c * (n - m j) ≤ |c| * (δ * m j) := (mul_le_mul_of_nonneg_right (le_abs_self c)
    (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c))
  have b2 := mul_le_mul_of_nonneg_left a1' (by linarith : 0 ≤ c - s)
  have b3 : δ * (|c| + 1) * m j = (c - s) * m j := by rw [hc]
  linarith [hJ j hj]

include h1 hm in
/-- A lower power bound at the scales `m j` with an error `o(m j)` gives one at all radii `A 3⁻ⁿ`. -/
theorem eventually_rpow_le_of_schedule {g : ℝ → ℝ≥0∞} (hg : Monotone g) {A : ℝ} (hA : 0 < A)
    {ρ : ℕ → ℝ} (hρ : ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ρ j ≤ δ * m j) {c : ℝ}
    (h : ∀ j, ENNReal.ofReal ((3 : ℝ) ^ (-(c * m j + ρ j))) ≤ g (A * 3 ^ (-(m j : ℤ)))) {s : ℝ}
    (hs : c < s) : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (1 / 3 ^ n) ^ s ≤ g (A * 1 / 3 ^ n) := by
  let δ := min 1 ((s - c) / (2 * |c| + 2 * |s| + 2))
  have hδ : 0 < δ := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hc : δ * (2 * |c| + 2 * |s| + 2) ≤ s - c :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hρ δ hδ)
  filter_upwards [eventually_bracket h1 hm hδ J] with n ⟨j, hj, a1, a2, a3⟩
  have a1' : (m j : ℝ) ≤ n := by exact_mod_cast a1
  have a2' : (n : ℝ) ≤ m (j + 1) := by exact_mod_cast a2
  have hle : A * 3 ^ (-(m (j + 1) : ℤ)) ≤ A * 1 / 3 ^ n := by
    rw [zpow_neg, zpow_natCast, mul_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) a2)) hA.le
  refine le_trans ?_ ((h (j + 1)).trans (hg hle))
  rw [ofReal_div_rpow]
  refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have h0 : (0 : ℝ) ≤ m j := Nat.cast_nonneg _
  have c0 := mul_nonneg hδ.le h0
  have b1 : c * (m (j + 1) - n) ≤ |c| * (δ * m j) := (mul_le_mul_of_nonneg_right (le_abs_self c)
    (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c))
  have b2 := mul_le_mul_of_nonneg_left a1' (by linarith : 0 ≤ s - c)
  have b3 := mul_le_mul_of_nonneg_right hc h0
  have b4 := hJ (j + 1) (by omega)
  have b5 := mul_le_mul_of_nonneg_left a3 hδ.le
  have b6 := mul_le_mul_of_nonneg_right hδ1 c0
  have b7 := mul_nonneg (abs_nonneg s) c0
  have b8 := mul_nonneg (abs_nonneg c) c0
  linarith

end Scales

end ScalarMultifractal.Levels.Sets
