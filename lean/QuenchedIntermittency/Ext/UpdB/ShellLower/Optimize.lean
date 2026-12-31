module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The choice of the length `L`

Step D7 of Section 12 of *Quenched intermittency* (`sections/13-bshells.tex:292`): at
`L(Λ) = ⌊log₃(K₁ Λ) / d⌋` the rate (e.bsD.rate) is at least `g(Λ) = a₁ Λ log (2 + Λ) - b₁ Λ - b₂`. -/

public section

namespace QuenchedIntermittency.ShellLower

/-- The constants `a₁`, `b₁`, `b₂`, `Λ_*` of Theorem 3.23(b), from those of the rate (e.bsD.rate), and
the length `L ≥ L_min` for each `Λ ≥ Λ_*`. -/
theorem exists_optimal_length {d : ℕ} (hd : 1 ≤ d) {cg K : ℝ} (hcg : 0 < cg) (hK : 0 < K)
    (Lmin : ℕ) (Creg : ℝ) :
    ∃ a₁ b₁ b₂ Λs : ℝ, 0 < a₁ ∧ 1 ≤ Λs ∧
      (∀ Λ : ℝ, Λs ≤ Λ → Creg * Λ < a₁ * Λ * Real.log (2 + Λ) - b₁ * Λ - b₂) ∧
      ∀ Λ : ℝ, Λs ≤ Λ → ∃ L : ℕ, Lmin ≤ L ∧
        a₁ * Λ * Real.log (2 + Λ) - b₁ * Λ - b₂ ≤
          cg * L * Λ / Real.log 3 - K * ((3 : ℝ) ^ L) ^ d / Real.log 3 - d - 2 / Real.log 3 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set l := Real.log 3 with hldef
  set K₁ := cg / (d * K * l) with hK₁def
  have hK₁ : 0 < K₁ := by positivity
  set a := cg / (2 * d * l ^ 2) with hadef
  have ha : 0 < a := by positivity
  set b := 2 * a * (1 + l + |Real.log K₁|) + cg / l with hbdef
  have hb : 0 < b := by positivity
  set b₂ := (d : ℝ) + 2 / l with hb₂def
  have hb₂ : 0 < b₂ := by positivity
  refine ⟨a, b, b₂, max 1 (max (Real.exp (Lmin * (d * l)) / K₁) (Real.exp ((Creg + b + b₂) / a))),
    ha, le_max_left _ _, fun Λ hΛ ↦ ?_, fun Λ hΛ ↦ ?_⟩ <;>
  obtain ⟨h1, h2, h3⟩ : 1 ≤ Λ ∧ Real.exp (Lmin * (d * l)) / K₁ ≤ Λ ∧
    Real.exp ((Creg + b + b₂) / a) ≤ Λ := by simpa only [max_le_iff] using hΛ
  · have h4 : (Creg + b + b₂) / a < Real.log (2 + Λ) :=
      (Real.lt_log_iff_exp_lt (by linarith)).2 (by linarith)
    have h5 := mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).1 h4) (zero_lt_one.trans_le h1)
    have h6 := mul_le_mul_of_nonneg_left h1 hb₂.le
    linarith only [h5, h6]
  · have hΛ0 : 0 < Λ := zero_lt_one.trans_le h1
    have hdl : 0 < d * l := by positivity
    have hKΛ : 0 < K₁ * Λ := by positivity
    set q := Real.log (K₁ * Λ) / (d * l) with hq
    have hLq : (Lmin : ℝ) ≤ q := by
      rw [hq, le_div_iff₀ hdl, Real.le_log_iff_exp_le hKΛ]
      exact (div_le_iff₀' hK₁).1 h2
    have hq0 : 0 ≤ q := (Nat.cast_nonneg _).trans hLq
    refine ⟨⌊q⌋₊, Nat.le_floor hLq, ?_⟩
    have hfl := Nat.floor_le hq0
    have hlf := (Nat.lt_floor_add_one q).le
    set L := ⌊q⌋₊
    -- the cost
    have hpow : ((3 : ℝ) ^ L) ^ d ≤ K₁ * Λ := by
      rw [← pow_mul, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
        ← Real.le_log_iff_exp_le hKΛ]
      push_cast
      have := (le_div_iff₀ hdl).1 hfl
      linarith only [this]
    have hcost : K * ((3 : ℝ) ^ L) ^ d / l ≤ 2 * a * Λ := by
      calc _ ≤ K * (K₁ * Λ) / l := by gcongr
        _ = _ := by rw [hK₁def, hadef]; field_simp
    -- the gain
    have hlogs : Real.log (2 + Λ) - l - |Real.log K₁| ≤ Real.log (K₁ * Λ) := by
      have h4 : Real.log (2 + Λ) ≤ l + Real.log Λ := by
        rw [hldef, ← Real.log_mul (by norm_num) hΛ0.ne']
        exact Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul hK₁.ne' hΛ0.ne']
      linarith only [h4, neg_abs_le (Real.log K₁)]
    have hgain : 2 * a * Λ * (Real.log (2 + Λ) - l - |Real.log K₁|) - cg / l * Λ ≤
        cg * L * Λ / l := by
      have h5 : cg / l * Λ * (q - 1) ≤ cg / l * Λ * L :=
        mul_le_mul_of_nonneg_left (by linarith only [hlf]) (by positivity)
      have h6 : cg / l * Λ * q = 2 * a * Λ * Real.log (K₁ * Λ) := by
        rw [hq, hadef]
        field_simp
      have h7 := mul_le_mul_of_nonneg_left hlogs (by positivity : 0 ≤ 2 * a * Λ)
      calc _ ≤ cg / l * Λ * L := by linarith only [h5, h6, h7]
        _ = _ := by ring
    have hlog0 : 0 ≤ a * Λ * Real.log (2 + Λ) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    rw [hbdef, hb₂def]
    linarith only [hcost, hgain, hlog0]

end QuenchedIntermittency.ShellLower
