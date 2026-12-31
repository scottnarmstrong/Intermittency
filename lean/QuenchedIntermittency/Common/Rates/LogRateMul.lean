module

public import QuenchedIntermittency.Common.Rates.LogRate

/-! # Logarithmic rates: constant and polynomial prefactors

If `x k ≥ b k · y k` with `log₃ b k / (k + 2) → s`, the `liminf` of the log rate of `x` is at least that of `y`
plus `s` (and dually for `limsup`). This covers the prefactors of *Quenched intermittency* such as
`c (N + 3)^{-C} 3^{-γ N}` (`qicommon_tendsto_logb_polyExp`); in the `ε`-form of `LogRate` they would each need
a separate absorption argument. -/

public section

open Filter Topology

namespace QuenchedIntermittency.Common

/-- `log₃ b / (k+2) → s` for `b k = c (k+3)^C 3^{s (k+2)}`, `c > 0`: polynomial and constant factors
do not change a log rate. -/
theorem qicommon_tendsto_logb_polyExp {c : ℝ} (hc : 0 < c) (C s : ℝ) :
    Tendsto (fun k : ℕ ↦ Real.logb 3 (c * ((k : ℝ) + 3) ^ C * (3 : ℝ) ^ (s * ((k : ℝ) + 2))) /
      ((k : ℝ) + 2)) atTop (𝓝 s) := by
  have hlog : Tendsto (fun k : ℕ ↦ Real.log ((k : ℝ) + 3) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (3 : ℝ))))
    refine this.congr fun k ↦ ?_
    simp only [Function.comp_apply, pow_one]
    ring_nf
  have hlogb : Tendsto (fun k : ℕ ↦ Real.logb 3 ((k : ℝ) + 3) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    simpa [Real.logb, div_right_comm] using hlog.div_const (Real.log 3)
  have hconst : Tendsto (fun k : ℕ ↦ Real.logb 3 c / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hsum := (hconst.add (hlogb.const_mul C)).add
    (tendsto_const_nhds (x := s) |>.congr' (f₁ := fun _ : ℕ ↦ s) EventuallyEq.rfl)
  have heq : ∀ k : ℕ, Real.logb 3 (c * ((k : ℝ) + 3) ^ C * (3 : ℝ) ^ (s * ((k : ℝ) + 2))) /
      ((k : ℝ) + 2) = Real.logb 3 c / ((k : ℝ) + 2) + C * (Real.logb 3 ((k : ℝ) + 3) / ((k : ℝ) + 2)) + s := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul hc.ne' (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos h3, Real.logb_rpow (by norm_num) (by norm_num)]
    field_simp
  simpa [heq] using hsum

private lemma logRate_mul_eq {b : ℝ} (hb : 0 < b) (y : ENNReal) (k : ℕ) :
    ENNReal.log (ENNReal.ofReal b * y) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) =
      ((Real.logb 3 b / ((k : ℝ) + 2) : ℝ) : EReal) +
        ENNReal.log y * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) := by
  rw [ENNReal.log_mul_add, ENNReal.log_ofReal_of_pos hb,
    EReal.right_distrib_of_nonneg_of_ne_top (qicommon_logRate_coeff_nonneg k) (EReal.coe_ne_top _),
    ← EReal.coe_mul]
  congr 2
  simp only [Real.logb, div_eq_mul_inv, mul_inv]
  ring

/-- Lower rate with a prefactor: if `x k ≥ b k · y k` eventually, `log₃ b k / (k+2) → s` and
`liminf` of the log rate of `y` is at least `a`, then that of `x` is at least `a + s`. -/
theorem qicommon_liminf_logRate_ge_of_mul {x y : ℕ → ENNReal} {a s : ℝ} (b : ℕ → ℝ)
    (hb : Tendsto (fun k : ℕ ↦ Real.logb 3 (b k) / ((k : ℝ) + 2)) atTop (𝓝 s))
    (hbpos : ∀ᶠ k in atTop, 0 < b k)
    (hxy : ∀ᶠ k in atTop, ENNReal.ofReal (b k) * y k ≤ x k)
    (hy : (a : EReal) ≤
      liminf (fun k : ℕ ↦ ENNReal.log (y k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop) :
    ((a + s : ℝ) : EReal) ≤
      liminf (fun k : ℕ ↦ ENNReal.log (x k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop := by
  by_contra hlt
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
  have hε : 0 < a + s - r := sub_pos.2 (by exact_mod_cast hr2)
  have hy' : ∀ᶠ k : ℕ in atTop, ((a - (a + s - r) / 2 : ℝ) : EReal) <
      ENNReal.log (y k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le (by exact_mod_cast (by linarith : a - (a + s - r) / 2 < a)) hy)
  have hb' := hb.eventually (lt_mem_nhds (show s - (a + s - r) / 2 < s by linarith))
  have key : ∀ᶠ k : ℕ in atTop, (r : EReal) ≤
      ENNReal.log (x k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) := by
    filter_upwards [hy', hb', hbpos, hxy] with k h1 h2 h3 h4
    calc (r : EReal) = ((s - (a + s - r) / 2 : ℝ) : EReal) + ((a - (a + s - r) / 2 : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
      _ ≤ ((Real.logb 3 (b k) / ((k : ℝ) + 2) : ℝ) : EReal) +
          ENNReal.log (y k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) :=
          add_le_add (by exact_mod_cast h2.le) h1.le
      _ = _ := (logRate_mul_eq h3 (y k) k).symm
      _ ≤ _ := qicommon_logRate_mono h4 k
  have := le_liminf_of_le (f := atTop) (by isBoundedDefault) key
  exact absurd (hr1.trans_le this) (lt_irrefl _)


/-- Lower rate of a power: if `x k ≥ (y k)^t` eventually (`t > 0`) and `liminf` of the log rate of `y` is at
least `a`, then that of `x` is at least `t a` (Step 2 of the proof of Theorem 3.3, `(p/r) ξ_r`). -/
theorem qicommon_liminf_logRate_ge_of_rpow {x y : ℕ → ENNReal} {a t : ℝ} (ht : 0 < t)
    (hxy : ∀ᶠ k in atTop, y k ^ t ≤ x k)
    (hy : (a : EReal) ≤
      liminf (fun k : ℕ ↦ ENNReal.log (y k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop) :
    ((t * a : ℝ) : EReal) ≤
      liminf (fun k : ℕ ↦ ENNReal.log (x k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop := by
  by_contra hlt
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
  have hra : r / t < a := by
    rw [div_lt_iff₀ ht]; exact_mod_cast (by linarith [(by exact_mod_cast hr2 : r < t * a)])
  have hy' : ∀ᶠ k : ℕ in atTop, ((r / t : ℝ) : EReal) <
      ENNReal.log (y k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) :=
    eventually_lt_of_lt_liminf (lt_of_lt_of_le (by exact_mod_cast hra) hy)
  have key : ∀ᶠ k : ℕ in atTop, (r : EReal) ≤
      ENNReal.log (x k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) := by
    filter_upwards [hy', hxy] with k h1 h2
    calc (r : EReal) = (t : EReal) * ((r / t : ℝ) : EReal) := by
          rw [← EReal.coe_mul]; congr 1; field_simp
      _ ≤ (t : EReal) * (ENNReal.log (y k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) :=
          mul_le_mul_of_nonneg_left h1.le (by exact_mod_cast ht.le)
      _ = ENNReal.log (y k ^ t) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) := by
          rw [ENNReal.log_rpow, mul_assoc]
      _ ≤ _ := qicommon_logRate_mono h2 k
  have := le_liminf_of_le (f := atTop) (by isBoundedDefault) key
  exact absurd (hr1.trans_le this) (lt_irrefl _)

end QuenchedIntermittency.Common
