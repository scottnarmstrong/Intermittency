module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.EReal.Lemmas

/-! # Logarithmic rates in `EReal` (*Quenched intermittency*)

*Quenched intermittency* writes `N⁻¹ log₃ x` as `ENNReal.log x * ((N * Real.log 3)⁻¹ : ℝ)` in `EReal` (with
`N = k + 2`), so that `log 0 = -∞` and there is no junk value. *The intermittent field*'s results use
`Real.logb 3 (x k).toReal / (k + 2)`. This file is the bridge: the pointwise identity, convergence, and the
`liminf`/`limsup` bounds from the `ε`-forms `3^{(a ∓ ε) N} ≤ x ≤ 3^{(a ± ε) N}` (in which `x k = 0` is
allowed). -/

public section

open Filter Topology

namespace QuenchedIntermittency.Common

/-- The two forms of the logarithmic rate agree at a point: for `0 < x < ⊤`,
`log x · (N log 3)⁻¹ = log₃ x.toReal / N` in `EReal`. -/
theorem qicommon_logRate_eq {x : ENNReal} (h0 : 0 < x) (htop : x < ⊤) (N : ℝ) :
    ENNReal.log x * (((N * Real.log 3)⁻¹ : ℝ) : EReal) = ((Real.logb 3 x.toReal / N : ℝ) : EReal) := by
  rw [ENNReal.log_pos_real h0.ne' htop.ne, ← EReal.coe_mul]
  congr 1
  simp only [Real.logb, div_eq_mul_inv, mul_inv]
  ring

/-- The two forms of the logarithmic rate agree in the limit: a limit of `log₃ (x k).toReal / (k + 2)` is the
`EReal` limit of `log (x k) · ((k + 2) log 3)⁻¹`, provided `0 < x k < ⊤` eventually. -/
theorem qicommon_tendsto_logRate {x : ℕ → ENNReal} {a : ℝ}
    (hpos : ∀ᶠ k in atTop, 0 < x k ∧ x k < ⊤)
    (h : Tendsto (fun k : ℕ ↦ Real.logb 3 (x k).toReal / ((k : ℝ) + 2)) atTop (𝓝 a)) :
    Tendsto (fun k : ℕ ↦ ENNReal.log (x k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop
      (𝓝 (a : EReal)) :=
  ((continuous_coe_real_ereal.tendsto a).comp h).congr' <|
    hpos.mono fun _ hk ↦ (qicommon_logRate_eq hk.1 hk.2 _).symm

/-- The coefficient `((k+2) log 3)⁻¹` of the log rate is nonnegative in `EReal`. -/
theorem qicommon_logRate_coeff_nonneg (k : ℕ) :
    (0 : EReal) ≤ ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) := by
  have : (0 : ℝ) ≤ (((k : ℝ) + 2) * Real.log 3)⁻¹ :=
    inv_nonneg.2 (mul_nonneg (by positivity) (Real.log_pos (by norm_num)).le)
  exact_mod_cast this

/-- The log rate `log x · ((k+2) log 3)⁻¹` is monotone in `x`. -/
theorem qicommon_logRate_mono {x y : ENNReal} (h : x ≤ y) (k : ℕ) :
    ENNReal.log x * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) ≤
      ENNReal.log y * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) :=
  mul_le_mul_of_nonneg_right (ENNReal.log_le_log h) (qicommon_logRate_coeff_nonneg k)

private lemma logRate_ofReal_rpow (s : ℝ) (k : ℕ) :
    ENNReal.log (ENNReal.ofReal ((3 : ℝ) ^ (s * ((k : ℝ) + 2)))) *
      ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ) = (s : EReal) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [ENNReal.log_ofReal_of_pos (by positivity), Real.log_rpow (by norm_num), ← EReal.coe_mul]
  congr 1
  field_simp

/-- Lower rate bound from the `ε`-form: if `3^{(a-ε)(k+2)} ≤ x k` eventually for every `ε > 0`
(`x k = 0` is allowed for finitely many `k`), then `a ≤ liminf_k log₃ x k / (k + 2)` in `EReal`. -/
theorem qicommon_liminf_logRate_ge {x : ℕ → ENNReal} {a : ℝ}
    (h : ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      ENNReal.ofReal ((3 : ℝ) ^ ((a - ε) * ((k : ℝ) + 2))) ≤ x k) :
    (a : EReal) ≤
      liminf (fun k : ℕ ↦ ENNReal.log (x k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop := by
  by_contra hlt
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hlt)
  have hε : 0 < a - r := sub_pos.2 (by exact_mod_cast hr2)
  have := le_liminf_of_le (f := atTop) (by isBoundedDefault)
    ((h _ hε).mono fun k hk ↦ (logRate_ofReal_rpow _ k).symm.le.trans (qicommon_logRate_mono hk k))
  have h2 : ((a - (a - r) : ℝ) : EReal) = r := by simp
  rw [h2] at this
  exact absurd (hr1.trans_le this) (lt_irrefl _)

/-- Upper rate bound from the `ε`-form: if `x k ≤ 3^{(a+ε)(k+2)}` eventually for every `ε > 0`,
then `limsup_k log₃ x k / (k + 2) ≤ a` in `EReal`. -/
theorem qicommon_limsup_logRate_le {x : ℕ → ENNReal} {a : ℝ}
    (h : ∀ ε > 0, ∀ᶠ k : ℕ in atTop,
      x k ≤ ENNReal.ofReal ((3 : ℝ) ^ ((a + ε) * ((k : ℝ) + 2)))) :
    limsup (fun k : ℕ ↦ ENNReal.log (x k) * ((((k : ℝ) + 2) * Real.log 3)⁻¹ : ℝ)) atTop ≤
      (a : EReal) := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨r, hr1, hr2⟩ := EReal.lt_iff_exists_real_btwn.1 hb
  have hε : 0 < r - a := sub_pos.2 (by exact_mod_cast hr1)
  have := limsup_le_of_le (f := atTop) (by isBoundedDefault)
    ((h _ hε).mono fun k hk ↦ (qicommon_logRate_mono hk k).trans (logRate_ofReal_rpow _ k).le)
  have h2 : ((a + (r - a) : ℝ) : EReal) = r := by simp
  rw [h2] at this
  exact this.trans hr2.le

end QuenchedIntermittency.Common
