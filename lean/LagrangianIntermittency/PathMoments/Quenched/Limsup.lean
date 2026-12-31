module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # The `EReal` limsup of an eventual exponential bound (`sections/09-path.tex:165-169`)

`Z_m ≤ e^{c + a (m-n) log 3}` eventually gives `limsup log Z_m / ((m-n) log 3) ≤ a` in `EReal`; for
`0 < p ≤ q` and `Z^p_m ≤ (Z^q_m)^{p/q}` the order `p` inherits the bound `(p/q) a`; and the two limit
passages `η ↓ 0` and `q ↓ p`. -/

public section

open Filter Topology

namespace LagrangianIntermittency.PathMoments

/-- `Z_m ≤ exp (c + a L_m)` eventually, `L_m = (m - n) log 3`, bounds the limsup by `a`. -/
theorem ljquen_limsup_le (n : ℤ) (Z : ℤ → ENNReal) {c a : ℝ}
    (h : ∀ᶠ m : ℤ in atTop, Z m ≤
      ENNReal.ofReal (Real.exp (c + a * (((m - n : ℤ) : ℝ) * Real.log 3)))) :
    limsup (fun m : ℤ ↦ ENNReal.log (Z m) * ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop ≤
      (a : EReal) := by
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hL : Tendsto (fun m : ℤ ↦ (((m - n : ℤ) : ℝ) * Real.log 3)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (Tendsto.atTop_mul_const hl3 ?_)
    exact tendsto_intCast_atTop_atTop.comp (tendsto_atTop_add_const_right atTop (-n) tendsto_id)
  have hu : Tendsto (fun m : ℤ ↦ ((c * (((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ + a : ℝ) : EReal))
      atTop (𝓝 (a : EReal)) :=
    EReal.tendsto_coe.2 (by simpa using (hL.const_mul c).add_const a)
  refine (limsup_le_limsup ?_).trans hu.limsup_eq.le
  filter_upwards [h, eventually_gt_atTop n] with m hm hmn
  have hpos : (0 : ℝ) < ((m - n : ℤ) : ℝ) * Real.log 3 :=
    mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < m - n)) hl3
  have h1 : ENNReal.log (Z m) ≤ ((c + a * (((m - n : ℤ) : ℝ) * Real.log 3) : ℝ) : EReal) := by
    refine (ENNReal.log_le_log hm).trans (le_of_eq ?_)
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  refine (mul_le_mul_of_nonneg_right h1 (EReal.coe_nonneg.2 (inv_nonneg.2 hpos.le))).trans ?_
  rw [← EReal.coe_mul]
  refine EReal.coe_le_coe_iff.2 (le_of_eq ?_)
  field_simp

/-- From `Z^p_m ≤ (Z^q_m)^{p/q}` and an eventual bound on `Z^q`, the limsup of order `p` is at most
`(p/q) a`. -/
theorem ljquen_limsup_le_of_rpow (n : ℤ) {Zp Zq : ℤ → ENNReal} {p q c a : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) (hle : ∀ m, Zp m ≤ Zq m ^ (p / q))
    (h : ∀ᶠ m : ℤ in atTop, Zq m ≤
      ENNReal.ofReal (Real.exp (c + a * (((m - n : ℤ) : ℝ) * Real.log 3)))) :
    limsup (fun m : ℤ ↦ ENNReal.log (Zp m) * ((((m - n : ℤ) : ℝ) * Real.log 3)⁻¹ : ℝ)) atTop ≤
      ((p / q * a : ℝ) : EReal) := by
  have hq : 0 < q := hp.trans_le hpq
  refine ljquen_limsup_le n Zp (c := p / q * c) ?_
  filter_upwards [h] with m hm
  refine (hle m).trans ((ENNReal.rpow_le_rpow hm (div_pos hp hq).le).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
  congr 2
  ring

/-- `η ↓ 0`: `x ≤ a + b/(k+1)` for every `k` gives `x ≤ a`. -/
theorem ljquen_le_of_forall_nat {x : EReal} {a b : ℝ}
    (h : ∀ k : ℕ, x ≤ ((a + b * (1 / ((k : ℝ) + 1)) : ℝ) : EReal)) : x ≤ (a : EReal) := by
  have ht : Tendsto (fun k : ℕ ↦ a + b * (1 / ((k : ℝ) + 1))) atTop (𝓝 a) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul b).const_add a
  exact ge_of_tendsto' (EReal.tendsto_coe.2 ht) h

/-- `q ↓ p`: a bound `x ≤ g q` for the orders `q ∈ T`, `q ≥ p`, with `g` continuous at `p`, where `T`
contains `p_♯` and the rationals of `[2, p_♯]`, gives `x ≤ g p` for `p ≤ p_♯`. -/
theorem ljquen_le_of_forall_order {x : EReal} {p ps : ℝ} {T : Set ℝ} {g : ℝ → ℝ}
    (hpp : p ≤ ps) (hps : ps ∈ T) (hT : ∀ q : ℚ, p < q → (q : ℝ) ≤ ps → (q : ℝ) ∈ T)
    (hg : ContinuousAt g p) (h : ∀ q ∈ T, p ≤ q → x ≤ (g q : EReal)) : x ≤ (g p : EReal) := by
  rcases hpp.eq_or_lt with rfl | hlt
  · exact h _ hps le_rfl
  by_contra hx
  obtain ⟨y, hy1, hy2⟩ := EReal.lt_iff_exists_real_btwn.1 (not_le.1 hx)
  have hy : g p < y := by exact_mod_cast hy1
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hg (y - g p) (by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min hlt (lt_add_of_pos_right p hδ))
  have hqT := hT q hq1 (hq2.le.trans (min_le_left _ _))
  have hgq : g q < y := by
    have := hball (x := q) (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [min_le_right ps (p + δ), lt_min_iff.1 hq2])
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.2]
  have := (h q hqT hq1.le).trans_lt (EReal.coe_lt_coe_iff.2 hgq)
  exact absurd (this.trans hy2) (lt_irrefl _)

end LagrangianIntermittency.PathMoments
