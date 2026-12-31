module

public import QuenchedIntermittency.Ext.UpdB.QuadrupoleGrowth.Readout
public import QuenchedIntermittency.Ext.UpdB.ShellQuadrupole.Main

/-!
# The choice of the constants

Step D6.2 of *Quenched intermittency* (`sections/13-bshells.tex:275`). The coefficients of
(e.bsD.exc), (e.bsD.slope) and (e.bsD.gain) are functions of the relative excess `t`. The constants
are chosen in the order `β`, `r₀`, `J`, `L_min`, `c_w`, so that these functions satisfy the
smallness conditions of the two-phase recursion.
-/

public section

open QuenchedIntermittency.ShellQuadrupole

namespace QuenchedIntermittency.QuadrupoleGrowth

/-- `Θ(t) = √(Lγ) + √L 3^{6L+6} √γ t`, the bound for the comparison error at relative excess `t`. -/
@[expose] noncomputable def comparisonError (L : ℕ) (γ t : ℝ) : ℝ :=
  √(L * γ) + √L * (3 : ℝ) ^ (6 * L + 6) * √γ * t

/-- `x_L = β L √γ`. -/
@[expose] noncomputable def growthScale (β : ℝ) (L : ℕ) (γ : ℝ) : ℝ := β * L * √γ

/-- `μ_gain = g (J - J₀ - 2) L_eff β √γ`. -/
@[expose] noncomputable def mainGain (d : ℕ) (g β : ℝ) (r₀ J L : ℕ) (γ : ℝ) : ℝ :=
  g * ((J : ℝ) - quadJ₀ d - 2) * effLength d r₀ J L * (β * √γ)

/-- The coefficient of `a_r` on the right of (e.bsD.exc). -/
@[expose] noncomputable def excCoeff (d : ℕ) (C β : ℝ) (J L : ℕ) (γ t : ℝ) : ℝ :=
  C * ((3 : ℝ) ^ J)⁻¹ * t + C * growthScale β L γ + C * √(J * L * γ) +
    C * volumeLoss d J * comparisonError L γ t

/-- The coefficient of `a_r` on the right of (e.bsD.slope). -/
@[expose] noncomputable def slopeCoeff (d : ℕ) (C β : ℝ) (J L : ℕ) (γ t : ℝ) : ℝ :=
  C * (t + J * growthScale β L γ + volumeLoss d J * comparisonError L γ t)

/-- The right side of (e.bsD.gain), with `μ = μ_gain`. -/
@[expose] noncomputable def gainCoeff (d : ℕ) (C β : ℝ) (r₀ J L : ℕ) (γ μ t : ℝ) : ℝ :=
  C * (t + growthScale β L γ) +
    C * (β ^ 2 * J + ((3 : ℝ) ^ r₀)⁻¹ + (J : ℝ) ^ 2 / L + γ * J * (L + J)) * growthScale β L γ +
    μ / 50 + C * volumeLoss d J * comparisonError L γ t

private theorem sq_le_three_pow (n : ℕ) : n ^ 2 ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> norm_num
    · rw [pow_succ 3]
      nlinarith

/-- The window `L ≤ |log₃ γ| / 14 - 1 / c_w` makes `L² 3^{6L} √γ` small. -/
theorem exists_window (K : ℝ) :
    ∃ cw : ℝ, 0 < cw ∧ cw ≤ 1 ∧ ∀ (L : ℕ) (γ : ℝ), 0 < γ → γ ≤ 1 →
      (L : ℝ) ≤ |Real.logb 3 γ| / 14 - cw⁻¹ → K * ((L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ) ≤ 1 := by
  have hm : 1 ≤ max 1 K := le_max_left _ _
  refine ⟨(max 1 K)⁻¹, by positivity, inv_le_one_of_one_le₀ hm, fun L γ hγ hγ1 hL ↦ ?_⟩
  set k := max 1 K
  rw [inv_inv, abs_of_nonpos (Real.logb_nonpos (by norm_num) hγ.le hγ1)] at hL
  have h1 : γ ≤ (3 : ℝ) ^ (2 * (-(7 * (L : ℝ) + k))) := by
    rw [← Real.logb_le_iff_le_rpow (by norm_num) hγ]
    linarith only [hL, hm]
  have h2 : √γ ≤ (3 : ℝ) ^ (-(7 * (L : ℝ) + k)) := by
    rw [Real.sqrt_le_left (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    refine h1.trans_eq ?_
    congr 1
    push_cast
    ring
  have h3 : k ≤ (3 : ℝ) ^ k := by
    have h := one_add_mul_self_le_rpow_one_add (s := 2) (by norm_num) hm
    norm_num at h
    linarith only [h, hm]
  have h4 : (L : ℝ) ^ 2 ≤ (3 : ℝ) ^ L := by exact_mod_cast sq_le_three_pow L
  have h5 : (3 : ℝ) ^ (-(7 * (L : ℝ) + k)) = ((3 : ℝ) ^ L * (3 : ℝ) ^ (6 * L) * (3 : ℝ) ^ k)⁻¹ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), ← pow_add,
      ← Real.rpow_natCast 3 (L + 6 * L)]
    congr 3
    push_cast
    ring
  have h6 : (L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ ≤ ((3 : ℝ) ^ k)⁻¹ := by
    calc _ ≤ (3 : ℝ) ^ L * (3 : ℝ) ^ (6 * L) *
          ((3 : ℝ) ^ L * (3 : ℝ) ^ (6 * L) * (3 : ℝ) ^ k)⁻¹ := by
          rw [← h5]; gcongr
      _ = _ := by field_simp
  have h7 : 0 ≤ (L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ := by positivity
  calc _ ≤ k * (L ^ 2 * 3 ^ (6 * L) * √γ) := mul_le_mul_of_nonneg_right (le_max_right _ _) h7
    _ ≤ (3 : ℝ) ^ k * ((3 : ℝ) ^ k)⁻¹ := mul_le_mul h3 h6 h7 (by positivity)
    _ = 1 := mul_inv_cancel₀ (by positivity)

/-- Products of powers of `√L`, `3^{6L}` and `√γ` which are at most `L² 3^{6L} √γ`. -/
theorem size_bounds {L : ℕ} (hL : 1 ≤ L) (s : ℝ) (hs : 0 ≤ s) :
    let P := (3 : ℝ) ^ (6 * L)
    let Y := (L : ℝ) ^ 2 * P * s
    s ≤ Y ∧ L * s ≤ Y ∧ L * √L * s ≤ Y ∧ L * P * s ≤ Y ∧ √L * P * s ≤ Y ∧
      L * (L * √L * s) ≤ Y ∧ L * (L * s) ≤ Y ∧ L * (√L * s) ≤ Y ∧ L * (√L * P * s) ≤ Y := by
  intro P Y
  have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hq1 : 1 ≤ √(L : ℝ) := Real.one_le_sqrt.2 hl
  have hql : √(L : ℝ) ≤ L := Real.sqrt_le_self_iff.2 (Or.inr hl)
  have hP : (L : ℝ) ≤ P := by
    have h : (L : ℝ) < 3 ^ L := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 3)
    exact h.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hP1 := hl.trans hP
  have key (x : ℝ) (hx : x ≤ (L : ℝ) ^ 2 * P) : x * s ≤ Y := mul_le_mul_of_nonneg_right hx hs
  have hl2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith only [hl]
  have hll : (L : ℝ) * √L ≤ (L : ℝ) ^ 2 := by nlinarith only [hql, hl]
  have h0 : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
  have a1 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 * P := le_mul_of_one_le_right h0 hP1
  have hP0 : 0 ≤ P := by positivity
  refine ⟨?_, key _ (hl2.trans a1), key _ (hll.trans a1),
    key _ (mul_le_mul_of_nonneg_right hl2 hP0),
    key _ (mul_le_mul_of_nonneg_right (hql.trans hl2) hP0), ?_, ?_, ?_, ?_⟩
  · simpa only [one_mul] using key 1 (hl.trans (hl2.trans a1))
  · have := key (L * (L * √L)) (by
      have h := mul_le_mul_of_nonneg_left (hql.trans hP) h0
      linarith only [h])
    linarith only [this]
  · have := key (L * L) (by linarith only [a1])
    linarith only [this]
  · have := key (L * √L) (hll.trans a1)
    linarith only [this]
  · have := key (L * √L * P) (mul_le_mul_of_nonneg_right hll hP0)
    linarith only [this]

private theorem comparisonError_eq {L : ℕ} (γ t : ℝ) :
    comparisonError L γ t = √L * √γ + 729 * (√L * (3 : ℝ) ^ (6 * L) * √γ) * t := by
  rw [comparisonError, Real.sqrt_mul (Nat.cast_nonneg L), pow_add,
    show (3 : ℝ) ^ 6 = 729 by norm_num]
  ring

/-- The excess coefficient in the first phase, and hence in the second. -/
theorem excCoeff_le {d : ℕ} {C C' β : ℝ} {J L : ℕ} {γ t : ℝ} (hC : 0 ≤ C) (hL : 1 ≤ L)
    (hJ : C * ((3 : ℝ) ^ J)⁻¹ ≤ 1 / 8)
    (hroot : √J + volumeLoss d J ≤ β * √L) (hC' : 0 ≤ C')
    (hwin : 729 * volumeLoss d J * C' * ((L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ) ≤ β)
    (h0 : 0 ≤ t) (ht : t ≤ C' * (L * √L * √γ)) :
    excCoeff d C β J L γ t ≤ t / 8 + 3 / 8 * (8 * C * growthScale β L γ) := by
  have hW : 0 ≤ volumeLoss d J := zero_le_one.trans (one_le_volumeLoss d J)
  have hs := Real.sqrt_nonneg γ
  have hl := Real.sqrt_nonneg (L : ℝ)
  have hsq : √(L : ℝ) * √L = L := Real.mul_self_sqrt (Nat.cast_nonneg L)
  obtain ⟨-, -, -, b4, -⟩ := size_bounds hL (√γ) hs
  rw [excCoeff, comparisonError_eq, growthScale, Real.sqrt_mul (by positivity),
    Real.sqrt_mul (Nat.cast_nonneg J)]
  have h1 := mul_le_mul_of_nonneg_right hJ h0
  have h2 : C * (√J * √L * √γ) + C * volumeLoss d J * (√L * √γ) ≤ C * (β * L * √γ) := by
    have := mul_le_mul_of_nonneg_left hroot (by positivity : 0 ≤ C * (√L * √γ))
    calc _ = C * (√L * √γ) * (√J + volumeLoss d J) := by ring
      _ ≤ _ := this
      _ = C * β * √γ * (√L * √L) := by ring
      _ = _ := by rw [hsq]; ring
  have h3 : volumeLoss d J * (729 * (√L * (3 : ℝ) ^ (6 * L) * √γ) * t) ≤ β * L * √γ := by
    calc _ = 729 * volumeLoss d J * (√L * (3 : ℝ) ^ (6 * L) * √γ) * t := by ring
      _ ≤ 729 * volumeLoss d J * (√L * (3 : ℝ) ^ (6 * L) * √γ) * (C' * (L * √L * √γ)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = 729 * volumeLoss d J * C' * ((√L * √L) * (3 : ℝ) ^ (6 * L) * √γ) * (L * √γ) := by ring
      _ = 729 * volumeLoss d J * C' * (L * (3 : ℝ) ^ (6 * L) * √γ) * (L * √γ) := by rw [hsq]
      _ ≤ β * (L * √γ) := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hwin) (by positivity)
        exact mul_le_mul_of_nonneg_left b4 (by positivity)
      _ = _ := by ring
  have h4 := mul_le_mul_of_nonneg_left h3 hC
  linarith only [h1, h2, h4]

/-- The slope coefficient in the first phase. -/
theorem slopeCoeff_le {d : ℕ} {C C' β Q : ℝ} {J L q₀ : ℕ} {γ t : ℝ} (hC : 0 ≤ C)
    (hL : 1 ≤ L) (hβ1 : β ≤ 1) (hC' : 0 ≤ C') (hq : 1 ≤ q₀) (hQ : (q₀ : ℝ) ≤ Q * L)
    (hwin : 100 * Q * C * (C' + J + volumeLoss d J + 729 * volumeLoss d J) *
      ((L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ) ≤ 1)
    (ht : t ≤ C' * (L * √L * √γ)) (ht1 : t ≤ 1) :
    slopeCoeff d C β J L γ t ≤ 1 / (100 * q₀) := by
  have hW : 0 ≤ volumeLoss d J := zero_le_one.trans (one_le_volumeLoss d J)
  have hs := Real.sqrt_nonneg γ
  have hl := Real.sqrt_nonneg (L : ℝ)
  have hq' : (0 : ℝ) < q₀ := by exact_mod_cast hq
  have hl0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hQ0 : 0 ≤ Q := by
    by_contra h
    linarith only [hQ, hq', mul_neg_of_neg_of_pos (not_le.1 h) hl0]
  obtain ⟨-, -, -, -, -, b6, b7, b8, b9⟩ := size_bounds hL (√γ) hs
  set Y := (L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ
  rw [le_div_iff₀ (by positivity), slopeCoeff, comparisonError_eq, growthScale]
  have hb : t + J * (β * L * √γ) + volumeLoss d J * (√L * √γ +
      729 * (√L * (3 : ℝ) ^ (6 * L) * √γ) * t) ≤
      C' * (L * √L * √γ) + J * (L * √γ) + volumeLoss d J * (√L * √γ) +
        729 * volumeLoss d J * (√L * (3 : ℝ) ^ (6 * L) * √γ) := by
    have e1 : J * (β * L * √γ) ≤ J * (L * √γ) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg J)
      rw [mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hβ1
    have e2 := mul_le_mul_of_nonneg_left ht1
      (by positivity : 0 ≤ 729 * volumeLoss d J * (√L * (3 : ℝ) ^ (6 * L) * √γ))
    linarith only [e1, e2, ht]
  have hb2 : L * (C' * (L * √L * √γ) + J * (L * √γ) + volumeLoss d J * (√L * √γ) +
        729 * volumeLoss d J * (√L * (3 : ℝ) ^ (6 * L) * √γ)) ≤
      (C' + J + volumeLoss d J + 729 * volumeLoss d J) * Y := by
    have c1 := mul_le_mul_of_nonneg_left b6 hC'
    have c2 := mul_le_mul_of_nonneg_left b7 (Nat.cast_nonneg (α := ℝ) J)
    have c3 := mul_le_mul_of_nonneg_left b8 hW
    have c4 := mul_le_mul_of_nonneg_left b9 (by positivity : 0 ≤ 729 * volumeLoss d J)
    linarith only [c1, c2, c3, c4]
  set T := C' * (L * √L * √γ) + J * (L * √γ) + volumeLoss d J * (√L * √γ) +
        729 * volumeLoss d J * (√L * (3 : ℝ) ^ (6 * L) * √γ) with hT
  have hT0 : 0 ≤ T := by positivity
  calc _ ≤ C * T * (100 * q₀) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC) (by positivity)
    _ ≤ C * T * (100 * (Q * L)) :=
        mul_le_mul_of_nonneg_left (by linarith only [hQ]) (by positivity)
    _ = 100 * Q * C * (L * T) := by ring
    _ ≤ 100 * Q * C * ((C' + J + volumeLoss d J + 729 * volumeLoss d J) * Y) :=
        mul_le_mul_of_nonneg_left hb2 (by positivity)
    _ ≤ 1 := by linarith only [hwin]

/-- The gain error in the second phase, with `ε = 10⁻⁴ g`. -/
theorem gainCoeff_le {d : ℕ} {C β g μ : ℝ} {r₀ J L : ℕ} {γ t : ℝ} (hC : 0 ≤ C)
    (hL : 1 ≤ L) (hJ1 : 1 ≤ J) (hβ0 : 0 ≤ β) (hg : 0 < g)
    (hμ : g / 4 * J * growthScale β L γ ≤ μ)
    (hβ : C * β ^ 2 ≤ g / 10000) (hr₀ : C * ((3 : ℝ) ^ r₀)⁻¹ ≤ g / 10000)
    (hJ : C * (8 * C + 1) ≤ g / 10000 * J) (hJL : C * J ≤ g / 10000 * L)
    (hγL : C * (γ * (L + J)) ≤ g / 10000)
    (hroot : C * volumeLoss d J ≤ g / 10000 * β * √L)
    (hwin : 5832 * C ^ 2 * volumeLoss d J * ((L : ℝ) ^ 2 * (3 : ℝ) ^ (6 * L) * √γ) ≤ g / 10000)
    (ht : t ≤ 8 * C * growthScale β L γ) :
    gainCoeff d C β r₀ J L γ μ t ≤ μ / 16 := by
  have hW : 0 ≤ volumeLoss d J := zero_le_one.trans (one_le_volumeLoss d J)
  have hs := Real.sqrt_nonneg γ
  have hl := Real.sqrt_nonneg (L : ℝ)
  have hsq : √(L : ℝ) * √L = L := Real.mul_self_sqrt (Nat.cast_nonneg L)
  have hl0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hj1 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  have hj0 : (0 : ℝ) ≤ J := zero_le_one.trans hj1
  obtain ⟨-, -, -, -, b5, -⟩ := size_bounds hL (√γ) hs
  set ε := g / 10000 with hε
  have hε0 : 0 < ε := by positivity
  set x := growthScale β L γ with hx
  have hx0 : 0 ≤ x := by rw [hx, growthScale]; positivity
  have hεx : 0 ≤ ε * x := by positivity
  have hεJ : ε * x ≤ ε * x * J := le_mul_of_one_le_right hεx hj1
  have e1 : C * (t + x) ≤ ε * x * J := by
    have h1 := mul_le_mul_of_nonneg_left ht hC
    have h2 := mul_le_mul_of_nonneg_right hJ hx0
    linarith only [h1, h2]
  have e2 : C * (β ^ 2 * J) * x ≤ ε * x * J := by
    have := mul_le_mul_of_nonneg_right hβ (by positivity : 0 ≤ (J : ℝ) * x)
    linarith only [this]
  have e3 : C * ((3 : ℝ) ^ r₀)⁻¹ * x ≤ ε * x * J :=
    (mul_le_mul_of_nonneg_right hr₀ hx0).trans hεJ
  have e4 : C * ((J : ℝ) ^ 2 / L) * x ≤ ε * x * J := by
    have h1 : C * ((J : ℝ) ^ 2 / L) ≤ ε * J := by
      rw [← mul_div_assoc, div_le_iff₀ hl0]
      have := mul_le_mul_of_nonneg_right hJL hj0
      linarith only [this]
    have := mul_le_mul_of_nonneg_right h1 hx0
    linarith only [this]
  have e5 : C * (γ * J * (L + J)) * x ≤ ε * x * J := by
    have := mul_le_mul_of_nonneg_right hγL (by positivity : 0 ≤ (J : ℝ) * x)
    linarith only [this]
  have e6 : C * volumeLoss d J * (√L * √γ) ≤ ε * x * J := by
    refine le_trans ?_ hεJ
    have := mul_le_mul_of_nonneg_right hroot (by positivity : 0 ≤ √(L : ℝ) * √γ)
    refine this.trans_eq ?_
    calc _ = ε * β * √γ * (√L * √L) := by ring
      _ = _ := by rw [hsq, hx, growthScale]; ring
  have e7 : C * volumeLoss d J * (729 * (√L * (3 : ℝ) ^ (6 * L) * √γ) * t) ≤ ε * x * J := by
    refine le_trans ?_ hεJ
    calc _ ≤ C * volumeLoss d J * (729 * (√L * (3 : ℝ) ^ (6 * L) * √γ) * (8 * C * x)) := by
          gcongr
      _ = 5832 * C ^ 2 * volumeLoss d J * (√L * (3 : ℝ) ^ (6 * L) * √γ) * x := by ring
      _ ≤ ε * x := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hwin) hx0
        exact mul_le_mul_of_nonneg_left b5 (by positivity)
  have e8 : ε * x * J ≤ 4 / 10000 * μ := by
    rw [hε]
    linarith only [hμ]
  have hμ0 : 0 ≤ μ := le_trans (by positivity) hμ
  rw [gainCoeff, comparisonError_eq, ← hx]
  linarith only [e1, e2, e3, e4, e5, e6, e7, e8, hμ0]

end QuenchedIntermittency.QuadrupoleGrowth
