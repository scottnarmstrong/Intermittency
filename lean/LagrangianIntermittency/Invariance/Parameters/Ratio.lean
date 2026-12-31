module

public import LagrangianIntermittency.Invariance.Parameters.Bounds

/-! # The parameters of §13: the diffusivity ratios `e.clt.ratio` and `e.clt.times`

`sections/10-clt.tex:61-66`. Given positive numbers `σ l` (the running diffusivity `σ̄_l`) with the two comparisons of
AZ `effectiveDiffusivity_comparisons` (the asymptotics (1.2) with error `ρ σ_l`, and Lemma 5.2(a)), we prove
`|σ_M/σ_n - 1| ≤ C √γ |log γ|` for `n ≤ M ≤ n + K + 1`, `τ_M/τ_n ≤ 162 γ^{-1/12}`, and the lower bounds
`τ_{n-j} ≥ ½ 9^{-j} τ_n`, `τ_{n+j} ≥ ½ 3^{7j/4} τ_n`, for `τ_l = 3^{2l}/σ_l` (`diffusiveTime`). -/

public section

namespace LagrangianIntermittency.Invariance

open Real

private theorem ltpar_exp_le {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) : exp a ≤ 1 + 2 * a := by
  have h := Real.add_one_le_exp (-a)
  have hp : 0 < exp (-a) := exp_pos _
  have : exp a * exp (-a) = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- The approximant `(ν² + c γ⁻¹ 3^{2γ l})^{1/2}` of (1.2) is nondecreasing in `l` and grows at most like
`3^{γ(l'-l)}`. -/
private theorem ltpar_approx_mono {ν c γ : ℝ} (hγ : 0 < γ) (hc : 0 < c) {l l' : ℤ} (hl : l ≤ l') :
    √(ν ^ 2 + c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ))) ≤ √(ν ^ 2 + c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l' : ℝ))) ∧
    √(ν ^ 2 + c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l' : ℝ))) ≤
      (3 : ℝ) ^ (γ * ((l' : ℝ) - l)) * √(ν ^ 2 + c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ))) := by
  have hll : (l : ℝ) ≤ l' := by exact_mod_cast hl
  have hp : 0 < c * γ⁻¹ := by positivity
  have hu : (1 : ℝ) ≤ (3 : ℝ) ^ (γ * ((l' : ℝ) - l)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hγ.le (by linarith))
  have hsplit : (3 : ℝ) ^ (2 * γ * (l' : ℝ)) =
      ((3 : ℝ) ^ (γ * ((l' : ℝ) - l))) ^ 2 * (3 : ℝ) ^ (2 * γ * (l : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have hmono : (3 : ℝ) ^ (2 * γ * (l : ℝ)) ≤ (3 : ℝ) ^ (2 * γ * (l' : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  refine ⟨Real.sqrt_le_sqrt (by nlinarith), ?_⟩
  have hpos : 0 ≤ ν ^ 2 + c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ)) := by positivity
  rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (3 : ℝ) ^ (γ * ((l' : ℝ) - l))), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [hsplit]
  nlinarith [sq_nonneg ν, sq_nonneg ((3 : ℝ) ^ (γ * ((l' : ℝ) - l)) - 1), mul_pos hp
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) (2 * γ * (l : ℝ)))]

/-- `(e.clt.ratio)`, general form: if `|σ_l - A_l| ≤ ρ σ_l` for the approximant `A_l` of (1.2) with
`ρ ≤ 1/3` and `a = γ (M - n) log 3 ≤ 1/2`, then `|σ_M/σ_n - 1| ≤ 3ρ + 4a` for `n ≤ M`. -/
theorem ltpar_sigma_ratio {σ : ℤ → ℝ} {ν c γ ρ : ℝ} (hγ : 0 < γ) (hc : 0 < c) (hσ : ∀ l, 0 < σ l)
    (happrox : ∀ l : ℤ, |σ l - √(ν ^ 2 + c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ)))| ≤ ρ * σ l)
    (hρ : ρ ≤ 1 / 3) {n M : ℤ} (hnM : n ≤ M) (ha : ((M : ℝ) - n) * (γ * Real.log 3) ≤ 1 / 2) :
    |σ M / σ n - 1| ≤ 3 * ρ + 4 * (((M : ℝ) - n) * (γ * Real.log 3)) := by
  set a : ℝ := ((M : ℝ) - n) * (γ * Real.log 3) with hadef
  have hMn : (n : ℝ) ≤ M := by exact_mod_cast hnM
  have ha0 : 0 ≤ a := mul_nonneg (by linarith) (mul_nonneg hγ.le (Real.log_nonneg (by norm_num)))
  have hρ0 : 0 ≤ ρ := by
    have := (abs_nonneg _).trans (happrox 0)
    exact nonneg_of_mul_nonneg_left this (hσ 0)
  obtain ⟨hm1, hm2⟩ := ltpar_approx_mono (ν := ν) hγ hc hnM
  have hu : (3 : ℝ) ^ (γ * ((M : ℝ) - n)) = exp a := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; rw [hadef]; ring
  have hu2 := ltpar_exp_le ha0 ha
  rw [hu] at hm2
  have hn := abs_le.1 (happrox n)
  have hM := abs_le.1 (happrox M)
  set An := √(ν ^ 2 + c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (n : ℝ)))
  set AM := √(ν ^ 2 + c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (M : ℝ)))
  have hσn := hσ n
  have hσM := hσ M
  have hq : σ M / σ n - 1 = (σ M - σ n) / σ n := by field_simp
  have hq1 : (1 - ρ) * σ M ≤ exp a * (1 + ρ) * σ n := by
    have : exp a * An ≤ exp a * ((1 + ρ) * σ n) :=
      mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
    nlinarith
  have hq2 : (1 - ρ) * σ n ≤ (1 + ρ) * σ M := by nlinarith
  have hup : σ M / σ n ≤ 1 + 3 * ρ + 4 * a := by
    rw [div_le_iff₀ hσn]
    have h1 : (1 - ρ) * (σ M) ≤ (1 + 2 * a) * (1 + ρ) * σ n := by
      refine hq1.trans ?_
      have : exp a * (1 + ρ) ≤ (1 + 2 * a) * (1 + ρ) := mul_le_mul_of_nonneg_right hu2 (by linarith)
      nlinarith
    have h2 : (1 + ρ) * (1 + 2 * a) ≤ (1 + 3 * ρ + 4 * a) * (1 - ρ) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 3 * ρ) (by linarith : (0 : ℝ) ≤ ρ + 2 * a)]
    have h3 : (1 - ρ) * σ M ≤ (1 + 3 * ρ + 4 * a) * (1 - ρ) * σ n := by nlinarith
    exact le_of_mul_le_mul_left (by nlinarith) (by linarith : (0 : ℝ) < 1 - ρ)
  have hlow : 1 - 2 * ρ ≤ σ M / σ n := by
    rw [le_div_iff₀ hσn]
    have h1 : (1 - 2 * ρ) * (1 + ρ) ≤ 1 - ρ := by nlinarith
    have : (1 - 2 * ρ) * (1 + ρ) * σ M ≤ (1 - ρ) * σ M := by nlinarith
    nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- `(e.clt.ratio)`: with `ρ = C_ρ √γ |log γ|` the error in (1.2), `γ ≤ 1/4`, `n ≤ M ≤ n + K + 1` and
`K ≤ ⌈|log₃ γ|/24⌉`: `|σ_M/σ_n - 1| ≤ (3 C_ρ + 12) √γ |log γ|` (the constant `C` of `10:63`), under the
smallness `(3 C_ρ + 12) √γ |log γ| ≤ 1/2` (take `C_ρ := 3 C_ρ' + 12` in `ltpar_exists_thresholds`). -/
theorem ltpar_ratio_main {σ : ℤ → ℝ} {ν c γ Cρ : ℝ} (hγ : 0 < γ) (hγ4 : γ ≤ 1 / 4) (hc : 0 < c)
    (hσ : ∀ l, 0 < σ l)
    (happrox : ∀ l : ℤ, |σ l - √(ν ^ 2 + c * γ⁻¹ * (3 : ℝ) ^ (2 * γ * (l : ℝ)))| ≤
      Cρ * √γ * |Real.log γ| * σ l)
    (hsmall : (3 * Cρ + 12) * √γ * |Real.log γ| ≤ 1 / 2)
    {n M K : ℤ} (hnM : n ≤ M) (hMK : M - n ≤ K + 1) (hK : K ≤ ⌈|logb 3 γ| / 24⌉) :
    |σ M / σ n - 1| ≤ (3 * Cρ + 12) * √γ * |Real.log γ| := by
  have hL : 0 ≤ |Real.log γ| := abs_nonneg _
  have hx : 0 ≤ √γ * |Real.log γ| := mul_nonneg (Real.sqrt_nonneg _) hL
  have hCρ : 0 ≤ Cρ := by
    have := (abs_nonneg _).trans (happrox 0)
    have h2 := nonneg_of_mul_nonneg_left this (hσ 0)
    by_contra hneg
    replace hneg := not_le.1 hneg
    have hpos : 0 < √γ := Real.sqrt_pos.2 hγ
    have hlpos : 0 < |Real.log γ| := abs_pos.2 (Real.log_ne_zero_of_pos_of_ne_one hγ (by linarith))
    nlinarith [mul_pos hpos hlpos]
  have hρ : Cρ * √γ * |Real.log γ| ≤ 1 / 3 := by nlinarith
  have hlog3 : Real.log 3 ≤ |Real.log γ| := by
    have h1 : Real.log γ ≤ Real.log (1 / 4) := Real.log_le_log hγ hγ4
    have h2 : Real.log (1 / 4) = -Real.log 4 := by rw [one_div, Real.log_inv]
    have h3 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have := neg_le_abs (Real.log γ)
    linarith
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hD : ((M : ℝ) - n) ≤ |logb 3 γ| / 24 + 2 := by
    have h1 : ((M - n : ℤ) : ℝ) ≤ ((K + 1 : ℤ) : ℝ) := by exact_mod_cast hMK
    have h2 : (K : ℝ) ≤ ⌈|logb 3 γ| / 24⌉ := by exact_mod_cast hK
    have h3 := Int.ceil_lt_add_one (|logb 3 γ| / 24)
    push_cast at h1
    linarith
  have hD0 : 0 ≤ (M : ℝ) - n := by
    have : (n : ℝ) ≤ M := by exact_mod_cast hnM
    linarith
  have hlogb : |logb 3 γ| * Real.log 3 = |Real.log γ| := by
    rw [Real.logb, abs_div, abs_of_pos hl3]; field_simp
  have ha : ((M : ℝ) - n) * (γ * Real.log 3) ≤ 3 * (γ * |Real.log γ|) := by
    have h1 : ((M : ℝ) - n) * (γ * Real.log 3) ≤ (|logb 3 γ| / 24 + 2) * (γ * Real.log 3) :=
      mul_le_mul_of_nonneg_right hD (by positivity)
    have h2 : (|logb 3 γ| / 24 + 2) * (γ * Real.log 3) =
        γ * |Real.log γ| / 24 + 2 * (γ * Real.log 3) := by rw [← hlogb]; ring
    have h3 : γ * Real.log 3 ≤ γ * |Real.log γ| := mul_le_mul_of_nonneg_left hlog3 hγ.le
    have : 0 ≤ γ * |Real.log γ| := by positivity
    linarith
  have hγs : γ ≤ √γ := by
    have hs1 : √γ ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    nlinarith [Real.sqrt_nonneg γ, Real.sq_sqrt hγ.le]
  have hγL : γ * |Real.log γ| ≤ √γ * |Real.log γ| := mul_le_mul_of_nonneg_right hγs hL
  have hsmall' : 3 * (γ * |Real.log γ|) ≤ 1 / 8 := by nlinarith
  have := ltpar_sigma_ratio (ν := ν) hγ hc hσ happrox hρ hnM (by linarith)
  refine this.trans ?_
  nlinarith

/-- `(e.clt.ratio)`, second part: `τ_M/τ_n = 9^{M-n} σ_n/σ_M ≤ 162 γ^{-1/12}` for `τ_l = 3^{2l}/σ_l`,
`n ≤ M ≤ n + K + 1`, `|σ_M/σ_n - 1| ≤ 1/2` and `9^{K+1} ≤ 81 γ^{-1/12}` (`ltpar_nine_zpow_K_le`). -/
theorem ltpar_tau_ratio_le {σ τ : ℤ → ℝ} {X : ℝ} (hσ : ∀ l, 0 < σ l)
    (hτ : ∀ l, τ l = (3 : ℝ) ^ (2 * l) / σ l) {n M K : ℤ} (hMK : M - n ≤ K + 1)
    (hrat : |σ M / σ n - 1| ≤ 1 / 2) (hX : (9 : ℝ) ^ (K + 1) ≤ 81 * X) :
    τ M / τ n ≤ 162 * X := by
  have h1 : σ n / σ M ≤ 2 := by
    have := (abs_le.1 hrat).1
    have hq : 0 < σ M / σ n := div_pos (hσ M) (hσ n)
    rw [show σ n / σ M = (σ M / σ n)⁻¹ by rw [inv_div]]
    rw [inv_le_comm₀ hq two_pos]
    linarith
  have e : τ M / τ n = (9 : ℝ) ^ (M - n) * (σ n / σ M) := by
    have h9 : ∀ l : ℤ, (3 : ℝ) ^ (2 * l) = 9 ^ l := fun l ↦ by rw [zpow_mul]; norm_num
    rw [hτ, hτ, h9, h9, zpow_sub₀ (by norm_num)]
    field_simp [(hσ M).ne', (hσ n).ne']
  have h9 : (9 : ℝ) ^ (M - n) ≤ 9 ^ (K + 1) := zpow_le_zpow_right₀ (by norm_num) hMK
  rw [e]
  have h0 : 0 ≤ σ n / σ M := (div_pos (hσ n) (hσ M)).le
  have hX0 : 0 ≤ 81 * X := (zpow_pos (by norm_num : (0 : ℝ) < 9) (K + 1)).le.trans hX
  calc (9 : ℝ) ^ (M - n) * (σ n / σ M) ≤ 81 * X * 2 := mul_le_mul (h9.trans hX) h1 h0 hX0
    _ = 162 * X := by ring

/-- `(e.clt.times)`, first two bounds: with AZ Lemma 5.2(a) in the form `½ σ_{l'} ≤ σ_l` for `l' ≤ l`,
`τ_{n-j} ≥ ½ X⁻¹ τ_n` whenever `9^j ≤ X` (`X = k^{2/15}` for `n₁`, `X = N^{1/2}` for `n₂`). -/
theorem ltpar_tau_down {σ τ : ℤ → ℝ} {X : ℝ} (hσ : ∀ l, 0 < σ l)
    (hτ : ∀ l, τ l = (3 : ℝ) ^ (2 * l) / σ l) (hmono : ∀ l' l : ℤ, l' ≤ l → 1 / 2 * σ l' ≤ σ l)
    (n : ℤ) {j : ℕ} (hX : (9 : ℝ) ^ j ≤ X) : 1 / 2 * X⁻¹ * τ n ≤ τ (n - j) := by
  have h9 : ∀ l : ℤ, (3 : ℝ) ^ (2 * l) = 9 ^ l := fun l ↦ by rw [zpow_mul]; norm_num
  have hs := hmono (n - j) n (by omega)
  have hj : (0 : ℝ) < 9 ^ j := by positivity
  have hX0 : 0 < X := hj.trans_le hX
  have e : (9 : ℝ) ^ (n - j) = 9 ^ n / 9 ^ j := by rw [zpow_sub₀ (by norm_num), zpow_natCast]
  have hA : (0 : ℝ) < 9 ^ n := zpow_pos (by norm_num) n
  have hb := hσ (n - j)
  have ha := hσ n
  rw [hτ n, hτ (n - j), h9, h9, e]
  calc 1 / 2 * X⁻¹ * (9 ^ n / σ n) = 9 ^ n / (2 * X * σ n) := by field_simp
    _ ≤ 9 ^ n / (9 ^ j * σ (n - j)) :=
        div_le_div_of_nonneg_left hA.le (by positivity) (by nlinarith)
    _ = 9 ^ n / 9 ^ j / σ (n - j) := by rw [div_div]

/-- `(e.clt.times)`, third bound: with AZ (5.2) in the form `σ_l ≤ 2·3^{γ(l-l')} σ_{l'}` and `γ ≤ 1/4`,
`τ_{n+j} ≥ ½ 3^{7j/4} τ_n`. -/
theorem ltpar_tau_up {σ τ : ℤ → ℝ} {γ : ℝ} (hσ : ∀ l, 0 < σ l)
    (hτ : ∀ l, τ l = (3 : ℝ) ^ (2 * l) / σ l)
    (hup : ∀ l' l : ℤ, l' ≤ l → σ l ≤ 2 * (3 : ℝ) ^ (γ * ((l : ℝ) - l')) * σ l') (hγ : γ ≤ 1 / 4)
    (n : ℤ) (j : ℕ) : 1 / 2 * (3 : ℝ) ^ ((7 : ℝ) * j / 4) * τ n ≤ τ (n + j) := by
  have h9 : ∀ l : ℤ, (3 : ℝ) ^ (2 * l) = 9 ^ l := fun l ↦ by rw [zpow_mul]; norm_num
  have hs := hup n (n + j) (by omega)
  have hw : (3 : ℝ) ^ (γ * (((n + j : ℤ) : ℝ) - n)) ≤ (3 : ℝ) ^ ((j : ℝ) / 4) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  set w : ℝ := (3 : ℝ) ^ ((j : ℝ) / 4) with hwdef
  set v : ℝ := (3 : ℝ) ^ ((7 : ℝ) * j / 4) with hvdef
  have hw0 : 0 < w := by positivity
  have hvw : v * w = 9 ^ j := by
    rw [hvdef, hwdef, ← Real.rpow_add (by norm_num), show (7 : ℝ) * j / 4 + j / 4 = 2 * j by ring,
      Real.rpow_mul (by norm_num)]
    norm_num
  have ha := hσ n
  have hb := hσ (n + j)
  have hA : (0 : ℝ) < 9 ^ n := zpow_pos (by norm_num) n
  rw [hτ n, hτ (n + j), h9, h9, zpow_add₀ (by norm_num), zpow_natCast]
  calc 1 / 2 * v * (9 ^ n / σ n) = 9 ^ n * 9 ^ j / (2 * w * σ n) := by
        rw [← hvw]; field_simp
    _ ≤ 9 ^ n * 9 ^ j / σ (n + j) :=
        div_le_div_of_nonneg_left (by positivity) hb (by nlinarith [mul_le_mul_of_nonneg_right hw ha.le])

/-- `10:66`: `τ_{n+k₀} ≥ ½ 3^{7k₀/4} τ_n ≥ 2 s₊ τ_n` when `4 s₊ ≤ 3^{7k₀/4}` (`ltpar_k0_spec`). -/
theorem ltpar_two_sp_tau_le {σ τ : ℤ → ℝ} {γ sp : ℝ} (hσ : ∀ l, 0 < σ l)
    (hτ : ∀ l, τ l = (3 : ℝ) ^ (2 * l) / σ l)
    (hup : ∀ l' l : ℤ, l' ≤ l → σ l ≤ 2 * (3 : ℝ) ^ (γ * ((l : ℝ) - l')) * σ l') (hγ : γ ≤ 1 / 4)
    (n : ℤ) (j : ℕ) (hj : 4 * sp ≤ (3 : ℝ) ^ ((7 : ℝ) * j / 4)) : 2 * sp * τ n ≤ τ (n + j) := by
  have hτn : 0 < τ n := by rw [hτ]; exact div_pos (zpow_pos (by norm_num) _) (hσ n)
  refine le_trans ?_ (ltpar_tau_up hσ hτ hup hγ n j)
  nlinarith

end LagrangianIntermittency.Invariance
