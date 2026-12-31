module

public import AnomalousScaling.Frozen.Defs.growthExponent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The three cases of the lower bound (`sections/09:87-103`)

The real-number inequalities of Step 5. The inputs are (e.mp.removed), (e.mp.jensen), and, when
`p₀ = p(1−1/h) ≥ 2`, the bounds (e.mp.columns) at the orders `p`, `p₀` and the Hölder inequality for
the cells next to the boundary. The constant depends only on `d`, `c_a`, `K = 3^d C̄ C_W` and
`C_row`; in particular not on the molecular ceiling `R`, which enters only through
`B = B_R(H)`. -/

public section

open AnomalousScaling

namespace LagrangianIntermittency.PathMoments

/-- Case 1, the cells next to the boundary contribute at most half of `Φ_{p₀}`
(`sections/09:91-96`). -/
private theorem ljlowB_boundary_le {d : ℕ} (hd : 2 ≤ d) {Crow h p γ H B N Φp Φ0 : ℝ}
    (hCrow : 0 ≤ Crow) (hh : 4 ≤ h) (hp : 2 ≤ p) (hH : 0 ≤ H) (hB : H ≤ B)
    (hpγ : p * Real.sqrt γ ≤ 1) (hpγh : p ^ 2 * γ * h ≤ 1 / 4)
    (hHN : H ≤ γ * N * Real.log 3) (hCB : Crow / h * B ≤ H / 2)
    (hΦp : 0 ≤ Φp)
    (hN : 2 * (Real.log 4 + 2 * Real.log d + 2 * Crow) * h * p ≤ N * Real.log 3)
    (hup : Φp ≤ (d : ℝ) ^ (p / 2) * Real.exp (growthExponent d p * H +
      (Crow * p * Real.sqrt γ + Crow / h * growthExponent d p * B)))
    (hlo : (d : ℝ) ^ (-(p * (1 - 1 / h) / 2)) *
      Real.exp (growthExponent d (p * (1 - 1 / h)) * H -
        (Crow * (p * (1 - 1 / h)) * Real.sqrt γ +
          Crow / h * growthExponent d (p * (1 - 1 / h)) * B)) ≤ Φ0) :
    (2 * d * (3 : ℝ) ^ (-N)) ^ (1 / h) * Φp ^ (1 - 1 / h) ≤ Φ0 / 2 := by
  set p0 := p * (1 - 1 / h) with hp0
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hh0 : 0 < h := by linarith
  have hθ : 0 < 1 - 1 / h := by
    rw [sub_pos, div_lt_one hh0]
    linarith
  have hθ1 : 1 - 1 / h ≤ 1 := sub_le_self _ (by positivity)
  have hp00 : 0 ≤ p0 := mul_nonneg (by linarith) hθ.le
  have hp0p : p0 ≤ p := mul_le_of_le_one_right (by linarith) hθ1
  have hld : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
  have hl4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hsq : 0 ≤ Real.sqrt γ := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := hH.trans hB
  have hA : 0 ≤ growthExponent d p := by
    unfold growthExponent
    positivity
  have hA0 : growthExponent d p0 ≤ growthExponent d p := by
    unfold growthExponent
    gcongr
  have hA4 : growthExponent d p ≤ p ^ 2 / 4 := by
    unfold growthExponent
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hd0.le (by linarith : (0 : ℝ) ≤ p)) (sub_nonneg.2 hp)]
  -- the terms with `H`
  have hAA : (1 - 1 / h) * growthExponent d p - growthExponent d p0 ≤ p ^ 2 / (8 * h) := by
    have e : (1 - 1 / h) * growthExponent d p - growthExponent d p0 =
        p0 * (p - p0) / (2 * (d + 2)) := by
      unfold growthExponent
      rw [hp0]
      ring
    have e' : p - p0 = p / h := by rw [hp0]; ring
    rw [e, e', div_le_iff₀ (by positivity)]
    have h1 : p0 * (p / h) ≤ p * (p / h) := mul_le_mul_of_nonneg_right hp0p (by positivity)
    have h2 : p ^ 2 / (8 * h) * (2 * (d + 2)) = p * (p / h) * (((d : ℝ) + 2) / 4) := by
      field_simp
      ring
    rw [h2]
    exact h1.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hp2H : p ^ 2 * H ≤ N * Real.log 3 / (4 * h) := by
    rw [le_div_iff₀ (by positivity)]
    have hN3 : 0 ≤ N * Real.log 3 := by
      refine le_trans ?_ hN
      have : 0 ≤ Real.log 4 + 2 * Real.log d + 2 * Crow := by linarith
      have : 0 ≤ p := by linarith
      positivity
    have h1 : p ^ 2 * H ≤ p ^ 2 * (γ * N * Real.log 3) :=
      mul_le_mul_of_nonneg_left hHN (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 4 * h),
      mul_le_mul_of_nonneg_right hpγh hN3]
  -- the errors `J`
  have hJ : (1 - 1 / h) * (Crow * p * Real.sqrt γ + Crow / h * growthExponent d p * B) +
      (Crow * p0 * Real.sqrt γ + Crow / h * growthExponent d p0 * B) ≤
      2 * Crow + p ^ 2 * H / 4 := by
    have h1 : Crow * p0 * Real.sqrt γ ≤ Crow := by
      rw [mul_assoc]
      refine mul_le_of_le_one_right hCrow (le_trans ?_ hpγ)
      exact mul_le_mul_of_nonneg_right hp0p hsq
    have h2 : (1 - 1 / h) * growthExponent d p + growthExponent d p0 ≤ p ^ 2 / 2 := by
      have := mul_le_of_le_one_left hA hθ1
      linarith
    have h3 : Crow / h * B * ((1 - 1 / h) * growthExponent d p + growthExponent d p0) ≤
        H / 2 * (p ^ 2 / 2) := by
      refine mul_le_mul hCB h2 (add_nonneg (mul_nonneg hθ.le hA) ?_) (by positivity)
      unfold growthExponent
      positivity
    have e : (1 - 1 / h) * (Crow * p * Real.sqrt γ + Crow / h * growthExponent d p * B) +
        (Crow * p0 * Real.sqrt γ + Crow / h * growthExponent d p0 * B) =
        2 * (Crow * p0 * Real.sqrt γ) +
          Crow / h * B * ((1 - 1 / h) * growthExponent d p + growthExponent d p0) := by
      rw [hp0]
      ring
    rw [e]
    linarith
  have hexp : (Real.log (2 * d) - N * Real.log 3) / h + p0 * Real.log d +
      (1 - 1 / h) * (growthExponent d p * H +
        (Crow * p * Real.sqrt γ + Crow / h * growthExponent d p * B)) -
      growthExponent d p0 * H +
      (Crow * p0 * Real.sqrt γ + Crow / h * growthExponent d p0 * B) ≤ -Real.log 2 := by
    have hN0 : 0 ≤ N * Real.log 3 / h := by
      have : 0 ≤ p ^ 2 * H := by positivity
      have := this.trans hp2H
      rw [le_div_iff₀ (by positivity), zero_mul] at this
      exact div_nonneg this hh0.le
    have h1 : ((1 - 1 / h) * growthExponent d p - growthExponent d p0) * H ≤
        N * Real.log 3 / h / 8 := by
      have h8 : p ^ 2 * H / (8 * h) ≤ N * Real.log 3 / h / 8 := by
        have hH4 : p ^ 2 * H ≤ N * Real.log 3 := by
          refine hp2H.trans ?_
          rw [div_le_iff₀ (by positivity)]
          have := (div_nonneg_iff.1 hN0).resolve_right fun h' ↦ absurd h'.2 (not_le.2 hh0)
          nlinarith [this.1]
        rw [div_div, mul_comm h 8]
        gcongr
      refine (mul_le_mul_of_nonneg_right hAA hH).trans ?_
      rw [div_mul_eq_mul_div]
      exact h8
    have h2 : p ^ 2 * H / 4 ≤ N * Real.log 3 / h / 16 := by
      have e : N * Real.log 3 / (4 * h) / 4 = N * Real.log 3 / h / 16 := by ring
      linarith
    have h3 : (Real.log 4 + 2 * Real.log d + 2 * Crow) * p ≤ N * Real.log 3 / h / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      linarith
    have h4 : Real.log (2 * d) / h ≤ Real.log 2 + Real.log d := by
      rw [Real.log_mul two_ne_zero hd0.ne']
      exact div_le_self (add_nonneg hl2 hld) (by linarith)
    have h5 : p0 * Real.log d ≤ p * Real.log d := mul_le_mul_of_nonneg_right hp0p hld
    have h6 : 0 ≤ (p - 1) * Real.log d := mul_nonneg (by linarith) hld
    have h7 : 0 ≤ (p - 1) * Crow := mul_nonneg (by linarith) hCrow
    have h8 : 0 ≤ (p - 2) * Real.log 2 := mul_nonneg (by linarith) hl2
    rw [sub_div]
    rw [hl4] at h3
    linear_combination h1 + h2 + h3 + h4 + h5 + h6 + 2 * h7 + 2 * h8 + hJ +
      (5 / 16) * hN0 + 2 * hl2
  have hup' : Φp ^ (1 - 1 / h) ≤ (d : ℝ) ^ (p0 / 2) *
      Real.exp ((1 - 1 / h) * (growthExponent d p * H +
        (Crow * p * Real.sqrt γ + Crow / h * growthExponent d p * B))) := by
    refine (Real.rpow_le_rpow hΦp hup hθ.le).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.rpow_mul hd0.le,
      ← Real.exp_mul, mul_comm (_ + _) (1 - 1 / h), hp0]
    congr 2
    ring
  refine (mul_le_mul_of_nonneg_left hup' (by positivity)).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right hlo (by norm_num))
  have h2d : (2 * d * (3 : ℝ) ^ (-N)) ^ (1 / h) =
      Real.exp ((Real.log (2 * d) - N * Real.log 3) / h) := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by positivity)
      (Real.rpow_pos_of_pos (by norm_num) _).ne', Real.log_rpow (by norm_num)]
    congr 1
    ring
  have half : ∀ x : ℝ, Real.exp x / 2 = Real.exp (x - Real.log 2) := fun x ↦ by
    rw [Real.exp_sub, Real.exp_log two_pos]
  rw [h2d, Real.rpow_def_of_pos hd0, Real.rpow_def_of_pos hd0, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, half, Real.exp_le_exp]
  linear_combination hexp

/-- Case 1, from `Ψ ≥ Φ_{p₀}/2` and (e.mp.columns) at the order `p₀` to the bound with the constant
`c₁ = (2e^{C_row})^{-1}(dK)^{-1/2}` (`sections/09:96-99`). -/
private theorem ljlowB_removed_le {d : ℕ} (hd : 2 ≤ d) {K Crow h p γ H B n Ψ : ℝ} (hK : 0 < K)
    (hCrow : 0 ≤ Crow) (hh : 4 ≤ h) (hp : 2 ≤ p) (hH : 0 ≤ H) (hB : H ≤ B)
    (hpγ : p * Real.sqrt γ ≤ 1)
    (hΨ : (d : ℝ) ^ (-(p * (1 - 1 / h) / 2)) *
        Real.exp (growthExponent d (p * (1 - 1 / h)) * H -
          (Crow * (p * (1 - 1 / h)) * Real.sqrt γ +
            Crow / h * growthExponent d (p * (1 - 1 / h)) * B)) / 2 ≤ Ψ) :
    Real.exp (-(p * (Real.log K / 2 + Real.log 2 + Real.log d / 2 + Crow)) +
          (growthExponent d p * H - (1 + Crow) / h * growthExponent d p * B)) *
        (3 : ℝ) ^ (n * p) ≤
      K ^ (-(p / 2)) * (3 : ℝ) ^ (n * p) * Ψ ^ (h / (h - 1)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  have hh0 : 0 < h := by linarith
  have hh1 : 0 < h - 1 := by linarith
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (n * p) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hB0 : 0 ≤ B := hH.trans hB
  have hA : 0 ≤ growthExponent d p := by
    unfold growthExponent
    positivity
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 = p * (1 - 1 / h) := ⟨_, rfl⟩
  obtain ⟨h', hh'⟩ : ∃ h', h' = h / (h - 1) := ⟨_, rfl⟩
  rw [← hp0] at hΨ
  rw [← hh']
  have hh'0 : 0 < h' := hh' ▸ div_pos hh0 hh1
  have hh'p0 : h' * p0 = p := by
    rw [hh', hp0]
    field_simp
  have hh'p : h' ≤ p := by
    refine le_trans ?_ hp
    rw [hh', div_le_iff₀ hh1]
    linarith
  have hh'A : h' * growthExponent d p0 = growthExponent d p - p ^ 2 / (2 * (d + 2)) / h := by
    have e : p0 = p - p / h := by rw [hp0]; ring
    have e1 : h' * growthExponent d p0 = h' * p0 * (p0 + d) / (2 * (d + 2)) := by
      unfold growthExponent
      ring
    rw [e1, hh'p0, e]
    unfold growthExponent
    ring
  have hpA : p ^ 2 / (2 * (d + 2)) ≤ growthExponent d p := by
    unfold growthExponent
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hlow : growthExponent d p - growthExponent d p / h ≤ h' * growthExponent d p0 := by
    rw [hh'A]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hpA hh0.le) _
  have hhigh : h' * growthExponent d p0 ≤ growthExponent d p := by
    rw [hh'A]
    exact sub_le_self _ (by positivity)
  obtain ⟨l, hl⟩ : ∃ l, l = -(Real.log d * (p0 / 2)) + (growthExponent d p0 * H -
      (Crow * p0 * Real.sqrt γ + Crow / h * growthExponent d p0 * B)) - Real.log 2 := ⟨_, rfl⟩
  have hΨl : Real.exp l ≤ Ψ := by
    have e : Real.exp l = (d : ℝ) ^ (-(p0 / 2)) * Real.exp (growthExponent d p0 * H -
        (Crow * p0 * Real.sqrt γ + Crow / h * growthExponent d p0 * B)) / 2 := by
      rw [hl, Real.exp_sub, Real.exp_add, Real.exp_log two_pos, Real.rpow_def_of_pos hd0, mul_neg]
    rwa [e]
  have key : -(p * (Real.log K / 2 + Real.log 2 + Real.log d / 2 + Crow)) +
      (growthExponent d p * H - (1 + Crow) / h * growthExponent d p * B) ≤
        -(Real.log K * (p / 2)) + l * h' := by
    have e : l * h' = -(Real.log d * (p / 2)) + (h' * growthExponent d p0) * H -
        Crow * (p * Real.sqrt γ) - Crow * (h' * growthExponent d p0 * B / h) - h' * Real.log 2 := by
      rw [hl, ← hh'p0]
      ring
    have h1 : (growthExponent d p - growthExponent d p / h) * H ≤
        h' * growthExponent d p0 * H := mul_le_mul_of_nonneg_right hlow hH
    have h2 : Crow * (p * Real.sqrt γ) ≤ Crow * p :=
      mul_le_mul_of_nonneg_left (hpγ.trans (by linarith)) hCrow
    have h3 : Crow * (h' * growthExponent d p0 * B / h) ≤
        Crow * (growthExponent d p * B / h) :=
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hhigh hB0) hh0.le) hCrow
    have h4 : h' * Real.log 2 ≤ p * Real.log 2 :=
      mul_le_mul_of_nonneg_right hh'p (Real.log_nonneg (by norm_num))
    have h5 : growthExponent d p * H / h ≤ growthExponent d p * B / h :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB hA) hh0.le
    have e1 : (growthExponent d p - growthExponent d p / h) * H =
        growthExponent d p * H - growthExponent d p * H / h := by ring
    have e2 : (1 + Crow) / h * growthExponent d p * B =
        growthExponent d p * B / h + Crow * (growthExponent d p * B / h) := by ring
    linear_combination h1 + h2 + h3 + h4 + h5 + e1 + e2 - e
  have eK : K ^ (-(p / 2)) = Real.exp (-(Real.log K * (p / 2))) := by
    rw [Real.rpow_def_of_pos hK, mul_neg]
  calc _ ≤ Real.exp (-(Real.log K * (p / 2)) + l * h') * (3 : ℝ) ^ (n * p) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 key) h3
    _ = K ^ (-(p / 2)) * (3 : ℝ) ^ (n * p) * Real.exp l ^ h' := by
        rw [eK, Real.exp_add, Real.exp_mul]
        ring
    _ ≤ K ^ (-(p / 2)) * (3 : ℝ) ^ (n * p) * Ψ ^ h' :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.exp_pos _).le hΨl hh'0.le)
          (mul_nonneg (Real.rpow_pos_of_pos hK _).le h3)

/-- Case 2: if `N` is small, `A_d(p)H` exceeds `pH/2` by at most `O(p)` (`sections/09:100`). -/
private theorem ljlowB_exponent_le_of_small {d : ℕ} (hd : 2 ≤ d) {L h p γ H N : ℝ} (hL : 0 ≤ L)
    (hp : 2 ≤ p) (hH : 0 ≤ H) (hγ : 0 ≤ γ) (hpγh : p ^ 2 * γ * h ≤ 1 / 4)
    (hHN : H ≤ γ * N * Real.log 3) (hN : N * Real.log 3 ≤ 2 * L * h * p) :
    growthExponent d p * H ≤ p * H / 2 + p * L / (4 * (d + 2)) := by
  have hHL : H ≤ γ * (2 * L * h * p) := by
    refine hHN.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hN hγ
  have e : growthExponent d p * H - p * H / 2 = p * (p - 2) * H / (2 * (d + 2)) := by
    unfold growthExponent
    field_simp
    ring
  have h2 : p * (p - 2) * H ≤ p ^ 2 * (γ * (2 * L * h * p)) :=
    mul_le_mul (by nlinarith) hHL hH (sq_nonneg _)
  have h3 : p ^ 2 * (γ * (2 * L * h * p)) ≤ p * L / 2 := by
    have := mul_le_mul_of_nonneg_left hpγh
      (show 0 ≤ 2 * L * p from mul_nonneg (by linarith) (by linarith))
    linear_combination this
  have h4 : p * (p - 2) * H / (2 * (d + 2)) ≤ p * L / (4 * (d + 2)) := by
    have e' : p * L / (4 * (d + 2)) = p * L / 2 / (2 * (d + 2)) := by
      rw [div_div]
      ring
    rw [e']
    exact div_le_div_of_nonneg_right (h2.trans h3) (by positivity)
  linarith

/-- Case 3: if `p(1−1/h) < 2` then `(1−1/h) A_d(p) H ≤ pH/2` (`sections/09:102`). -/
private theorem ljlowB_exponent_le_of_low (d : ℕ) {h p H : ℝ} (hh : 0 < h) (hp : 0 ≤ p)
    (hH : 0 ≤ H) (hp0 : p * (1 - 1 / h) ≤ 2) :
    growthExponent d p * H - growthExponent d p * H / h ≤ p * H / 2 := by
  have h2 : growthExponent d p * (1 - 1 / h) ≤ p / 2 := by
    have h3 : p * (h - 1) ≤ 2 * h := by
      have := mul_le_mul_of_nonneg_right hp0 hh.le
      have e : p * (1 - 1 / h) * h = p * (h - 1) := by field_simp
      linarith
    have e : growthExponent d p * (1 - 1 / h) =
        p / 2 * ((p * (h - 1) + d * (h - 1)) / ((d + 2) * h)) := by
      unfold growthExponent
      field_simp
    rw [e]
    refine mul_le_of_le_one_right (by linarith) ?_
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linear_combination h3 + this
  have := mul_le_mul_of_nonneg_right h2 hH
  linear_combination this

/-- **The three cases** (`sections/09:87-103`). `Θ` is `Θ_p`, `Φp`, `Φ0` are `Φ_p`, `Φ_{p₀}`, and
`Ψ = E_π[1_{𝒞°}(Q)|𝔹_Qξ|^{p₀}]`, with `p₀ = p(1−1/h)`, `N = m − n − 2`. The hypotheses are
(e.mp.consequences), then (e.mp.columns) and the boundary estimate when `p₀ ≥ 2`, then
(e.mp.removed) and (e.mp.jensen). -/
theorem ljlowB_threeCases (d : ℕ) (hd : 2 ≤ d) (ca K Crow : ℝ) (hca : 0 < ca) (hK : 0 < K)
    (hCrow : 0 ≤ Crow) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ h p γ H B N n Θ Φp Φ0 Ψ : ℝ, 4 ≤ h → 2 ≤ p → 0 ≤ H → H ≤ B → 0 ≤ γ →
      p * Real.sqrt γ ≤ 1 → p ^ 2 * γ * h ≤ 1 / 4 → H ≤ γ * N * Real.log 3 →
      Crow / h * B ≤ H / 2 → 0 ≤ Φp →
      (2 ≤ p * (1 - 1 / h) →
        Φp ≤ (d : ℝ) ^ (p / 2) * Real.exp (growthExponent d p * H +
            (Crow * p * Real.sqrt γ + Crow / h * growthExponent d p * B)) ∧
          (d : ℝ) ^ (-(p * (1 - 1 / h) / 2)) *
              Real.exp (growthExponent d (p * (1 - 1 / h)) * H -
                (Crow * (p * (1 - 1 / h)) * Real.sqrt γ +
                  Crow / h * growthExponent d (p * (1 - 1 / h)) * B)) ≤ Φ0 ∧
          Φ0 ≤ Ψ + (2 * d * (3 : ℝ) ^ (-N)) ^ (1 / h) * Φp ^ (1 - 1 / h)) →
      K ^ (-(p / 2)) * (3 : ℝ) ^ (n * p) * Ψ ^ (h / (h - 1)) ≤ Θ →
      (ca / Real.exp 1) ^ (p / 2) * (3 : ℝ) ^ (n * p) * Real.exp (p * H / 2) ≤ Θ →
      c ^ p * (3 : ℝ) ^ (n * p) *
          Real.exp (growthExponent d p * H - (1 + Crow) / h * growthExponent d p * B) ≤ Θ := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log 4 + 2 * Real.log d + 2 * Crow := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have : 0 ≤ Real.log d := Real.log_nonneg (by linarith)
    linarith
  obtain ⟨k1, hk1⟩ : ∃ k, k = Real.log K / 2 + Real.log 2 + Real.log d / 2 + Crow := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k, k = (1 - Real.log ca) / 2 + L / (4 * (d + 2)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = min 1 (min (Real.exp (-k1)) (Real.exp (-k2))) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min one_pos (lt_min (Real.exp_pos _) (Real.exp_pos _))
  refine ⟨c, hc0, hc ▸ min_le_left _ _, fun h p γ H B N n Θ Φp Φ0 Ψ hh hp hH hB hγ hpγ hpγh hHN
    hCB hΦp hcol hrem hjen ↦ ?_⟩
  obtain ⟨E, hE⟩ : ∃ E, E = growthExponent d p * H -
      (1 + Crow) / h * growthExponent d p * B := ⟨_, rfl⟩
  rw [← hE]
  have h3 : (0 : ℝ) ≤ (3 : ℝ) ^ (n * p) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have hh0 : 0 < h := by linarith
  have hB0 : 0 ≤ B := hH.trans hB
  have hA : 0 ≤ growthExponent d p := by
    unfold growthExponent
    positivity
  have hmain : ∀ k : ℝ, c ≤ Real.exp (-k) →
      c ^ p * (3 : ℝ) ^ (n * p) * Real.exp E ≤ Real.exp (-(p * k) + E) * (3 : ℝ) ^ (n * p) := by
    intro k hk
    have hcp : c ^ p ≤ Real.exp (-(p * k)) := by
      refine (Real.rpow_le_rpow hc0.le hk (by linarith)).trans_eq ?_
      rw [← Real.exp_mul]
      ring_nf
    rw [Real.exp_add, mul_assoc, mul_assoc, mul_comm (Real.exp E)]
    exact mul_le_mul_of_nonneg_right hcp (mul_nonneg h3 (Real.exp_pos _).le)
  -- Cases 2 and 3 use (e.mp.jensen)
  have jensen : E ≤ p * H / 2 + p * L / (4 * (d + 2)) →
      c ^ p * (3 : ℝ) ^ (n * p) * Real.exp E ≤ Θ := fun hEle ↦ by
    have e : (ca / Real.exp 1) ^ (p / 2) = Real.exp ((Real.log ca - 1) * (p / 2)) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_div hca.ne' (Real.exp_pos _).ne',
        Real.log_exp]
    have ek : -(p * k2) = (Real.log ca - 1) * (p / 2) - p * L / (4 * (d + 2)) := by
      rw [hk2]
      ring
    have hexp : -(p * k2) + E ≤ (Real.log ca - 1) * (p / 2) + p * H / 2 := by linarith
    refine (hmain k2 (hc ▸ (min_le_right _ _).trans (min_le_right _ _))).trans (le_trans ?_ hjen)
    rw [e, mul_right_comm, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp) h3
  have hpL : 0 ≤ p * L / (4 * (d + 2)) := div_nonneg (mul_nonneg (by linarith) hL0) (by positivity)
  have hCAB : 0 ≤ Crow * (growthExponent d p * B / h) :=
    mul_nonneg hCrow (div_nonneg (mul_nonneg hA hB0) hh0.le)
  have hEsplit : E = growthExponent d p * H - growthExponent d p * B / h -
      Crow * (growthExponent d p * B / h) := by
    rw [hE]
    ring
  by_cases hp0 : 2 ≤ p * (1 - 1 / h)
  · obtain ⟨hup, hlo, hsplit⟩ := hcol hp0
    by_cases hN : 2 * L * h * p ≤ N * Real.log 3
    · -- Case 1
      have hsmall := ljlowB_boundary_le hd hCrow hh hp hH hB hpγ hpγh hHN hCB hΦp (hL ▸ hN) hup hlo
      have hΨ := ljlowB_removed_le hd (n := n) hK hCrow hh hp hH hB hpγ (Ψ := Ψ) (by linarith)
      rw [← hk1, ← hE] at hΨ
      exact (hmain k1 (hc ▸ (min_le_right _ _).trans (min_le_left _ _))).trans (hΨ.trans hrem)
    · -- Case 2
      refine jensen ?_
      have h1 := ljlowB_exponent_le_of_small hd hL0 hp hH hγ hpγh hHN (not_le.1 hN).le
      have h4 : 0 ≤ growthExponent d p * B / h := div_nonneg (mul_nonneg hA hB0) hh0.le
      linarith
  · -- Case 3
    refine jensen ?_
    have h1 := ljlowB_exponent_le_of_low d hh0 (by linarith : (0 : ℝ) ≤ p) hH (not_le.1 hp0).le
    have h5 : growthExponent d p * H / h ≤ growthExponent d p * B / h :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB hA) hh0.le
    linarith

end LagrangianIntermittency.PathMoments
