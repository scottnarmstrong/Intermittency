module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A Fekete lemma with logarithmic error (08:230-236)

If `f(a + b) ≤ f a + f b + A + B log(a + b + 3)` for `a, b ≥ 2` and `|f n| ≤ C n`, then `f n / n`
converges to some `L`, and `f k ≥ k L - c log(k + 3)` for every `k ≥ 2`, with `c = 7 (A + 6 B)`
independent of `f`. The proof joins `q` blocks of depth `k` along a binary tree (nearest halves).
-/

public section

open Filter Topology

namespace IntermittentField

/-- The constant of the logarithmic Fekete lemma. -/
@[expose] def exexistFeketeC (A B : ℝ) : ℝ := 7 * (A + 6 * B)

private theorem exexist_key_ineq {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {X : ℝ} (hX : 7 ≤ X) :
    A + B * Real.log X + exexistFeketeC A B * Real.log X ≤
      exexistFeketeC A B * (2 * Real.log X - Real.log 6) := by
  have h7 : 1 / 7 ≤ Real.log 7 - Real.log 6 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    have := Real.one_sub_inv_le_log_of_pos (x := 7 / 6) (by norm_num)
    norm_num at this ⊢
    linarith
  have h7' : Real.log 7 ≤ 6 := by
    have := Real.log_le_sub_one_of_pos (x := 7) (by norm_num)
    linarith
  have hlog : Real.log 7 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hc : B ≤ exexistFeketeC A B := by unfold exexistFeketeC; nlinarith
  have hc0 : 0 ≤ exexistFeketeC A B := by unfold exexistFeketeC; positivity
  unfold exexistFeketeC at *
  nlinarith [mul_le_mul_of_nonneg_left hlog (sub_nonneg.2 hc), mul_nonneg hA hB,
    mul_nonneg (add_nonneg hA (mul_nonneg (by norm_num : (0:ℝ) ≤ 6) hB)) (sub_nonneg.2 h7)]

private theorem exexist_tree {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {f : ℕ → ℝ}
    (hf : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → f (a + b) ≤ f a + f b + (A + B * Real.log ((a + b : ℕ) + 3)))
    {k : ℕ} (hk : 2 ≤ k) :
    ∀ q : ℕ, 1 ≤ q → f (q * k) ≤ q * f k +
      exexistFeketeC A B * (q * Real.log (k + 3) - Real.log (q * k + 3)) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq
    rcases Nat.lt_or_ge q 2 with h2 | h2
    · obtain rfl : q = 1 := by omega
      simp
    · set q2 := q / 2 with hq2
      set q1 := q - q2 with hq1
      have h1a : 1 ≤ q1 := by omega
      have h2a : 1 ≤ q2 := by omega
      have h1b : q1 < q := by omega
      have h2b : q2 < q := by omega
      have hsum : q = q1 + q2 := by omega
      have hk1 : 2 ≤ q1 * k := by nlinarith
      have hk2 : 2 ≤ q2 * k := by nlinarith
      have hmain := hf (q1 * k) (q2 * k) hk1 hk2
      have hq : q * k = q1 * k + q2 * k := by rw [← add_mul, ← hsum]
      rw [hq]
      have e1 := ih q1 h1b h1a
      have e2 := ih q2 h2b h2a
      have hX : (7 : ℝ) ≤ (q : ℝ) * k + 3 := by
        have : (2 : ℝ) ≤ q := by exact_mod_cast h2
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
      have key := exexist_key_ineq hA hB hX
      -- the product bound
      have hc0 : 0 ≤ exexistFeketeC A B := by unfold exexistFeketeC; positivity
      have hqr : (q : ℝ) = q1 + q2 := by exact_mod_cast hsum
      have hq1r : (q : ℝ) ≤ 2 * q1 := by exact_mod_cast (by omega : q ≤ 2 * q1)
      have hq2r : (q : ℝ) ≤ 3 * q2 := by exact_mod_cast (by omega : q ≤ 3 * q2)
      have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hP : ((q : ℝ) * k + 3) ^ 2 ≤ 6 * (((q1 : ℝ) * k + 3) * ((q2 : ℝ) * k + 3)) := by
        have a1 : (q : ℝ) * k + 3 ≤ 2 * ((q1 : ℝ) * k + 3) := by nlinarith
        have a2 : (q : ℝ) * k + 3 ≤ 3 * ((q2 : ℝ) * k + 3) := by nlinarith
        have := mul_le_mul a1 a2 (by positivity) (by positivity)
        nlinarith
      have hlogP : 2 * Real.log ((q : ℝ) * k + 3) - Real.log 6 ≤
          Real.log ((q1 : ℝ) * k + 3) + Real.log ((q2 : ℝ) * k + 3) := by
        have hpos1 : (0 : ℝ) < (q1 : ℝ) * k + 3 := by positivity
        have hpos2 : (0 : ℝ) < (q2 : ℝ) * k + 3 := by positivity
        have := Real.log_le_log (by positivity) hP
        rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity),
          Real.log_mul hpos1.ne' hpos2.ne'] at this
        push_cast at this
        linarith
      push_cast at e1 e2 hmain ⊢
      have hl : (q1 : ℝ) * k + q2 * k + 3 = q * k + 3 := by rw [hqr]; ring
      rw [hl] at hmain
      have h3 : (q : ℝ) * f k = q1 * f k + q2 * f k := by rw [hqr]; ring
      have h5 : exexistFeketeC A B * ((q : ℝ) * Real.log (k + 3) - Real.log (q * k + 3)) =
          exexistFeketeC A B * (q1 * Real.log (k + 3) - Real.log (q1 * k + 3)) +
          exexistFeketeC A B * (q2 * Real.log (k + 3) - Real.log (q2 * k + 3)) +
          exexistFeketeC A B * (Real.log (q1 * k + 3) + Real.log (q2 * k + 3) -
            Real.log (q * k + 3)) := by
        rw [hqr]; ring
      have h6 := mul_le_mul_of_nonneg_left hlogP hc0
      rw [h3, h5]
      nlinarith [h6]

private theorem exexist_log_div_tendsto (B : ℝ) :
    Tendsto (fun N : ℕ ↦ B * Real.log ((N : ℝ) + 3) / N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Tendsto (fun N : ℕ ↦ (N : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 3) / N) atTop (𝓝 1) := by
    have : Tendsto (fun N : ℕ ↦ 1 + 3 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simp only [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N : ℝ) ≠ 0 := by positivity
    field_simp
  have := ((h1.comp h2).mul h3).const_mul B
  simp only [mul_zero, mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N : ℝ) ≠ 0 := by positivity
  have : (N : ℝ) + 3 ≠ 0 := by positivity
  simp only [Function.comp]
  field_simp

/-- The one-step bound: for `N ≥ 3k`, `f N ≤ N y / k + 2|y| + 2 C k + A + B log (N + 3)`. -/
private theorem exexist_step {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC0 : 0 ≤ C) {f : ℕ → ℝ}
    (hf : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → f (a + b) ≤ f a + f b + (A + B * Real.log ((a + b : ℕ) + 3)))
    (hC : ∀ n : ℕ, 2 ≤ n → |f n| ≤ C * n) {k : ℕ} (hk : 2 ≤ k) {N : ℕ} (hN : 3 * k ≤ N) :
    f N ≤ N * ((f k + exexistFeketeC A B * Real.log (k + 3)) / k) +
      (2 * |f k + exexistFeketeC A B * Real.log (k + 3)| + 2 * C * k + A) +
      B * Real.log ((N : ℝ) + 3) := by
  set y := f k + exexistFeketeC A B * Real.log (k + 3) with hy
  have hk' : 0 < k := by omega
  set s := N / k with hs
  set m := N % k with hm
  have hmk : m < k := Nat.mod_lt N hk'
  have hNe : N = k * s + m := (Nat.div_add_mod N k).symm
  have hs3 : 3 ≤ s := (Nat.le_div_iff_mul_le hk').2 (by linarith)
  set q := s - 1 with hq
  set r := m + k with hr
  have hqr : q * k + r = N := by
    have : q * k + r = k * s + m := by
      have : s = q + 1 := by omega
      rw [this]; ring
    omega
  have hq1 : 1 ≤ q := by omega
  have h1 := hf (q * k) r (by nlinarith) (by omega)
  rw [hqr] at h1
  have h2 := exexist_tree hA hB hf hk q hq1
  have h3 : f r ≤ C * (2 * k) := by
    refine (le_abs_self _).trans ((hC r (by omega)).trans ?_)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : r ≤ 2 * k)) hC0
  have hlog : 0 ≤ Real.log ((q : ℝ) * k + 3) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ (q : ℝ) * k := by positivity
    linarith)
  have hc0 : 0 ≤ exexistFeketeC A B := by unfold exexistFeketeC; positivity
  have h4 : f (q * k) ≤ q * y := by
    nlinarith [mul_nonneg hc0 hlog]
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk'
  have hNr : (N : ℝ) = k * (q + 1) + m := by
    have : N = k * (q + 1) + m := by have : s = q + 1 := by omega
                                     rw [hNe, this]
    exact_mod_cast this
  have hmr : (m : ℝ) < k := by exact_mod_cast hmk
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have h5 : (q : ℝ) * y ≤ N * (y / k) + 2 * |y| := by
    have e : (q : ℝ) * y = N * (y / k) - ((k + m) / k) * y := by
      rw [hNr]; field_simp; ring
    have t1 : ((k + m : ℝ) / k) * |y| ≤ 2 * |y| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [div_le_iff₀ hkr]; linarith
    have t2 : -(((k + m : ℝ) / k) * y) ≤ ((k + m : ℝ) / k) * |y| := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs y) (by positivity)
    linarith
  linarith

/-- **Fekete's lemma with logarithmic error.** -/
theorem exexist_fekete {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {f : ℕ → ℝ}
    (hf : ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → f (a + b) ≤ f a + f b + (A + B * Real.log ((a + b : ℕ) + 3)))
    (hC : ∀ n : ℕ, 2 ≤ n → |f n| ≤ C * n) :
    ∃ L : ℝ, Tendsto (fun n : ℕ ↦ f n / n) atTop (𝓝 L) ∧
      ∀ k : ℕ, 2 ≤ k → (k : ℝ) * L - exexistFeketeC A B * Real.log (k + 3) ≤ f k := by
  have hC0 : 0 ≤ C := by
    have := hC 2 le_rfl
    norm_num at this
    nlinarith [abs_nonneg (f 2)]
  have hc0 : 0 ≤ exexistFeketeC A B := by unfold exexistFeketeC; positivity
  set u : ℕ → ℝ := fun n ↦ f n / n with hu
  have hub : ∀ n, 2 ≤ n → |u n| ≤ C := fun n hn ↦ by
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [hu, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    exact hC n hn
  have hbdd1 : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨C, eventually_map.2 ((eventually_ge_atTop 2).mono fun n hn ↦ (le_abs_self _).trans (hub n hn))⟩
  have hbdd2 : IsBoundedUnder (· ≥ ·) atTop u :=
    ⟨-C, eventually_map.2 ((eventually_ge_atTop 2).mono fun n hn ↦
      (neg_le_of_abs_le (hub n hn)))⟩
  have hup : ∀ k : ℕ, 2 ≤ k → limsup u atTop ≤
      (f k + exexistFeketeC A B * Real.log (k + 3)) / k := by
    intro k hk
    set y := f k + exexistFeketeC A B * Real.log (k + 3) with hy
    have hG : Tendsto (fun N : ℕ ↦ y / k + (2 * |y| + 2 * C * k + A) / N +
        B * Real.log ((N : ℝ) + 3) / N) atTop (𝓝 (y / k + 0 + 0)) :=
      (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).add
        (exexist_log_div_tendsto B)
    simp only [add_zero] at hG
    have hle : ∀ᶠ N : ℕ in atTop, u N ≤ y / k + (2 * |y| + 2 * C * k + A) / N +
        B * Real.log ((N : ℝ) + 3) / N := by
      filter_upwards [eventually_ge_atTop (3 * k), eventually_gt_atTop 0] with N hN hN0
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
      have := exexist_step hA hB hC0 hf hC hk hN
      rw [hu, div_le_iff₀ hNr]
      have e : (N : ℝ) * (y / k + (2 * |y| + 2 * C * k + A) / N + B * Real.log ((N : ℝ) + 3) / N) =
          N * (y / k) + (2 * |y| + 2 * C * k + A) + B * Real.log ((N : ℝ) + 3) := by
        field_simp
      rw [mul_comm, e]
      exact this
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine limsup_le_of_le hbdd2.isCoboundedUnder_le ?_
    filter_upwards [hle, hG.eventually (gt_mem_nhds (lt_add_of_pos_right (y / k) hε))] with N h1 h2
    exact h1.trans h2.le
  refine ⟨limsup u atTop, ?_, fun k hk ↦ ?_⟩
  · have hlow : ∀ ε > 0, ∀ᶠ k : ℕ in atTop, limsup u atTop - ε < u k := by
      intro ε hε
      have hz : Tendsto (fun k : ℕ ↦ exexistFeketeC A B * Real.log ((k : ℝ) + 3) / k) atTop (𝓝 0) := by
        have := exexist_log_div_tendsto (exexistFeketeC A B)
        exact this
      filter_upwards [hz.eventually (gt_mem_nhds hε), eventually_ge_atTop 2] with k h1 hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have := hup k hk
      rw [add_div] at this
      have e : f k / k = u k := rfl
      linarith
    refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · exact (hlow _ (sub_pos.2 ha)).mono fun k hk ↦ by linarith
    · exact eventually_lt_of_limsup_lt ha hbdd1
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have := hup k hk
    rw [le_div_iff₀ hk0] at this
    linarith

end IntermittentField
