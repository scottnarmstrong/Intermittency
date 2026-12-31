module

public import ScalarMultifractal.WeightedRecursion.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ScalarMultifractal.WeightedRecursion.Parameters

/-! # Numbers for the fractional moment of the forced scalar (Proposition 13.6(c))

Source: `sections/14-forced.tex:241` (the parameters) and `255`. The moment
`E e^{C κ̄^{2q}} (1 + κ̄^{2q})` is finite since `2q < 2`; the rate of a block is
`α₁ (1 - q) M_b log 3 ≤ (1 - ε/5) ϖ ≤ 2 (1 - q) Λ`, from `(1 - ε/5) q M ≥ (1 - 2ε/5) M_b` and
`γ M log 3 ≤ Λ`. -/

public section

open ScalarMultifractal.WeightedRecursion

namespace ScalarMultifractal.Forced

/-- `a x^{2q} ≤ c x² + C` for `x ≥ 0` and `q < 1`. -/
private theorem rpow_le_quadratic {a c q : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    :
    ∃ C : ℝ, ∀ x : ℝ, 0 ≤ x → a * x ^ (2 * q) ≤ c * x ^ 2 + C := by
  have h1 : 0 < 2 - 2 * q := by linarith only [hq.2]
  let s := (a / c) ^ (2 - 2 * q)⁻¹
  have hs : 0 ≤ s := by positivity
  have hs' : s ^ (2 - 2 * q) = a / c := Real.rpow_inv_rpow (by positivity) h1.ne'
  refine ⟨a * s ^ (2 * q), fun x hx ↦ ?_⟩
  rcases le_total x s with h | h
  · have h₁ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx h (by linarith only [hq.1] : 0 ≤ 2 * q)) ha
    have h₂ : 0 ≤ c * x ^ 2 := by positivity
    linarith only [h₁, h₂]
  · have h₁ : a ≤ c * x ^ (2 - 2 * q) := by
      have := Real.rpow_le_rpow hs h h1.le
      rw [hs', div_le_iff₀ hc] at this
      linarith only [this]
    have h₂ : x ^ (2 - 2 * q) * x ^ (2 * q) = x ^ 2 := by
      rw [← Real.rpow_add_of_nonneg hx h1.le (by linarith only [hq.1]), sub_add_cancel,
        Real.rpow_two]
    have h₃ := mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hx (2 * q))
    rw [mul_assoc, h₂] at h₃
    have h₄ : 0 ≤ a * s ^ (2 * q) := by positivity
    linarith only [h₃, h₄]

/-- `e^{a x^{2q}} (Y + A (1 + x^{2q})) ≤ C (Y + A) e^{c x²}`. -/
theorem exp_rpow_mul_le {a c q : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x Y A : ℝ, 0 ≤ x → 0 ≤ Y → 0 ≤ A →
      Real.exp (a * x ^ (2 * q)) * (Y + A * (1 + x ^ (2 * q))) ≤ C * (Y + A) *
        Real.exp (c * x ^ 2) := by
  obtain ⟨C, hC⟩ := rpow_le_quadratic (a := a + 1) (by positivity) hc hq
  refine ⟨Real.exp C, Real.exp_pos C, fun x Y A hx hY hA ↦ ?_⟩
  have hx' := Real.rpow_nonneg hx (2 * q)
  have h₁ : Y + A * (1 + x ^ (2 * q)) ≤ (Y + A) * Real.exp (x ^ (2 * q)) := by
    have h₂ :=
      mul_le_mul_of_nonneg_left ((add_comm _ _).trans_le (Real.add_one_le_exp (x ^ (2 * q)))) hA
    have h₃ := le_mul_of_one_le_right hY (Real.one_le_exp hx')
    linarith only [h₂, h₃]
  refine (mul_le_mul_of_nonneg_left h₁ (Real.exp_pos _).le).trans ?_
  have h₄ : Real.exp (a * x ^ (2 * q)) * Real.exp (x ^ (2 * q)) ≤ Real.exp C *
    Real.exp (c * x ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [hC x hx])
  have h₅ := mul_le_mul_of_nonneg_left h₄ (add_nonneg hY hA)
  linarith only [h₅]

/-- **The rate of a block**, with `α₁ = (2γ/(d+2))(1 - 2ε/5)`:
`α₁ (1 - q) M_b log 3 ≤ (1 - ε/5) ϖ ≤ 2 (1 - q) Λ`. -/
theorem forced_block_rate (d : ℕ) {ε q Λ γ : ℝ} {Mdep b : ℕ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4))
    (hq : 1 - ε / 50 ≤ q)
    (hq1 : q < 1) (hΛ : 0 ≤ Λ) (hγ : 0 < γ) (hM : γ * Mdep * Real.log 3 ≤ Λ)
    (hb : 50 * ((b : ℝ) + 2) ≤ 9 * ε * Mdep) :
    2 * γ / (d + 2) * (1 - 2 * ε / 5) * (1 - q) * (Mdep + b + 2 : ℕ) * Real.log 3 ≤
        (1 - ε / 5) * decayExponent d Λ q ∧
      (1 - ε / 5) * decayExponent d Λ q ≤ 2 * (1 - q) * Λ := by
  obtain ⟨hε0, hε1⟩ := hε
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hq0 : 0 < q := by linarith only [hq, hε1]
  have h1q : 0 < 1 - q := sub_pos.2 hq1
  have hε5 : 0 < 1 - ε / 5 := by linarith only [hε1]
  have hd : (0 : ℝ) < d + 2 := by positivity
  constructor
  · -- `(1 - 2ε/5) M_b ≤ (1 - ε/5) q M`
    have h₁ : (1 - 2 * ε / 5) * ((Mdep + b + 2 : ℕ) : ℝ) ≤ (1 - ε / 5) * q * Mdep := by
      have a := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hε5.le)
        (Mdep.cast_nonneg : (0 : ℝ) ≤ Mdep)
      have e₁ : 0 ≤ ε * ((b : ℝ) + 2) := by positivity
      have e₂ : 0 ≤ ε * ε * Mdep := by positivity
      push_cast
      linarith only [a, e₁, e₂, hb]
    have h₂ :=
      mul_le_mul_of_nonneg_left hM
      (by positivity : 0 ≤ 2 / ((d : ℝ) + 2) * (1 - q) * ((1 - ε / 5) * q))
    calc _ = 2 / ((d : ℝ) + 2) * (1 - q) * (γ * Real.log 3) *
           ((1 - 2 * ε / 5) * ((Mdep + b + 2 : ℕ) : ℝ)) := by ring
      _ ≤ 2 / ((d : ℝ) + 2) * (1 - q) * (γ * Real.log 3) * ((1 - ε / 5) * q * Mdep) :=
          mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = 2 / ((d : ℝ) + 2) * (1 - q) * ((1 - ε / 5) * q) * (γ * Mdep * Real.log 3) := by ring
      _ ≤ _ := h₂
      _ = _ := by rw [decayExponent]; ring
  · have h₁ : 2 / ((d : ℝ) + 2) ≤ 2 :=
      div_le_self zero_le_two (by linarith only [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    have h₂ : (1 - ε / 5) * q ≤ 1 :=
      (mul_le_of_le_one_left hq0.le (by linarith only [hε0])).trans hq1.le
    calc _ = 2 / ((d : ℝ) + 2) * ((1 - q) * Λ) * ((1 - ε / 5) * q) := by rw [decayExponent]; ring
      _ ≤ 2 * ((1 - q) * Λ) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right h₁ (by positivity)) h₂
        (by positivity)
          (by positivity)
      _ = _ := by ring

/-- The conditions on `γ` of the source, for the block depth `M = ⌊Λ/(γ log 3)⌋`:
`4 · 3^{d(b+2)q} γ^{q/4} ≤ e^{-ϖ}`, `γ M log 3 ≤ Λ`, and `M` is large; the condition
`2 e^ϖ ≤ 3^{qM}` replaces `(2-γ) q M log 3 ≥ Λ + log 4`. -/
theorem exists_forced_gamma {d : ℕ} (hd : 1 ≤ d) {q ε Λ γ₀ : ℝ} (hq : 0 < q) (hε : 0 < ε)
    (hΛ : 1 ≤ Λ) (b : ℕ)
    (hγ₀ : 0 < γ₀) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ γ₁ ≤ γ₀ ∧ γ₁ ≤ 1 / 256 ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₁ →
      let M : ℕ := ⌊Λ / (γ * Real.log 3)⌋₊
      4 * ((3 : ℝ) ^ (d * ((b : ℝ) + 2) * q) * γ ^ (q / 4)) ≤ Real.exp (-decayExponent d Λ q) ∧
      2 * Real.exp (decayExponent d Λ q) ≤ (3 : ℝ) ^ (q * M) ∧ γ * M * Real.log 3 ≤ Λ ∧
      50 * ((b : ℝ) + 2) ≤ 9 * ε * M := by
  have hl : 0 < Real.log 3 := Real.log_pos (by norm_num)
  obtain ⟨J₁, hJ₁⟩ :=
    exists_nat_ge (Real.log (2 * Real.exp (decayExponent d Λ q)) / (q * Real.log 3))
  obtain ⟨J₂, hJ₂⟩ := exists_nat_ge (50 * ((b : ℝ) + 2) / (9 * ε))
  obtain ⟨γ₁, hγ₁, hle, hle', -, H⟩ := exists_gamma_threshold (d := d) hd hq hε hΛ b hγ₀ 0 one_pos
    one_pos 0 0 (J₁ + J₂)
  let T : ℝ := 4 ^ (4 / q)
  have hT : 1 ≤ T := Real.one_le_rpow (by norm_num) (by positivity)
  have hTq : T ^ (q / 4) = 4 := by
    rw [← Real.rpow_mul (by norm_num), show 4 / q * (q / 4) = 1 by field_simp, Real.rpow_one]
  have hle₁ : γ₁ / T ≤ γ₁ := div_le_self hγ₁.le hT
  refine ⟨γ₁ / T, by positivity, hle₁.trans hle, hle₁.trans hle', fun γ hγ hγ1 ↦ ?_⟩
  obtain ⟨h₁, -, -, -, -, -, -, hM, -⟩ := H γ ⟨hγ, hγ1.trans hle₁⟩
  have h₂ := (H (T * γ) ⟨by positivity, by rwa [le_div_iff₀ (by positivity), mul_comm] at hγ1⟩).2.1
  rw [Real.mul_rpow (by positivity) hγ.le, hTq] at h₂
  have hMR : (J₁ : ℝ) + J₂ ≤ (⌊Λ / (γ * Real.log 3)⌋₊ : ℝ) := by
    have : ((J₁ + J₂ + 10 : ℕ) : ℝ) ≤ (⌊Λ / (γ * Real.log 3)⌋₊ : ℝ) := Nat.cast_le.2 hM
    push_cast at this
    linarith only [this]
  refine ⟨by linarith only [h₂], ?_, h₁, ?_⟩
  · rw [div_le_iff₀ (by positivity)] at hJ₁
    have h₃ := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right J₂.cast_nonneg).trans hMR)
      (by positivity : 0 ≤ q * Real.log 3)
    rw [Real.rpow_def_of_pos three_pos]
    refine (Real.log_le_iff_le_exp (by positivity)).1 ?_
    linarith only [hJ₁, h₃]
  · rw [div_le_iff₀ (by positivity)] at hJ₂
    have h₃ := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left J₁.cast_nonneg).trans hMR)
      (by positivity : 0 ≤ 9 * ε)
    linarith only [hJ₂, h₃]

end ScalarMultifractal.Forced
