module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The deterministic step of the equipartition lemma (`03-cubes.tex:30-45`)

Real inequalities only. With `N` cells `P`, `Y_P = D_P/σ̄_m`, `s_P = |v_P|²`, `w_P = |v_P - ξ|²`,
`χ = σ̄_{m-K}/σ̄_m` and `θ = χ/(1+Δ)`, the bounds `Y_P ≥ θ s_P` and `avg Y ≤ 1 + Δ`,
`avg s = 1 + avg w` give `max_P |Y_P - 1| ≤ C_K (Δ^{1/2} + Δ + Δ²)`. -/

public section

namespace LagrangianIntermittency

/-- The average of `w` is at most `2 (3Δ + Δ²)`, from `θ (1 + avg w) ≤ avg Y ≤ 1 + Δ`. -/
private theorem liequi_alg_sum_w_le {ι : Type*} [Fintype ι] (Y s w : ι → ℝ) {χ Δ : ℝ}
    (hχ : 1 / 2 ≤ χ) (hΔ : |χ - 1| ≤ Δ) (hw : ∀ P, 0 ≤ w P)
    (hsum : ∑ P, s P = Fintype.card ι + ∑ P, w P)
    (hY : ∀ P, χ / (1 + Δ) * s P ≤ Y P) (hYavg : ∑ P, Y P ≤ Fintype.card ι * (1 + Δ))
    (hN : 0 < (Fintype.card ι : ℝ)) :
    ∑ P, w P ≤ Fintype.card ι * (2 * (3 * Δ + Δ ^ 2)) := by
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans hΔ
  have h1 : χ - 1 ≤ Δ := (le_abs_self _).trans hΔ
  have h2 : 1 - χ ≤ Δ := by linarith [neg_abs_le (χ - 1)]
  have hθ : 0 < χ / (1 + Δ) := by positivity
  have h3 : χ / (1 + Δ) * (Fintype.card ι + ∑ P, w P) ≤ Fintype.card ι * (1 + Δ) := by
    rw [← hsum, Finset.mul_sum]
    exact (Finset.sum_le_sum fun P _ ↦ hY P).trans hYavg
  set A := ∑ P, w P
  set N := (Fintype.card ι : ℝ)
  have h4 : χ * (N + A) ≤ N * (1 + Δ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 1 + Δ)
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (by positivity : (1 + Δ) ≠ 0)] at this
    nlinarith
  have hA : 0 ≤ A := Finset.sum_nonneg fun P _ ↦ hw P
  nlinarith [mul_nonneg (sub_nonneg.2 hχ) hA, mul_le_mul_of_nonneg_left h2 hN.le]

/-- `max_P |Y_P - 1| ≤ (21 N + 3) (Δ^{1/2} + Δ + Δ²)` (`03-cubes.tex:41-45`). -/
theorem liequi_alg_max_le {ι : Type*} [Fintype ι] (Y s w : ι → ℝ) {χ Δ : ℝ}
    (hχ : 1 / 2 ≤ χ) (hΔ : |χ - 1| ≤ Δ) (hw : ∀ P, 0 ≤ w P)
    (hs : ∀ P, |s P - 1| ≤ 2 * Real.sqrt (w P) + w P)
    (hsum : ∑ P, s P = Fintype.card ι + ∑ P, w P)
    (hY : ∀ P, χ / (1 + Δ) * s P ≤ Y P) (hYavg : ∑ P, Y P ≤ Fintype.card ι * (1 + Δ))
    (P : ι) : |Y P - 1| ≤ (21 * Fintype.card ι + 3) * (Real.sqrt Δ + Δ + Δ ^ 2) := by
  have hN : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos_iff.2 ⟨P⟩
  have hA := liequi_alg_sum_w_le Y s w hχ hΔ hw hsum hY hYavg hN
  have hΔ0 : 0 ≤ Δ := (abs_nonneg _).trans hΔ
  have h1 : χ - 1 ≤ Δ := (le_abs_self _).trans hΔ
  have h2 : 1 - χ ≤ Δ := by linarith [neg_abs_le (χ - 1)]
  set N := (Fintype.card ι : ℝ)
  set θ := χ / (1 + Δ) with hθdef
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθdef, div_le_one (by positivity)]
    linarith
  have hθ2 : 1 - θ ≤ 2 * Δ := by
    have : 1 - θ = (1 + Δ - χ) / (1 + Δ) := by rw [hθdef]; field_simp
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  have hAnn : 0 ≤ ∑ Q, w Q := Finset.sum_nonneg fun Q _ ↦ hw Q
  have hwP : w P ≤ ∑ Q, w Q := Finset.single_le_sum (fun Q _ ↦ hw Q) (Finset.mem_univ P)
  have hYs : ∑ Q, (Y Q - θ * s Q) ≤ N * (3 * Δ) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
    nlinarith [mul_nonneg hθ0 hAnn, mul_le_mul_of_nonneg_left hθ2 hN.le]
  have hYP : Y P - θ * s P ≤ N * (3 * Δ) :=
    (Finset.single_le_sum (f := fun Q ↦ Y Q - θ * s Q) (fun Q _ ↦ sub_nonneg.2 (hY Q))
      (Finset.mem_univ P)).trans hYs
  -- `|v_P - ξ| ≤ c (u + u²)`, `u = Δ^{1/2}`, `c² = 6 N`
  set u := Real.sqrt Δ with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = Δ := Real.sq_sqrt hΔ0
  set c := Real.sqrt (6 * N) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 6 * N := Real.sq_sqrt (by positivity)
  have hr : Real.sqrt (w P) ≤ c * (u + u ^ 2) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, hc2]
    have : 0 ≤ u ^ 3 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left (show Δ ^ 2 ≤ (u + u ^ 2) ^ 2 - Δ by
      rw [← hu2]; nlinarith [pow_nonneg hu0 3]) hN.le]
  have hc1 : 2 * c ≤ 6 * N + 1 := by nlinarith [sq_nonneg (c - 1)]
  have hr0 : 0 ≤ Real.sqrt (w P) := Real.sqrt_nonneg _
  have hsP := hs P
  have hdec : |Y P - 1| ≤ N * (3 * Δ) + (2 * Real.sqrt (w P) + w P) + 2 * Δ := by
    have e : Y P - 1 = (Y P - θ * s P) + θ * (s P - 1) + (θ - 1) := by ring
    have a1 : |Y P - θ * s P| ≤ N * (3 * Δ) := by
      rw [abs_of_nonneg (sub_nonneg.2 (hY P))]; exact hYP
    have a2 : |θ * (s P - 1)| ≤ 2 * Real.sqrt (w P) + w P := by
      rw [abs_mul, abs_of_nonneg hθ0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hθ1).trans hsP
    have a3 : |θ - 1| ≤ 2 * Δ := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact hθ2
    rw [e]
    exact (abs_add_three _ _ _).trans (by linarith)
  have hwb : w P ≤ N * (6 * Δ + 2 * Δ ^ 2) := hwP.trans (hA.trans_eq (by ring))
  have hr2 : Real.sqrt (w P) ^ 2 = w P := Real.sq_sqrt (hw P)
  refine hdec.trans ?_
  have hc3 : c ^ 2 * (u + u ^ 2) ^ 2 ≤ 12 * N * (Δ + Δ ^ 2) := by
    rw [hc2, ← hu2]
    nlinarith [mul_nonneg hN.le (sq_nonneg (u - u ^ 2)), mul_nonneg hN.le (pow_nonneg hu0 2)]
  have hrr : w P ≤ c ^ 2 * (u + u ^ 2) ^ 2 := by
    rw [← mul_pow]; rw [← hr2]; exact pow_le_pow_left₀ hr0 hr 2
  nlinarith [mul_nonneg hc0 (add_nonneg hu0 (sq_nonneg u)), mul_nonneg hN.le hΔ0, pow_nonneg hΔ0 2]

end LagrangianIntermittency
