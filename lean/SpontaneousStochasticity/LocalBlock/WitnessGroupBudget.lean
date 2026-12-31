module

public import SpontaneousStochasticity.LocalBlock.ParentGroupSum

/-! # Passing the signed per-parent inequalities to the top witness -/

public section

namespace SpontaneousStochasticity.LocalBlock

/-- Combine the cost of freezing the top test with the constant-test
pairing. The two errors multiply the same nonnegative score. -/
theorem localBlock_freezeWitness_le (I J φ a b M Y : ℝ)
    (hφ : |φ| ≤ 1) (hf : |I - φ * J| ≤ a * Y)
    (hJ : |J| ≤ M + b * Y) : |I| ≤ M + (a + b) * Y := by
  calc
    |I| = |(I - φ * J) + φ * J| := congrArg abs (sub_add_cancel _ _).symm
    _ ≤ a * Y + |φ * J| := (abs_add_le ..).trans (add_le_add hf le_rfl)
    _ ≤ a * Y + (M + b * Y) := by
      rw [abs_mul]
      exact add_le_add le_rfl
        ((mul_le_mul_of_nonneg_right hφ (abs_nonneg _)).trans (by simpa only [one_mul] using hJ))
    _ = _ := by rw [add_mul]; ac_rfl

/-- The four group contributions use nonnegative constants and observables. -/
theorem localBlock_groupBudget_nonneg {ι Ω : Type*} [DecidableEq ι]
    (T S : Finset ι) (ω : Ω) (X : ι → ℝ) (Y : ι → Ω → ℝ) (G : ι → Set Ω)
    (c₀ c₁ c₂ : ℝ) (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hY : ∀ a, 0 ≤ Y a ω) (hX : ∀ a, 0 ≤ X a) :
    0 ≤ c₀ * ((S.card : ℝ)⁻¹ * ∑ a ∈ T \ S, Y a ω) +
      c₀ * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, (G a)ᶜ.indicator (Y a) ω) +
      c₁ * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, X a) +
      c₂ * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, Y a ω) := by
  have hn : 0 ≤ (S.card : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hg (a : ι) : 0 ≤ (G a)ᶜ.indicator (Y a) ω := by
    classical
    by_cases h : ω ∈ (G a)ᶜ
    · rw [Set.indicator_of_mem h]
      exact hY a
    · rw [Set.indicator_of_notMem h]
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg hc₀ (mul_nonneg hn (Finset.sum_nonneg fun a _ => hY a)))
    (mul_nonneg hc₀ (mul_nonneg hn (Finset.sum_nonneg fun a _ => hg a))))
    (mul_nonneg hc₁ (mul_nonneg hn (Finset.sum_nonneg fun a _ => hX a))))
    (mul_nonneg hc₂ (mul_nonneg hn (Finset.sum_nonneg fun a _ => hY a)))

/-- An arithmetic group sum at a fixed sample uses exactly the
sample-wise parent failure indicators. -/
theorem localBlock_witnessGroupBudget {ι Ω : Type*} [DecidableEq ι]
    (T S : Finset ι) (hS : S ⊆ T) (ω : Ω)
    (I X : ι → ℝ) (Y : ι → Ω → ℝ) (G : ι → Set Ω) (c₀ c₁ c₂ : ℝ)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hY : ∀ a, 0 ≤ Y a ω) (hX : ∀ a, 0 ≤ X a)
    (hc : ∀ a ∈ T, |I a| ≤ c₀ * Y a ω)
    (hg : ∀ a ∈ S, ω ∈ G a → |I a| ≤ c₁ * X a + c₂ * Y a ω) :
    |(S.card : ℝ)⁻¹ * ∑ a ∈ T, I a| ≤
      c₀ * ((S.card : ℝ)⁻¹ * ∑ a ∈ T \ S, Y a ω) +
      c₀ * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, (G a)ᶜ.indicator (Y a) ω) +
      c₁ * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, X a) +
      c₂ * ((S.card : ℝ)⁻¹ * ∑ a ∈ S, Y a ω) := by
  rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  have he (a : ι) : {a | ω ∈ G a}ᶜ.indicator (fun a => Y a ω) a =
      (G a)ᶜ.indicator (Y a) ω := by
    by_cases h : ω ∈ G a <;> simp [h]
  simpa only [he] using
    localBlock_parentGroupSum_le T S hS I (fun a => Y a ω) X {a | ω ∈ G a} c₀ c₁ c₂
      hc₁ hc₂ hY hX hc hg

end SpontaneousStochasticity.LocalBlock
